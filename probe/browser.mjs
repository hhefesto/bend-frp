// Drives probe/browser.html (Browser.bend) in headless WebKit, Playwright's,
// and checks the browser layer end to end: a Measure's answers read back in
// Bend (any text as it was: colons, digits, emoji, newlines), a key stopped
// by a decision made in Bend while the event is dispatched, a Keep (no
// redraw) and its effect, HTML grafted into ready-made HTML and taken out
// again, files given to the page, and a step that throws told to the app.
//
//   node probe/browser.mjs PLAYWRIGHT_CORE DIST
//
// (probe/browser.sh builds DIST and finds Playwright.) Prints a report;
// `fails` lists the checks that failed (none: all well).
import { createServer } from "node:http";
import { readFileSync, existsSync } from "node:fs";
import { join, extname } from "node:path";

const [core, dist, fetchDist] = process.argv.slice(2);
const types = { ".html": "text/html", ".js": "text/javascript", ".css": "text/css" };
const server = createServer((q, a) => {
  // Fetch's page (probe/fetch.html): /echo answers 201 with the request's
  // token, media type, cookie-made headers (X-None: "-" when absent) and
  // body; /missing, 404
  if (q.url === "/echo") {
    let body = "";
    q.setEncoding("utf8");
    q.on("data", (c) => (body += c));
    q.on("end", () => { a.writeHead(201, { "Content-Type": "text/plain; charset=utf-8" }); a.end(q.headers["x-auth-token"] + "|" + q.headers["content-type"] + "|" + q.headers["x-xsrf"] + "|" + (q.headers["x-none"] ?? "-") + "|" + body); });
    return;
  }
  if (q.url === "/missing") { a.writeHead(404, { "Content-Type": "text/plain" }); a.end("nope"); return; }
  if (q.url.startsWith("/fetch/")) {
    const g = join(fetchDist, decodeURIComponent(q.url.slice(7).split("?")[0]));
    if (!existsSync(g)) { a.writeHead(404); a.end(); return; }
    a.writeHead(200, { "Content-Type": types[extname(g)] || "application/octet-stream" });
    a.end(readFileSync(g));
    return;
  }
  const f = join(dist, decodeURIComponent(q.url.split("?")[0]) === "/" ? "browser.html" : decodeURIComponent(q.url.split("?")[0]));
  if (!existsSync(f)) { a.writeHead(404); a.end(); return; }
  a.writeHead(200, { "Content-Type": types[extname(f)] || "application/octet-stream" });
  a.end(readFileSync(f));
});
await new Promise((ok) => server.listen(0, "127.0.0.1", ok));
const url = "http://127.0.0.1:" + server.address().port + "/browser.html";

const { webkit } = await import(core + "/index.mjs");
const browser = await webkit.launch({ headless: true });
const p = await (await browser.newContext()).newPage();
const log = [];
p.on("pageerror", (e) => log.push("pageerror: " + e.message));
const fails = [];
const want = (name, got, exp) => { if (got !== exp) fails.push(name + ": " + JSON.stringify(got) + " (wanted " + JSON.stringify(exp) + ")"); };
const txt = (s) => p.evaluate((s) => document.querySelector(s)?.textContent ?? null, s);
const r = {};
try {
  await p.goto(url);
  await p.waitForSelector("#measure");

  // a Measure: what Bend read of the page, the box's text crossing as it is
  const odd = "4:ab 12:x\nü😀:";
  await p.fill("#box", odd);
  await p.click("#measure");
  r.read = await txt("#out");
  want("measure", r.read, "found flat | a,b | " + odd + " | window | none");

  // a key: x in the box stopped (by Bend, as the event is dispatched), y not
  await p.fill("#box", "");
  const k0 = (await txt("#keys")).split(" ").map(Number);
  await p.focus("#box");
  await p.keyboard.type("yxy");
  r.box = await p.inputValue("#box");
  want("keys typed", r.box, "yy");
  r.keys = await txt("#keys");
  want("keys counted", r.keys.split(" ").map(Number).map((n, i) => n - k0[i]).join(" "), "3 1");

  // a Keep: the count goes up in the state, the view is not made again, the
  // class goes on
  await p.click("#quiet");
  await p.click("#quiet");
  want("keep draws nothing", await txt("#quiets"), "0");
  want("keep's effect", await p.evaluate(() => document.getElementById("out").classList.contains("quiet")), true);
  await p.click("#graft");
  r.raw = await p.evaluate(() => document.getElementById("raw").innerHTML);
  want("graft in", r.raw, '<p id="q1" class="ask on sel">a question?<b class="g">grafted</b></p>');
  want("a draw after keeps", await txt("#quiets"), "2");
  await p.click("#graft");
  want("graft out", await p.evaluate(() => document.getElementById("raw").innerHTML), '<p id="q1" class="ask">a question?</p>');

  // files given to the page (a test's, or a share's), as a QFiles answer
  await p.evaluate(() => window.page.files("files", [new File(["abc"], "a.txt", { type: "text/plain" })]));
  await p.waitForFunction(() => document.getElementById("files").textContent.includes("data:"), null, { timeout: 5000 }).catch(() => {});
  want("files", await txt("#files"), "a.txt text/plain 3; data:text/plain;base64,YWJj");

  // a step that throws (no stack for it): the app told
  await p.click("#boom");
  await p.waitForFunction(() => document.getElementById("failed").textContent !== "", null, { timeout: 5000 }).catch(() => {});
  r.failed = await txt("#failed");
  if (!/^an input was dropped \(boom\): /.test(r.failed || "")) fails.push("fails told: " + r.failed);
  want("the page goes on", (await p.click("#quiet"), await txt("#quiets")), "2");

  // Fetch: a request with its own headers and body, its status and body
  // read back in Bend; then a 404, read back too (Http would say :failed).
  // The cookie tok is set before the page starts and again after: its
  // header is the second (read as the request goes, not before)
  await p.goto(url.replace("/browser.html", "/fetch/fetch.html"));
  await p.waitForSelector("#go");
  await p.evaluate(() => { document.cookie = "tok=n3w=1"; });
  await p.click("#go");
  await p.waitForFunction(() => document.getElementById("said").textContent.includes("missing"), null, { timeout: 5000 }).catch(() => {});
  r.fetched = await txt("#said");
  want("fetch", r.fetched, 'echo 201 ok t0k|application/json|n3w=1|-|{"a":"ü😀"};missing 404 not ok nope;');
} catch (e) {
  fails.push("error: " + String(e).split("\n")[0]);
} finally {
  await browser.close();
  server.close();
}
console.log(JSON.stringify({ fails, ...r, log }, null, 2));
process.exit(fails.length ? 1 : 0);
