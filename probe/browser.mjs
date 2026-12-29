// Drives probe/browser.html (Browser.bend) in headless WebKit, Playwright's,
// and checks the browser layer end to end: a Measure's answers read back in
// Bend (any text as it was: colons, digits, emoji, newlines), a key stopped
// by a decision made in Bend while the event is dispatched, a Keep (no
// redraw) and its effect, HTML grafted into ready-made HTML and taken out
// again, files given to the page, and a step that throws told to the app;
// Fetch, Form, Forms, Download, Clip and Visit (probe/fetch.html); SVG made in its
// namespace, Insert, QSvgPt, a check box's data-carry, SvgPng, SvgFile, a
// file input's data-carry="files.length", a select whose value no option
// has, SetAttr and Resync (probe/svg.html).
//
//   node probe/browser.mjs PLAYWRIGHT_CORE DIST FETCH_DIST SVG_DIST
//
// (probe/browser.sh builds DIST and finds Playwright.) Prints a report;
// `fails` lists the checks that failed (none: all well).
import { createServer } from "node:http";
import { readFileSync, existsSync } from "node:fs";
import { join, extname } from "node:path";

const [core, dist, fetchDist, svgDist] = process.argv.slice(2);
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
  // a Form's (/form): 201 with its media type (no boundary), its X-Xsrf
  // ("-" when absent) and each part, name=text or name(file type)=text
  if (q.url === "/form") {
    const chunks = [];
    q.on("data", (c) => chunks.push(c));
    q.on("end", () => {
      const ct = q.headers["content-type"] ?? "";
      const m = /boundary=(.+)$/.exec(ct);
      const body = Buffer.concat(chunks).toString("utf8");
      const parts = m ? body.split("--" + m[1]).slice(1, -1).map((p) => {
        const [head, ...rest] = p.replace(/^\r\n/, "").split("\r\n\r\n");
        const text = rest.join("\r\n\r\n").replace(/\r\n$/, "");
        const name = /name="([^"]*)"/.exec(head)?.[1];
        const file = /filename="([^"]*)"/.exec(head)?.[1];
        const type = /Content-Type: (.*)/i.exec(head)?.[1];
        return file === undefined ? name + "=" + text : name + "(" + file + " " + type + ")=" + text;
      }) : [];
      a.writeHead(201, { "Content-Type": "text/plain; charset=utf-8" });
      a.end(ct.split(";")[0] + "|" + (q.headers["x-xsrf"] ?? "-") + "|" + parts.join(","));
    });
    return;
  }
  if (q.url === "/missing") { a.writeHead(404, { "Content-Type": "text/plain" }); a.end("nope"); return; }
  // a Fetched's (/named): 200 with a Content-Disposition of both halves
  if (q.url === "/named") { a.writeHead(200, { "Content-Type": "text/html; charset=utf-8", "Content-Disposition": "attachment; filename=\"r_sum_.html\"; filename*=UTF-8''r%C3%A9sum%C3%A9.html" }); a.end("<p>r</p>"); return; }
  if (q.url.startsWith("/fetch/") || q.url.startsWith("/svg/")) {
    const [, top, rest] = /^\/(fetch|svg)\/(.*)$/.exec(q.url);
    const g = join(top === "svg" ? svgDist : fetchDist, decodeURIComponent(rest.split("?")[0]));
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
  // then a Form: two fields (one the cookie's) and the file chosen here; and
  // one with no file chosen, which sends nothing
  await p.setInputFiles("#pick", { name: "a.zip", mimeType: "application/zip", buffer: Buffer.from("PK!") });
  // and Forms: the three files chosen in #many, the first under its own
  // part and the rest numbered after it; then all of them numbered from 0
  await p.setInputFiles("#many", [
    { name: "a.txt", mimeType: "text/plain", buffer: Buffer.from("A") },
    { name: "b.txt", mimeType: "text/plain", buffer: Buffer.from("B") },
    { name: "c.csv", mimeType: "text/csv", buffer: Buffer.from("C") },
  ]);
  await p.click("#go");
  await p.waitForFunction(() => document.getElementById("said").textContent.includes("unread"), null, { timeout: 5000 }).catch(() => {});
  r.fetched = await txt("#said");
  want("fetch", r.fetched, 'echo 201 ok t0k|application/json|n3w=1|-|{"a":"ü😀"};missing 404 not ok nope;'
    + "form 201 ok multipart/form-data|n3w=1|name=AAnalyzer 6.1 ü,tok=n3w=1,installer(a.zip application/zip)=PK!;unchosen 0 not ok no file;"
    + "forms 201 ok multipart/form-data|-|name=x,lead(a.txt text/plain)=A,more0(b.txt text/plain)=B,more1(c.csv text/csv)=C;"
    + "forms0 201 ok multipart/form-data|-|f0(a.txt text/plain)=A,f1(b.txt text/plain)=B,f2(c.csv text/csv)=C;"
    + "parts 201 ok multipart/form-data|-|load=1,list(a.zip application/zip)=PK!,data0(a.txt text/plain)=A,data1(b.txt text/plain)=B,data2(c.csv text/csv)=C;"
    + "named 200 <p>r</p> attachment; filename=\"r_sum_.html\"; filename*=UTF-8''r%C3%A9sum%C3%A9.html||text/html; charset=utf-8;"
    + "kept 201 ok multipart/form-data|-|load=0,curve(a.zip application/zip)=PK!,doc(x.json application/json)={\"ü\": 1};"
    + "read 1|PK!|utf-8;unread 0|no such file|;");
  // Prompt: answered with a text, then dismissed; what it asked, from where
  const asked = [];
  const onAsk = (d) => { asked.push(d.type() + ":" + d.message() + ":" + d.defaultValue()); asked.length === 1 ? d.accept("y.json") : d.dismiss(); };
  p.on("dialog", onAsk);
  await p.click("#ask");
  await p.click("#ask");
  await p.waitForFunction(() => (document.getElementById("said").textContent.match(/asked/g) ?? []).length >= 2, null, { timeout: 5000 }).catch(() => {});
  p.off("dialog", onAsk);
  r.asked = asked.join(",") + " " + (await txt("#said")).match(/asked [^;]*;/g)?.join("");
  want("prompt", r.asked, "prompt:Save as:x.json,prompt:Save as:x.json asked 1|y.json;asked 0|;");
  // Download: the text offered as a file, under its name
  const [d] = await Promise.all([p.waitForEvent("download", { timeout: 5000 }), p.click("#dl")]);
  r.download = d.suggestedFilename() + "|" + readFileSync(await d.path(), "utf8");
  want("download", r.download, "fit-1.csv|x,y\n1,ü😀\n");
  // Clip: the text to the clipboard, through the Clipboard API in a secure
  // context (this page's, on 127.0.0.1), else through a hidden textarea's
  // copy command; each recorded here, as headless WebKit's clipboard is
  // not read back
  await p.evaluate(() => {
    window.__clip = [];
    navigator.clipboard.writeText = (t) => (window.__clip.push("api:" + t), Promise.resolve());
    navigator.clipboard.readText = () => Promise.resolve((window.__clip.filter((c) => c.startsWith("api:")).pop() ?? "api:").slice(4));
    document.execCommand = (c) => (window.__clip.push(c + ":" + document.activeElement.value), true);
  });
  await p.click("#clip");
  await p.evaluate(() => Object.defineProperty(window, "isSecureContext", { value: false }));
  await p.click("#clip");
  r.clip = await p.evaluate(() => window.__clip.join("|") + "|" + document.querySelectorAll("textarea").length);
  want("clip", r.clip, "api:citation ü😀\nline 2|copy:citation ü😀\nline 2|0");
  // ClipRead: the text read back after each copy (the Clipboard API's, in a
  // secure context), and nothing (status 0) where the page may not read it
  await p.waitForFunction(() => (document.getElementById("said").textContent.match(/pasted /g) ?? []).length >= 2, null, { timeout: 5000 }).catch(() => {});
  r.pasted = await p.evaluate(() => (document.getElementById("said").textContent.match(/pasted [^;]*;/g) ?? []).join(""));
  want("pasted", r.pasted, "pasted 200 ok citation ü😀\nline 2;pasted 0 not ok ;");
  // QClip, asked at each copy: the page may use the clipboard in the
  // secure context, and may not once it is no longer one
  r.clipok = await p.evaluate(() => (document.getElementById("said").textContent.match(/clipok [^;]*;/g) ?? []).join(""));
  want("clipok", r.clipok, "clipok 1;clipok 0;");
  // Visit: the page goes to the URL, as a followed link (location.assign)
  await p.click("#visit");
  await p.waitForFunction(() => location.hash === "#went", null, { timeout: 5000 }).catch(() => {});
  r.visit = await p.evaluate(() => location.hash);
  want("visit", r.visit, "#went");

  // SVG: each element's namespace (s: SVG's, h: HTML's), as first drawn,
  // then with an element added inside the svg and one made again in place
  await p.goto(url.replace("/browser.html", "/svg/svg.html"));
  await p.waitForSelector("#insert");
  const spaces = () => p.evaluate(() => ["#pic", "#dot", "#added", "#added title", "#fo", "#inner", "#beside"].map((s) => {
    const e = document.querySelector(s);
    return !e ? "-" : e.namespaceURI === "http://www.w3.org/2000/svg" ? "s" : e.namespaceURI === "http://www.w3.org/1999/xhtml" ? "h" : "?";
  }).join("") + " " + document.querySelector("#dot").localName);
  r.svg = await spaces();
  want("svg drawn", r.svg, "ss--shh circle");
  await p.click("#more");
  r.svgMore = await spaces();
  want("svg added and swapped", r.svgMore, "sssssh" + "h ellipse");
  // Insert: b and the emoji after it replaced, the result's 2..5 selected,
  // the input event told; then the box's undo takes it back
  await p.fill("#box", "ab😀c");
  await p.click("#insert");
  r.inserted = await p.evaluate(() => { const b = document.getElementById("box"); return b.value + " " + b.selectionStart + "-" + b.selectionEnd + " " + (document.activeElement === b); });
  want("insert", r.inserted, "a<b😀>c 2-5 true");
  r.insertSaid = await txt("#said");
  want("insert told", r.insertSaid, "ab😀c;a<b😀>c;");
  await p.evaluate(() => document.execCommand("undo"));
  want("insert undone", await p.inputValue("#box"), "ab😀c");
  // QSvgPt: a double click 20 px right of the svg's corner and 10 down, the
  // svg drawn at twice its viewBox, is at (10, 5) in its units (tenths)
  await p.dblclick("#pic", { position: { x: 20, y: 10 } });
  // a check box with data-carry="checked" carries whether it is checked
  await p.click("#tick");
  await p.click("#tick");
  await p.waitForFunction(() => document.getElementById("got").textContent.split("tick").length === 3, null, { timeout: 5000 }).catch(() => {});
  r.got = await txt("#got");
  want("svg point, check box", r.got, "pt found 100 50 at found 10 5 none;tick true;tick false;");
  // SvgPng: an svg drawn at twice its viewBox (20 x 20, whatever its width
  // on the page), a PNG 40 x 40
  const [png] = await Promise.all([p.waitForEvent("download", { timeout: 5000 }), p.click("#png")]);
  const pb = readFileSync(await png.path());
  r.png = png.suggestedFilename() + " " + pb.subarray(1, 4).toString("latin1") + " " + pb.readUInt32BE(16) + "x" + pb.readUInt32BE(20);
  want("svg png", r.png, "pic.png PNG 40x40");
  // SvgFile: #fig as a file that stands alone: the XML header, its
  // viewBox's size, its namespace, the page's rule that matches in it (not
  // the one that does not) and white paper; its hidden circle and .hidden
  // rect left out. Then as a PNG at twice its viewBox
  const [sf] = await Promise.all([p.waitForEvent("download", { timeout: 5000 }), p.click("#svgfile")]);
  const st = readFileSync(await sf.path(), "utf8");
  r.svgFile = [sf.suggestedFilename(), st.startsWith('<?xml version="1.0" encoding="UTF-8"?>\n<svg width="20" height="20" '), st.includes('<style>.inked { fill: blue; }\n</style><rect x="0" y="0" width="20" height="20" fill="#ffffff"/>'), st.includes('xmlns="http://www.w3.org/2000/svg"'), st.includes('class="inked"'), !st.includes("<circle"), !st.includes('class="hidden"'), !st.includes("elsewhere")].join(" ");
  want("svg file", r.svgFile, "fig.svg true true true true true true true");
  const [sp] = await Promise.all([p.waitForEvent("download", { timeout: 5000 }), p.click("#svgfilepng")]);
  const sb = readFileSync(await sp.path());
  r.svgFilePng = sp.suggestedFilename() + " " + sb.subarray(1, 4).toString("latin1") + " " + sb.readUInt32BE(16) + "x" + sb.readUInt32BE(20);
  want("svg file png", r.svgFilePng, "fig.png PNG 40x40");
  // a file input's change carries how many files it has chosen
  // (data-carry="files.length"); a select whose value no option has
  // chooses none
  await p.setInputFiles("#files", [{ name: "a.txt", mimeType: "text/plain", buffer: Buffer.from("a") }, { name: "b.txt", mimeType: "text/plain", buffer: Buffer.from("b") }]);
  await p.waitForFunction(() => document.getElementById("got").textContent.includes("files"), null, { timeout: 5000 }).catch(() => {});
  r.files = (await txt("#got")).split(";").filter((x) => x.startsWith("files")).join(";");
  want("files carried", r.files, "files 2");
  r.nonePick = await p.$eval("#none-pick", (e) => e.selectedIndex + " " + JSON.stringify(e.value));
  want("select none", r.nonePick, '-1 ""');
  // SetAttr: points on the polyline, kept through a redraw (a tick)
  await p.click("#pts");
  const pts = () => p.evaluate(() => document.getElementById("line").getAttribute("points"));
  want("set attr", await pts(), "1,2 3,4");
  await p.click("#tick");
  await p.waitForFunction(() => document.getElementById("got").textContent.split("tick").length === 4, null, { timeout: 5000 }).catch(() => {});
  want("set attr kept", await pts(), "1,2 3,4");
  // Resync: the fields set back to what the view says, but the one with
  // the caret (the click is the script's: the caret stays in #kept-caret)
  await p.fill("#kept", "typed");
  await p.uncheck("#kept-on");
  await p.selectOption("#kept-pick", "a");
  await p.fill("#kept-caret", "typed");
  const fields = () => p.evaluate(() => ["kept", "kept-on", "kept-pick", "kept-caret"].map((i) => {
    const e = document.getElementById(i);
    return e.type === "checkbox" ? String(e.checked) : e.value;
  }).join(" "));
  want("resync before", await fields(), "typed false a typed");
  await p.evaluate(() => document.getElementById("resync").click());
  await p.waitForFunction(() => document.getElementById("kept").value === "v0", null, { timeout: 5000 }).catch(() => {});
  r.resync = await fields();
  want("resync", r.resync, "v0 true b typed");
  // a check box that has the focus (clicked) is not being typed in: set
  // back as well (and #kept-caret, no longer focused, with it)
  await p.focus("#kept-on");
  await p.click("#kept-on");
  r.focusOn = await p.evaluate(() => document.activeElement.id + " " + document.getElementById("kept-on").checked);
  want("resync focus", r.focusOn, "kept-on false");
  await p.evaluate(() => document.getElementById("resync").click());
  await p.waitForFunction(() => document.getElementById("kept-on").checked, null, { timeout: 5000 }).catch(() => {});
  want("resync focused box", await fields(), "v0 true b c0");
  // Shut: a press in menu a leaves it open and shuts b; a press elsewhere
  // shuts both
  const menus = () => p.evaluate(() => ["menu-a", "menu-b"].map((i) => document.getElementById(i).open).join(" "));
  await p.click("#menu-a > summary");
  await p.evaluate(() => { document.getElementById("menu-b").open = true; });
  want("shut before", await menus(), "true true");
  await p.click("#in-a");
  want("shut others", await menus(), "true false");
  await p.click("#beside");
  want("shut all", await menus(), "false false");
  // Send: the input it makes is stepped at once, with its value
  await p.click("#send");
  await p.waitForFunction(() => document.getElementById("got").textContent.includes("sent"), null, { timeout: 5000 }).catch(() => {});
  want("send", (await txt("#got")).split(";").filter((x) => x.startsWith("sent")).join(";"), "sent v1 ü");
} catch (e) {
  fails.push("error: " + String(e).split("\n")[0]);
} finally {
  await browser.close();
  server.close();
}
console.log(JSON.stringify({ fails, ...r, log }, null, 2));
process.exit(fails.length ? 1 : 0);
