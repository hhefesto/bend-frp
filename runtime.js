// bend-frp's web runtime. An app (Web.bend) is two defs: init() and
// step(state, input). This file turns the page's events and the effects'
// answers into timed inputs, one at a time, calls step, and does to the DOM
// what Web.bend's diff of the last view and the new one says. It holds no
// state of the app's, and decides nothing an app could: it is the browser's
// calls, each as an effect or a query does it, and the app (in Bend) says
// which to make.
//
// Values cross as Bend's JS target has them: a constructor is
// {$: "Name", field: value}, a String is a JS string, a pair {fst, snd}.
import W from "./Web.bend";

const each = (xs, f) => {
  for (; xs.$ === "Con"; xs = xs.tail) f(xs.head);
};

// Set as properties, since the attribute only gives the first value.
const PROPS = new Set(["value", "checked", "disabled", "selected"]);

// What an event carries: an input's text, a key with its modifiers, else "".
const keyOf = (e) =>
  (e.ctrlKey ? "C-" : "") + (e.altKey ? "M-" : "") + (e.shiftKey ? "S-" : "") + e.key;

const carried = (e) => {
  if (e.type === "keydown" || e.type === "keyup") return keyOf(e);
  const t = e.target;
  // a check box or radio with data-carry="checked": whether it is checked
  // now ("true", "false"), as Reflex's checkedChange carries
  const c = t?.dataset?.carry;
  if (c === "checked") return t.checked ? "true" : "false";
  // data-carry="a.b": that path of the element's properties ("files.length":
  // how many files a file input has chosen), "" when it is not there
  if (c) return String(c.split(".").reduce((o, k) => o?.[k], t) ?? "");
  if (t && "value" in t) return String(t.value);
  return "";
};

// An answer's fields, as Web.bend's `fields` reads them: each one's length
// in characters, ":", the characters.
const F = (x) => {
  const s = String(x);
  return [...s].length + ":" + s;
};
const N = (x) => F(Number.isFinite(x) ? Math.round(x * 1000) / 1000 : 0);

// A cookie's value now (a FromCookie header's), as Kit.bend's kit.cookie
// reads document.cookie: the pieces between ";", spaces trimmed, the first
// named name (before its first "="), its value after; null when none is.
const cookie = (name) => {
  for (const p of document.cookie.split(";")) {
    const q = p.replace(/^ +| +$/g, "");
    if (q.startsWith(name + "=")) return q.slice(name.length + 1);
  }
  return null;
};
const q1 = (sel) => {
  try {
    return document.querySelector(sel);
  } catch (_) {
    return null;
  }
};
const qa = (sel) => {
  try {
    return [...document.querySelectorAll(sel)];
  } catch (_) {
    return [];
  }
};
// a field of an event by its path ("touches.0.clientY"), as text
const at = (o, path) => {
  for (const k of path.split(".")) {
    if (o == null) return undefined;
    o = o[k];
  }
  return o;
};
const text = (v) =>
  v == null ? "" : typeof v === "boolean" ? (v ? "1" : "0") : typeof v === "string" ? v
    : typeof v === "object" && typeof v[Symbol.iterator] === "function" ? [...v].join(" ") : String(v);
let timeFmt = null, dayFmt = null;
try {
  timeFmt = new Intl.DateTimeFormat(undefined, { hour: "numeric", minute: "2-digit" });
  dayFmt = new Intl.DateTimeFormat(undefined, { month: "short", day: "numeric" });
} catch (_) {}

export function mount(App, root, host = (globalThis.bendFrp ??= {})) {
  let state = App.init();
  let view = null;
  let node = null;
  // inputs waiting, each with the DOM event that began it (or null)
  const queue = [];
  let busy = false;
  // the event of the input being stepped, while it is dispatched
  let cur = null;

  // Open sockets by tag; the tags told of the page's address.
  const sockets = {};
  const routes = [];
  const here = () => location.pathname + location.search + location.hash;
  const routed = () => routes.forEach((tag) => fire(tag, here()));
  globalThis.addEventListener?.("popstate", routed);

  // An input's time: the clock, read here and made a Time by Web.bend's
  // stamp, which keeps it after the last input's: no two inputs share a time.
  let last = { $: "Time", sec: 0, frac: 0 };
  const stamp = () => {
    const now = performance.now();
    const s = Math.floor(now / 1000);
    const ms = Math.floor(now - s * 1000);
    const sub = Math.floor((now - s * 1000 - ms) * 4294967296);
    last = W.stamp(last, s >>> 0, Math.min(ms, 999), sub >>> 0);
    return last;
  };
  const input = (tag, value) => ({ $: "Input", at: stamp(), tag, value });
  // an answer, stepped before anything else happens (within the same event)
  const answer = (tag, value) => queue.push({ input: input(tag, value), ev: cur });

  // Files the page was given, by handle, until Forget; images read of them.
  const files = new Map(), images = new Map();
  let fileN = 0;
  const keep = (f) => {
    files.set(++fileN, f);
    return fileN;
  };
  const filed = (fs) => F(fs.length) + fs.map((f) => F(keep(f)) + F(f.name ?? "") + F(f.type ?? "") + F(f.size ?? 0)).join("");
  const filesOf = (ev) => {
    const t = ev?.target;
    if (t && t.tagName === "INPUT" && t.files) return [...t.files];
    const d = ev?.clipboardData || ev?.dataTransfer;
    if (!d) return [];
    const out = [...(d.files || [])];
    if (!out.length && d.items) {
      for (const it of d.items) if (it.kind === "file") { const f = it.getAsFile(); if (f) out.push(f); }
    }
    return out;
  };

  // Where fixed things end: a fixed box from top to bottom, measured.
  let probe = null;
  const fixedBottom = () => {
    if (!probe || !probe.isConnected) {
      probe = document.createElement("div");
      probe.setAttribute("aria-hidden", "true");
      probe.style.cssText = "position:fixed;left:0;top:0;bottom:0;width:0;visibility:hidden;pointer-events:none";
      document.documentElement.appendChild(probe);
    }
    return probe.getBoundingClientRect().bottom;
  };

  // The page's scroller: the window, or the element marked data-scroll-root
  // when its CSS lets it scroll (overflow-y auto or scroll). The window's
  // scroll, as QWin reads it, ScrollTo and ScrollBy move it, a Listen to
  // the window's scroll hears it and WNear's margin extends it, is then the
  // element's. (On an iPhone with the keyboard up, a page whose window
  // scrolls has iOS pan what shows within the window, and its fixed bars
  // move with the window until the page puts them back a frame late:
  // mugen-app, 11-28: "the textbox area and the section with the textbox
  // area in general flickers". A scroller that fills the window scrolls
  // with nothing of the window moving.)
  const scroller = () => {
    const e = q1("[data-scroll-root]");
    if (!e) return null;
    const o = getComputedStyle(e).overflowY;
    return o === "auto" || o === "scroll" ? e : null;
  };
  const scrolled = (e) => e === document || e?.hasAttribute?.("data-scroll-root");

  // A query's fields (Web.bend's Query says what each answers).
  const ask1 = (q, ev) => {
    switch (q.$) {
      case "QWin": {
        const v = globalThis.visualViewport, vv = v && v.height > 0, s = scroller();
        const page = s ? s.scrollHeight : (document.scrollingElement || document.documentElement).scrollHeight;
        return N(s ? s.scrollTop : scrollY) + N(innerHeight) + N(innerWidth) + N(page) + N(vv ? v.offsetTop : 0) + N(vv ? v.height : 0) + N(fixedBottom());
      }
      case "QBox": {
        const e = q1(q.sel);
        if (!e) return F(0) + N(0) + N(0) + N(0) + N(0) + F(0);
        const r = e.getBoundingClientRect();
        return F(1) + N(r.top) + N(r.bottom) + N(r.height) + N(r.width) + F(e.hidden ? 1 : 0);
      }
      case "QBoxes": {
        const es = qa(q.sel);
        return F(es.length) + es.map((e) => { const r = e.getBoundingClientRect(); return F(e.id) + N(r.top) + N(r.bottom); }).join("");
      }
      case "QProp": {
        const e = q1(q.sel);
        return e ? F(1) + F(text(e[q.name])) : F(0) + F("");
      }
      case "QStyle":
        return F(getComputedStyle(document.documentElement).getPropertyValue(q.name));
      case "QFocus": {
        const a = document.activeElement;
        return F(a?.tagName ?? "") + F(a?.type ?? "") + F(a?.id ?? "") + F(a?.isContentEditable ? 1 : 0);
      }
      case "QEvent":
        return F(ev ? text(at(ev, q.path)) : "");
      case "QTarget": {
        const t = ev?.target, e = t?.closest ? t.closest(q.sel) : null;
        return F(e ? 1 : 0) + F(e ? (q.attr ? e.getAttribute(q.attr) ?? "" : e.id) : "") + F(t?.tagName ?? "") + F(t?.id ?? "");
      }
      case "QFiles":
        return filed(filesOf(ev));
      case "QData": {
        const d = ev?.clipboardData || ev?.dataTransfer;
        let s = "";
        try {
          s = d ? d.getData(q.kind) : "";
        } catch (_) {}
        return F(s);
      }
      case "QLocal": {
        const d = q.iso ? new Date(q.iso) : new Date();
        if (!timeFmt || isNaN(d)) return F(0) + F("") + F("") + F("") + F("");
        return F(1) + F(d.toDateString()) + F(timeFmt.format(d)) + F(dayFmt.format(d)) + F(d.toLocaleString());
      }
      case "QPlace":
        return F(location.origin) + F(location.pathname) + F(location.search) + F(location.hash);
      case "QClock": {
        const n = Date.now(), s = Math.floor(n / 1000);
        return F(s) + F(n - s * 1000);
      }
      case "QClip": {
        let ok = false;
        try {
          ok = !!(window.isSecureContext && navigator.clipboard && navigator.clipboard.writeText && navigator.clipboard.readText);
        } catch (_) {}
        return F(ok ? 1 : 0);
      }
      case "QSvgPt": {
        const e = q1(q.sel), m = e?.getScreenCTM?.();
        if (!m || !ev || typeof ev.clientX !== "number") return F(0) + N(0) + N(0);
        const p = new DOMPoint(ev.clientX, ev.clientY).matrixTransform(m.inverse());
        return F(1) + N(p.x) + N(p.y);
      }
      case "QSvgAt": {
        const e = q1(q.sel), m = e?.getScreenCTM?.();
        if (!m || !ev || typeof ev.clientX !== "number") return F(0) + F(0) + F(0);
        let p;
        if (typeof e.createSVGPoint === "function") {
          p = e.createSVGPoint();
          p.x = ev.clientX;
          p.y = ev.clientY;
          p = p.matrixTransform(m.inverse());
        } else p = new DOMPoint(ev.clientX, ev.clientY).matrixTransform(m.inverse());
        return F(1) + F(p.x) + F(p.y);
      }
    }
    return "";
  };
  const ask = (qs, ev) => {
    let s = "";
    each(qs, (q) => (s += ask1(q, ev)));
    return s;
  };

  // A failure is told (host.error, and the console) and the page goes on. An
  // input whose step throws (a stack too small for it, as an iPhone's
  // JavaScript stack is next to a desktop's) is dropped, the state as it was.
  // A diff that throws edits nothing: the DOM stays the last view drawn, and
  // the next is diffed against that. An edit that throws leaves the DOM half
  // done, so it is built again whole from the new view (the text in its
  // boxes kept, by id). An effect that throws is skipped. Before, a throw
  // ended the step half way, and on an iPhone every step threw (11-23: no tap
  // did anything, nothing sent, until a reload). With Fails, the app is told
  // (an input); if telling it fails too, the text goes where Fails said.
  let failTag = null, failSel = "";
  const fail = (what, tag, e) => {
    const t = what + " (" + tag + "): " + ((e && e.message) || String(e));
    try {
      console.error("bend-frp: " + t, e);
      host.error?.(t);
    } catch (_) {}
    if (failTag === null) return;
    if (tag !== failTag) {
      queue.push({ input: input(failTag, t), ev: null });
      return;
    }
    const el = q1(failSel);
    if (el) {
      el.textContent = t;
      for (let x = el; x && x !== document.body; x = x.parentElement) x.hidden = false;
    }
  };

  // What watches elements (Observe), bound again to the nodes a redraw made.
  const watches = new Map();
  const rewatch = () => {
    for (const w of watches.values()) {
      const els = qa(w.sel);
      const moved = w.near && w.root !== scroller();
      if (!moved && els.length === w.els.length && els.every((e, i) => e === w.els[i])) continue;
      w.obs.disconnect();
      if (moved) w.obs = w.make();
      els.forEach((e) => w.obs.observe(e));
      w.els = els;
    }
  };

  const rebuild = (v) => {
    const fresh = create(v);
    for (const old of node?.querySelectorAll?.("input[id], textarea[id]") ?? []) {
      const now = fresh.querySelector?.("#" + CSS.escape(old.id));
      if (now && "value" in now && old.type !== "file") now.value = old.value;
    }
    if (node && node.parentNode) node.parentNode.replaceChild(fresh, node);
    else root.appendChild(fresh);
    node = fresh;
    host.rebuilt?.();
  };

  // true when the DOM is now v
  const draw = (v, tag) => {
    if (!view) {
      node = root.appendChild(create(v));
      return true;
    }
    let edit;
    try {
      edit = W.diff(view, v);
    } catch (e) {
      fail("the page was not redrawn", tag, e);
      return false;
    }
    if (host.timed) clock.diffed = performance.now();
    try {
      node = walk(node, edit);
    } catch (e) {
      fail("the page was drawn again whole", tag, e);
      rebuild(v);
    }
    return true;
  };

  // when the input being stepped began, was stepped, diffed and drawn (read
  // only when host.timed is there)
  const clock = { start: 0, stepped: 0, diffed: 0, drawn: 0 };

  const fire = (tag, value, ev = null) => {
    queue.push({ input: input(tag, value), ev });
    if (busy) return;
    busy = true;
    try {
      while (queue.length) {
        const { input: i, ev: e } = queue.shift();
        cur = e;
        host.input?.(i.tag, i.value);
        const timed = host.timed;
        if (timed) clock.start = clock.diffed = performance.now();
        let r;
        try {
          r = App.step(state, i);
        } catch (x) {
          fail("an input was dropped", i.tag, x);
          continue;
        }
        if (timed) clock.stepped = clock.diffed = performance.now();
        state = r.fst;
        if (r.snd.$ !== "Same" && draw(r.snd.view, i.tag)) {
          view = r.snd.view;
          if (watches.size) rewatch();
        }
        if (timed) clock.drawn = performance.now();
        each(r.snd.effects, (fx) => {
          try {
            perform(fx);
          } catch (x) {
            fail("an effect failed", fx.tag ?? fx.$, x);
          }
        });
        if (timed) {
          const end = performance.now();
          try {
            timed(i.tag, clock.stepped - clock.start, clock.diffed - clock.stepped, clock.drawn - clock.diffed, end - clock.drawn);
          } catch (_) {}
        }
      }
    } finally {
      busy = false;
      cur = null;
    }
  };

  // Listens (Listen), by tag; frames asked for (Frame).
  const listens = new Map();
  const frames = new Set();
  const srcOf = (s) => (s.$ === "SWin" ? globalThis : s.$ === "SDoc" ? document : globalThis.visualViewport);

  const perform = (fx) => {
    if (fx.$ === "Http") {
      const opts = { method: fx.method, credentials: "same-origin" };
      if (fx.method !== "GET" && fx.method !== "HEAD") {
        opts.body = fx.body;
        opts.headers = { "Content-Type": "application/json" };
      }
      // (a body that cannot be read, as when the page goes, is a failure
      // told, not a promise left to fail)
      fetch(fx.url, opts).then((a) => a.text().then((t) => [a.ok, t])).then(
        ([ok, t]) => fire(ok ? fx.tag : fx.tag + ":failed", t),
        (e) => fire(fx.tag + ":failed", String(e)),
      );
    } else if (fx.$ === "Fetch" || fx.$ === "Fetched" || fx.$ === "Form" || fx.$ === "Forms" || fx.$ === "Parts") {
      // the app's own headers, and its answer whatever the status: fields
      // status and body (Web.bend's reply reads them); 0 when none came.
      // A Form's body is a FormData (the browser writes its Content-Type):
      // its fields, then the chosen file under its own name, or nothing
      // sent when none is chosen
      const headers = {};
      each(fx.headers, (h) => {
        if (h.$ !== "FromCookie") headers[h.name] = h.value;
        else {
          const v = cookie(h.cookie);
          if (v !== null) headers[h.name] = v;
        }
      });
      const opts = { method: fx.method, credentials: "same-origin", headers };
      if (fx.$ === "Form" || fx.$ === "Forms") {
        const fs = [...(q1(fx.sel)?.files ?? [])];
        if (!fs.length) return answer(fx.tag, F(0) + F("no file"));
        const fd = new FormData();
        each(fx.fields, (h) => fd.append(h.name, h.$ !== "FromCookie" ? h.value : (cookie(h.cookie) ?? "")));
        if (fx.$ === "Form") fd.append(fx.part, fs[0], fs[0].name);
        else {
          const lead = fx.first !== "";
          if (lead) fd.append(fx.first, fs[0], fs[0].name);
          fs.slice(lead ? 1 : 0).forEach((f, k) => fd.append(fx.rest + k, f, f.name));
        }
        opts.body = fd;
      } else if (fx.$ === "Parts") {
        // the fields, then each part's files: the first chosen (OneFile)
        // or every one, numbered (EachFile); none chosen adds nothing
        const fd = new FormData();
        each(fx.fields, (h) => fd.append(h.name, h.$ !== "FromCookie" ? h.value : (cookie(h.cookie) ?? "")));
        each(fx.parts, (p) => {
          if (p.$ === "Made") {
            fd.append(p.name, new File([p.text], p.file, { type: p.kind }), p.file);
            return;
          }
          if (p.$ === "Kept") {
            // a file kept by handle (QFiles), until Forget
            const f = files.get(p.file);
            if (f) fd.append(p.name, f, f.name);
            return;
          }
          const fs = [...(q1(p.sel)?.files ?? [])];
          if (p.$ === "OneFile") {
            if (fs.length) fd.append(p.name, fs[0], fs[0].name);
          } else fs.forEach((f, k) => fd.append(p.name + k, f, f.name));
        });
        opts.body = fd;
      } else if (fx.method !== "GET" && fx.method !== "HEAD") opts.body = fx.body;
      // a Fetched's answer: the headers it asked for after the body
      const want = [];
      if (fx.$ === "Fetched") each(fx.want, (n) => want.push(n));
      const told = (status, text, hs) => fire(fx.tag, F(status) + F(text) + want.map((n) => F(hs?.get(n) ?? "")).join(""));
      fetch(fx.url, opts).then(
        (a) => a.text().then((t) => told(a.status, t, a.headers), (e) => told(0, String(e))),
        (e) => told(0, String(e)),
      );
    } else if (fx.$ === "Download") {
      const a = document.createElement("a");
      a.href = URL.createObjectURL(new Blob([fx.text], { type: fx.kind }));
      a.download = fx.name;
      document.body.appendChild(a);
      a.click();
      setTimeout(() => (URL.revokeObjectURL(a.href), a.remove()), 0);
    } else if (fx.$ === "SvgPng") {
      const el = q1(fx.sel);
      if (!el) return;
      const vb = el.viewBox?.baseVal;
      const w = (vb && vb.width) || el.clientWidth || 800, h = (vb && vb.height) || el.clientHeight || 500;
      // a copy at that size (its own width and height, if any, replaced),
      // written as XML (an SVG's namespace said)
      const k = el.cloneNode(true);
      k.setAttribute("width", w);
      k.setAttribute("height", h);
      const s = new XMLSerializer().serializeToString(k);
      const url = URL.createObjectURL(new Blob([s], { type: "image/svg+xml" }));
      const img = new Image(), sc = fx.scale;
      img.onload = () => {
        const c = document.createElement("canvas");
        c.width = w * sc;
        c.height = h * sc;
        const x = c.getContext("2d");
        x.fillStyle = "#fff";
        x.fillRect(0, 0, c.width, c.height);
        x.scale(sc, sc);
        x.drawImage(img, 0, 0, w, h);
        URL.revokeObjectURL(url);
        c.toBlob((b) => {
          const a = document.createElement("a");
          a.href = URL.createObjectURL(b);
          a.download = fx.name;
          document.body.appendChild(a);
          a.click();
          setTimeout(() => (URL.revokeObjectURL(a.href), a.remove()), 0);
        }, "image/png");
      };
      img.onerror = () => URL.revokeObjectURL(url);
      img.src = url;
    } else if (fx.$ === "SvgFile") {
      const el = q1(fx.sel);
      if (!el) return;
      const vb = el.viewBox?.baseVal;
      const w = (vb && vb.width) || el.clientWidth || 800, h = (vb && vb.height) || el.clientHeight || 500;
      // a copy, what is hidden in it gone (a pool of hidden elements is
      // right on a page and wrong in a file)
      const fig = el.cloneNode(true);
      for (const g of fig.querySelectorAll('[visibility="hidden"],.hidden')) g.parentNode?.removeChild(g);
      // the page's rules that match in the copy (its ink is in the page's
      // stylesheet, which a file, or an image of it, cannot reach)
      let css = "";
      for (const sh of document.styleSheets) {
        let rs;
        try {
          rs = sh.cssRules;
        } catch (_) {
          continue;
        }
        if (!rs) continue;
        for (const r of rs) {
          if (!r.selectorText) continue;
          try {
            if (fig.querySelector(r.selectorText)) css += r.cssText + "\n";
          } catch (_) {}
        }
      }
      let s = fig.outerHTML;
      if (s.indexOf("xmlns=") < 0) s = s.replace("<svg", '<svg xmlns="http://www.w3.org/2000/svg" ');
      s = s.replace("<svg", '<svg width="' + w + '" height="' + h + '" ');
      s = s.replace(">", "><style>" + css + '</style><rect x="0" y="0" width="' + w + '" height="' + h + '" fill="#ffffff"/>');
      const save = (href, name) => {
        const a = document.createElement("a");
        a.href = href;
        a.download = name;
        document.body.appendChild(a);
        a.click();
        setTimeout(() => (URL.revokeObjectURL(a.href), a.remove()), 0);
      };
      if (!(fx.scale > 0)) {
        save(URL.createObjectURL(new Blob(['<?xml version="1.0" encoding="UTF-8"?>\n', s], { type: "image/svg+xml" })), fx.name);
        return;
      }
      const url = URL.createObjectURL(new Blob([s], { type: "image/svg+xml" }));
      const img = new Image(), sc = fx.scale;
      img.onload = () => {
        const c = document.createElement("canvas");
        c.width = Math.round(w * sc);
        c.height = Math.round(h * sc);
        const x = c.getContext("2d");
        x.fillStyle = "#ffffff";
        x.fillRect(0, 0, c.width, c.height);
        x.scale(sc, sc);
        x.drawImage(img, 0, 0, w, h);
        URL.revokeObjectURL(url);
        c.toBlob((b) => save(URL.createObjectURL(b), fx.name), "image/png");
      };
      img.onerror = () => URL.revokeObjectURL(url);
      img.src = url;
    } else if (fx.$ === "Clip") {
      if (navigator.clipboard && window.isSecureContext) navigator.clipboard.writeText(fx.text).catch(() => {});
      else {
        const a = document.createElement("textarea");
        a.value = fx.text;
        a.style.position = "fixed";
        a.style.opacity = "0";
        document.body.appendChild(a);
        a.select();
        try {
          document.execCommand("copy");
        } catch (_) {}
        a.remove();
      }
    } else if (fx.$ === "ClipRead") {
      const no = () => fire(fx.tag, F(0) + F(""));
      try {
        if (navigator.clipboard && navigator.clipboard.readText && window.isSecureContext)
          navigator.clipboard.readText().then((t) => fire(fx.tag, F(200) + F(t ?? "")), no);
        else no();
      } catch (_) {
        no();
      }
    } else if (fx.$ === "After") {
      setTimeout(() => fire(fx.tag, ""), fx.ms);
    } else if (fx.$ === "FocusId") {
      document.getElementById(fx.id)?.focus();
    } else if (fx.$ === "Host") {
      const a = host[fx.name]?.(fx.arg, (v) => fire(fx.tag, String(v)));
      if (typeof a === "string") answer(fx.tag, a);
    } else if (fx.$ === "WsOpen") {
      const ws = new WebSocket(new URL(fx.url, location.href.replace(/^http/, "ws")));
      sockets[fx.tag] = ws;
      ws.onopen = () => fire(fx.tag + ":open", "");
      ws.onmessage = (m) => fire(fx.tag, String(m.data));
      ws.onclose = () => {
        delete sockets[fx.tag];
        fire(fx.tag + ":closed", "");
      };
    } else if (fx.$ === "WsSend") {
      sockets[fx.tag]?.send(fx.data);
    } else if (fx.$ === "WsClose") {
      sockets[fx.tag]?.close();
    } else if (fx.$ === "Route") {
      routes.push(fx.tag);
      answer(fx.tag, here());
    } else if (fx.$ === "Navigate") {
      history.pushState(null, "", fx.url);
      routed();
    } else if (fx.$ === "StoreSet") {
      // (a browser that refuses the site its storage, or has it full, throws:
      // then nothing is kept, and a StoreGet still answers)
      try {
        localStorage.setItem(fx.key, fx.value);
      } catch (_) {}
    } else if (fx.$ === "StoreGet") {
      let v = null;
      try {
        v = localStorage.getItem(fx.key);
      } catch (_) {}
      answer(fx.tag, v ?? "");
    } else if (fx.$ === "StoreDel") {
      try {
        localStorage.removeItem(fx.key);
      } catch (_) {}
    } else if (fx.$ === "Measure") {
      answer(fx.tag, ask(fx.qs, cur));
    } else if (fx.$ === "Listen") {
      unlisten(fx.tag);
      let src = srcOf(fx.src);
      if (!src) return;
      // the window's scroll, or the scroller's (scroller): a scroll does not
      // bubble, so the document hears both as it captures
      const win = fx.src.$ === "SWin" && fx.event === "scroll";
      if (win) src = document;
      const l = { src, event: fx.event, capture: fx.capture || win, pending: false };
      const fn = fx.frame
        ? () => {
          if (l.pending) return;
          l.pending = true;
          requestAnimationFrame(() => {
            l.pending = false;
            fire(fx.tag, ask(fx.qs, null));
          });
        }
        : (e) => fire(fx.tag, ask(fx.qs, e), e);
      l.fn = win ? (e) => { if (scrolled(e.target)) fn(e); } : fn;
      src.addEventListener(fx.event, l.fn, { passive: fx.passive, capture: l.capture });
      listens.set(fx.tag, l);
    } else if (fx.$ === "Unlisten") {
      unlisten(fx.tag);
    } else if (fx.$ === "Observe") {
      watches.get(fx.tag)?.obs.disconnect();
      const told = () => fire(fx.tag, ask(fx.qs, null));
      const w = { sel: fx.sel, els: [], near: fx.watch.$ === "WNear", root: null };
      // (WNear's margin is the scroller's, or the window's: an element in a
      // scroller is clipped to it before the window's margin counts)
      w.make = () => fx.watch.$ === "WResize"
        ? new ResizeObserver(told)
        : new IntersectionObserver((es) => { if (es.some((e) => e.isIntersecting)) told(); }, { root: (w.root = scroller()), rootMargin: fx.watch.margin });
      w.obs = w.make();
      watches.set(fx.tag, w);
      rewatch();
    } else if (fx.$ === "Frame") {
      if (frames.has(fx.tag)) return;
      frames.add(fx.tag);
      requestAnimationFrame(() => {
        frames.delete(fx.tag);
        fire(fx.tag, "");
      });
    } else if (fx.$ === "Prevent") {
      cur?.preventDefault?.();
    } else if (fx.$ === "NoBubble") {
      cur?.stopPropagation?.();
    } else if (fx.$ === "EventSet") {
      const ks = fx.path.split("."), o = cur && at(cur, ks.slice(0, -1).join("."));
      if (o) o[ks[ks.length - 1]] = fx.value;
    } else if (fx.$ === "ScrollTo") {
      const s = scroller() ?? globalThis;
      if (fx.smooth) s.scrollTo({ top: fx.y, behavior: "smooth" });
      else s.scrollTo(0, fx.y);
    } else if (fx.$ === "ScrollBy") {
      (scroller() ?? globalThis).scrollBy(0, fx.dy);
    } else if (fx.$ === "ScrollInto") {
      q1(fx.sel)?.scrollIntoView({ block: fx.block });
    } else if (fx.$ === "SetVar") {
      document.documentElement.style.setProperty(fx.name, fx.value);
    } else if (fx.$ === "SetClass") {
      for (const e of qa(fx.sel)) e.classList.toggle(fx.cls, fx.on);
    } else if (fx.$ === "Replay") {
      for (const e of qa(fx.sel)) {
        e.classList.remove(fx.cls);
        void e.offsetWidth;
        e.classList.add(fx.cls);
      }
    } else if (fx.$ === "SetStyle") {
      for (const e of qa(fx.sel)) e.style.setProperty(fx.name, fx.value);
    } else if (fx.$ === "SetProp") {
      const e = q1(fx.sel);
      if (!e) return;
      const was = e[fx.name];
      e[fx.name] = typeof was === "boolean" ? fx.value === "true" : typeof was === "number" ? Number(fx.value) : fx.value;
    } else if (fx.$ === "Resync") {
      // what the view gave each field last (setAttrs keeps it in __attrs)
      for (const root of qa(fx.sel))
        for (const e of root.querySelectorAll("input, select, textarea")) {
          if (!e.__attrs) continue;
          // the box with the caret keeps its text; a ticked box, a radio or
          // a select is not typed in, so it is set back even with the focus
          if (e === document.activeElement && e.localName !== "select" && e.type !== "checkbox" && e.type !== "radio") continue;
          const want = e.__attrs;
          if (e.type === "checkbox" || e.type === "radio") {
            if (want.has("checked")) e.checked = want.get("checked") !== "" && want.get("checked") !== "false";
          } else if (want.has("value") && e.value !== want.get("value")) e.value = want.get("value");
        }
    } else if (fx.$ === "Shut") {
      const t = cur?.target;
      for (const e of qa(fx.sel)) if (e.open && !(t instanceof Node && e.contains(t))) e.open = false;
    } else if (fx.$ === "SetAttr") {
      for (const e of qa(fx.sel)) e.setAttribute(fx.name, fx.value);
    } else if (fx.$ === "Caret") {
      const n = fx.before.length;
      try {
        q1(fx.sel)?.setSelectionRange(n, n);
      } catch (_) {}
    } else if (fx.$ === "Insert") {
      const e = q1(fx.sel);
      if (e) {
        e.focus();
        try {
          e.setSelectionRange(fx.from, fx.to);
        } catch (_) {}
        document.execCommand("insertText", false, fx.text);
        try {
          e.setSelectionRange(fx.start, fx.end);
        } catch (_) {}
      }
    } else if (fx.$ === "Click") {
      q1(fx.sel)?.click();
    } else if (fx.$ === "Open") {
      try {
        open(fx.url, "_blank");
      } catch (_) {}
    } else if (fx.$ === "Visit") {
      location.assign(fx.url);
    } else if (fx.$ === "Reload") {
      location.reload();
    } else if (fx.$ === "Send") {
      answer(fx.tag, fx.value);
    } else if (fx.$ === "Confirm") {
      answer(fx.tag, confirm(fx.text) ? "yes" : "no");
    } else if (fx.$ === "Prompt") {
      const v = prompt(fx.text, fx.value);
      answer(fx.tag, v === null ? F(0) + F("") : F(1) + F(v));
    } else if (fx.$ === "ReadText") {
      const f = files.get(fx.file);
      if (!f) return answer(fx.tag, F(0) + F("no such file") + F(""));
      f.arrayBuffer().then((b) => {
        let t, enc = "utf-8";
        try { t = new TextDecoder("utf-8", { fatal: true }).decode(b); }
        catch (_) { enc = "windows-1252"; t = new TextDecoder("windows-1252").decode(b); }
        fire(fx.tag, F(1) + F(t) + F(enc));
      }, (e) => fire(fx.tag, F(0) + F(String(e)) + F("")));
    } else if (fx.$ === "Upload") {
      const f = files.get(fx.file);
      if (!f) return answer(fx.tag, F(0) + F("no such file"));
      fetch(fx.url, { method: "POST", credentials: "same-origin", headers: { "Content-Type": "application/octet-stream" }, body: f })
        .then((a) => a.text().then((t) => F(a.status) + F(t)))
        .then((v) => fire(fx.tag, v), (e) => fire(fx.tag, F(0) + F(String(e))));
    } else if (fx.$ === "Decode") {
      const f = files.get(fx.file);
      if (!f) return answer(fx.tag, F(0) + F(0) + F(0));
      const u = URL.createObjectURL(f), img = new Image();
      img.onload = () => {
        URL.revokeObjectURL(u);
        images.set(fx.file, img);
        fire(fx.tag, F(1) + F(img.naturalWidth) + F(img.naturalHeight));
      };
      img.onerror = () => {
        URL.revokeObjectURL(u);
        fire(fx.tag, F(0) + F(0) + F(0));
      };
      img.src = u;
    } else if (fx.$ === "Redraw") {
      const img = images.get(fx.file);
      if (!img) return answer(fx.tag, F(0) + F(0) + F(0));
      const c = document.createElement("canvas");
      c.width = fx.w;
      c.height = fx.h;
      const g = c.getContext("2d");
      g.fillStyle = fx.bg;
      g.fillRect(0, 0, c.width, c.height);
      g.drawImage(img, 0, 0, c.width, c.height);
      c.toBlob((b) => fire(fx.tag, b ? F(1) + F(keep(b)) + F(b.size) : F(0) + F(0) + F(0)), fx.kind, fx.quality);
    } else if (fx.$ === "ReadUrl") {
      const f = files.get(fx.file);
      if (!f) return answer(fx.tag, F(0) + F(""));
      const r = new FileReader();
      r.onload = () => fire(fx.tag, F(1) + F(String(r.result)));
      r.onerror = () => fire(fx.tag, F(0) + F(""));
      r.readAsDataURL(f);
    } else if (fx.$ === "Forget") {
      files.delete(fx.file);
      images.delete(fx.file);
    } else if (fx.$ === "Fails") {
      failTag = fx.tag;
      failSel = fx.sel;
    }
  };
  const unlisten = (tag) => {
    const l = listens.get(tag);
    if (!l) return;
    l.src.removeEventListener(l.event, l.fn, { capture: l.capture });
    listens.delete(tag);
  };

  // The handlers of an element live on it; one listener per event type reads
  // them, so a changed tag costs no listener.
  const listen = (dom, attrs) => {
    const on = (dom.__on ??= {});
    const seen = new Set();
    const keys = {};
    each(attrs, (a) => {
      if (a.$ === "OnKey") keys[a.key] = a.tag;
      if (a.$ !== "On" && a.$ !== "OnStop") return;
      seen.add(a.event);
      if (!(a.event in on)) {
        dom.addEventListener(a.event, (e) => {
          const h = on[a.event];
          if (!h) return;
          if (h.stop) e.preventDefault();
          fire(h.tag, carried(e), e);
        });
      }
      on[a.event] = { tag: a.tag, stop: a.$ === "OnStop" };
    });
    for (const k in on) if (!seen.has(k)) on[k] = null;
    if (Object.keys(keys).length && !dom.__keys) {
      dom.addEventListener("keydown", (e) => {
        const tag = dom.__keys[keyOf(e)];
        if (tag === undefined) return;
        e.preventDefault();
        fire(tag, "", e);
      });
    }
    dom.__keys = keys;
  };

  // Only what the view changed is written: the page's own scripts may keep
  // attributes of their own on an element, as `class` or `hidden` may change
  // under them, and a view that says the same thing leaves those alone.
  const setAttrs = (dom, attrs) => {
    const want = new Map();
    const grafts = [];
    each(attrs, (a) => {
      if (a.$ === "Prop") want.set(a.name, a.value);
      if (a.$ === "Once" && !dom.__attrs) dom.setAttribute(a.name, a.value);
      if (a.$ === "Graft" || a.$ === "Mark") grafts.push(a);
    });
    const had = dom.__attrs ?? new Map();
    for (const name of had.keys()) {
      if (want.has(name)) continue;
      if (PROPS.has(name)) dom[name] = name === "value" ? "" : false;
      else dom.removeAttribute(name);
    }
    for (const [name, value] of want) {
      if (name === "disabled") {
        // the attribute as the view writes it (it drives the property)
        if (had.get(name) !== value) {
          if (value !== "" && value !== "false") dom.setAttribute(name, value);
          else dom.removeAttribute(name);
        }
      } else if (name === "checked" || name === "selected") {
        if (had.get(name) !== value) dom[name] = value !== "" && value !== "false";
      } else if (name === "value") {
        if (dom.value !== value) dom.value = value;
      } else if (had.get(name) !== value) {
        dom.setAttribute(name, value);
      }
    }
    dom.__attrs = want;
    const key = grafts.map((a) => a.$ + "\u0001" + a.id + "\u0001" + (a.html ?? a.cls)).join("\u0002");
    const changed = key !== (dom.__gkey ?? "");
    dom.__graft = grafts;
    dom.__gkey = key;
    listen(dom, attrs);
    return changed;
  };

  // Grafts (Graft, Mark) into an HRaw's ready-made HTML, by the element they
  // go into: the classes added that are wanted no more taken off, the new
  // ones put on; HTML put in taken out when it changed, the new put in. (Its
  // own HTML set again, the elements are new: all of it goes in again.)
  const graft = (dom) => {
    const old = dom.__grafted ?? new Map(), now = new Map();
    for (const a of dom.__graft ?? []) {
      const g = now.get(a.id) ?? { cls: new Set(), html: [] };
      if (a.$ === "Mark") a.cls.split(/\s+/).forEach((c) => c && g.cls.add(c));
      else g.html.push(a.html);
      now.set(a.id, g);
    }
    for (const [id, o] of old) {
      if (now.has(id) && o.el === dom.querySelector("#" + CSS.escape(id))) continue;
      o.nodes.forEach((n) => n.remove());
      o.added.forEach((c) => o.el.classList.remove(c));
    }
    const done = new Map();
    for (const [id, g] of now) {
      const el = dom.querySelector("#" + CSS.escape(id));
      if (!el) continue;
      const o = old.get(id)?.el === el ? old.get(id) : { added: new Set(), nodes: [], html: null };
      for (const c of o.added) if (!g.cls.has(c)) el.classList.remove(c);
      const added = new Set([...o.added].filter((c) => g.cls.has(c)));
      for (const c of g.cls) if (!el.classList.contains(c)) { el.classList.add(c); added.add(c); }
      const html = g.html.join("");
      let nodes = o.nodes;
      if (html !== o.html) {
        nodes.forEach((n) => n.remove());
        const t = document.createElement("template");
        t.innerHTML = html;
        nodes = [...t.content.childNodes];
        el.append(...nodes);
      }
      done.set(id, { el, added, nodes, html });
    }
    dom.__grafted = done;
  };

  // An svg element and what it holds are SVG's (made in its namespace, where
  // an svg element made as HTML would be parsed and never drawn), as the
  // HTML parser makes them; a foreignObject's inside is HTML again. ns: the
  // namespace a parent gives what it holds (none: HTML's).
  const SVG = "http://www.w3.org/2000/svg";
  const inside = (dom) => (dom?.namespaceURI === SVG && dom.localName !== "foreignObject" ? SVG : null);
  const create = (v, ns = null) => {
    if (v.$ === "HText") return document.createTextNode(v.s);
    const n = v.tag === "svg" ? SVG : ns;
    const dom = n ? document.createElementNS(n, v.tag) : document.createElement(v.tag);
    setAttrs(dom, v.attrs);
    if (v.$ === "HRaw") {
      dom.innerHTML = v.html;
      if (dom.__graft.length) graft(dom);
    } else {
      each(v.kids, (k) => dom.appendChild(create(k, inside(dom))));
      // a select's value once its options are there (set before them, it
      // chose nothing, and the first option came chosen): one that no
      // option has chooses none, as reflex-dom's selectElement sets it
      if (dom.localName === "select" && dom.__attrs?.has("value")) dom.value = dom.__attrs.get("value");
    }
    return dom;
  };

  // Do what Web.bend's diff says (it is proved to make the last view the new
  // one), an edit at a time; answer the node now in dom's place.
  const walk = (dom, e) => {
    if (e.$ === "EKeep") return dom;
    if (e.$ === "ESwap") {
      const fresh = create(e.node, inside(dom.parentNode));
      dom.parentNode.replaceChild(fresh, dom);
      return fresh;
    }
    if (e.$ === "EText") {
      dom.nodeValue = e.s;
      return dom;
    }
    const regraft = e.attrs.$ === "Some" && setAttrs(dom, e.attrs.value);
    if (e.$ === "ERaw") {
      if (e.html.$ === "Some") dom.innerHTML = e.html.value;
      if (regraft || (e.html.$ === "Some" && dom.__graft?.length)) graft(dom);
      return dom;
    }
    const doms = [...dom.childNodes];
    let i = 0;
    each(e.kids, (k) => {
      if (k.$ === "KDrop") dom.removeChild(doms[i++]);
      else if (k.$ === "KAdd") dom.appendChild(create(k.node, inside(dom)));
      else walk(doms[i++], k.edit);
    });
    return dom;
  };

  fire("start", "");
  // files given from elsewhere (a test, a share), as a QFiles answer
  return { fire, files: (tag, fs) => fire(tag, filed([...fs])) };
}
