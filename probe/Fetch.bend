import Base
import ../Web.bend as W

# Fetch on a small page (probe/fetch.html; probe/browser.sh drives it in
# WebKit, its server answering /echo and /missing): a request with headers
# of its own and a body, its status and body read back (W.reply), then one
# the server has no page for. The state says what came back. Two of the
# headers are cookies' (FromCookie): tok's, as it is when the request goes
# (the probe sets it again after the page started), and nope's, which no
# cookie names, so no such header goes.

type S is Data:
  S{+said: String}

def init() -> S:
  S{""}

def echo() -> W.Effect:
  W.Fetch{"echo", "POST", "/echo", [W.Header{"X-Auth-Token", "t0k"}, W.Header{"Content-Type", "application/json"}, W.FromCookie{"X-Xsrf", "tok"}, W.FromCookie{"X-None", "nope"}], "{\"a\":\"ü😀\"}"}

def missing() -> W.Effect:
  W.Fetch{"missing", "GET", "/missing", [W.Header{"X-Auth-Token", "t0k"}], ""}

def told(+tag: String, r: W.Reply) -> String:
  match r:
    case W.Reply{+st, b}:
      tag ++ " " ++ U32.show(st) ++ " " ++ Bool.pick(String, W.reply.ok(W.Reply{st, ""}), "ok", "not ok") ++ " " ++ b ++ ";"

def upd(go: Bool, ech: Bool, mis: Bool, +x: String, +tag: String, +v: String) -> S & W.Next:
  match go ech mis:
    case True{} _ _:
      (S{x}, W.Keep{[echo()]})
    case False{} True{} _:
      (S{x ++ told(tag, W.reply(v))}, W.Draw{[missing()]})
    case False{} False{} True{}:
      (S{x ++ told(tag, W.reply(v))}, W.Draw{[]})
    case False{} False{} False{}:
      # the first step (start) draws: a Keep then would leave the page blank
      (S{x}, W.Draw{[]})

def update(s: S, i: W.Input) -> S & W.Next:
  match s i:
    case S{+x} W.Input{at, +tag, +v}:
      upd(String.eq(tag, "go"), String.eq(tag, "echo"), String.eq(tag, "missing"), x, tag, v)

def view(s: S) -> W.Html:
  match s:
    case S{+x}:
      W.el("div", [], [W.el("button", [W.Prop{"id", "go"}, W.On{"click", "go"}], [W.text("go")]),
                       W.el("p", [W.Prop{"id", "said"}], [W.text(x)])])

def step(s: S, i: W.Input) -> S & W.Out:
  W.app.keep.step(~S, ~update, ~view, s, i)
