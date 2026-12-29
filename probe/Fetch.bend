import Base
import ../Web.bend as W

# Fetch on a small page (probe/fetch.html; probe/browser.sh drives it in
# WebKit, its server answering /echo, /form and /missing): a request with
# headers of its own and a body, its status and body read back (W.reply),
# then one the server has no page for. The state says what came back. Two
# of the headers are cookies' (FromCookie): tok's, as it is when the
# request goes (the probe sets it again after the page started), and
# nope's, which no cookie names, so no such header goes. Then a Form: two
# fields (one a cookie's) and the file chosen in #pick (the probe chooses
# it), the server saying what parts it was sent; and one whose input
# (#none) has no file chosen, which sends nothing. Then Forms: every file
# chosen in #many (three), the first under its own part (lead) and the
# rest after it (more0, more1); and again with no first part, all of them
# under f0, f1, f2. Then Parts: a field, #pick's file as list, #many's
# three as data0, data1, data2, and #none's (none chosen: nothing). Each
# answer sends the next request (after). Last, Fetched (/named): the
# answer's Content-Disposition, Content-Type and a header it has not
# (X-None), read back by W.replied.
#
# Download (#dl): a text offered as a file to save, its name and type.
# Clip (#clip): a text to the clipboard, then ClipRead reads it back.
# Visit (#visit): the page goes to a URL (here #went, so it stays to be read).
# Prompt (#ask): a question with a box, answered (1 and the text) and
# dismissed (0). After the kept Parts (with a Made part, a document as a
# file), ReadText reads the kept file as text, then a handle never given.

type S is Data:
  S{+said: String, +kept: U32}

def init() -> S:
  S{"", 0}

# #pick's file kept by handle as it is chosen (QFiles at its change), and
# sent last (Kept), after the input was emptied: the handle holds the file,
# the input no longer does; a handle never given (99) adds nothing
def kept(+h: U32) -> List<&2, W.Effect>:
  [W.SetProp{"#pick", "value", ""}, W.Parts{"kept", "POST", "/form", [], [W.Header{"load", "0"}], [W.OneFile{"list", "#pick"}, W.Kept{"curve", h}, W.Kept{"gone", 99}, W.Made{"doc", "x.json", "application/json", "{\"ü\": 1}"}]}]


def handle.of(gs: List<&2, W.Got>) -> U32:
  match gs:
    case Con{W.AFiles{Con{W.Picked{+handle, name, kind, size}, t}}, r}:
      handle
    case r:
      0

def echo() -> W.Effect:
  W.Fetch{"echo", "POST", "/echo", [W.Header{"X-Auth-Token", "t0k"}, W.Header{"Content-Type", "application/json"}, W.FromCookie{"X-Xsrf", "tok"}, W.FromCookie{"X-None", "nope"}], "{\"a\":\"ü😀\"}"}

def missing() -> W.Effect:
  W.Fetch{"missing", "GET", "/missing", [W.Header{"X-Auth-Token", "t0k"}], ""}

def form() -> W.Effect:
  W.Form{"form", "POST", "/form", [W.FromCookie{"X-Xsrf", "tok"}], [W.Header{"name", "AAnalyzer 6.1 ü"}, W.FromCookie{"tok", "tok"}], "installer", "#pick"}

def unchosen() -> W.Effect:
  W.Form{"unchosen", "POST", "/form", [], [W.Header{"name", "x"}], "installer", "#none"}

def forms() -> W.Effect:
  W.Forms{"forms", "POST", "/form", [], [W.Header{"name", "x"}], "lead", "more", "#many"}

def forms0() -> W.Effect:
  W.Forms{"forms0", "POST", "/form", [], [], "", "f", "#many"}

def parts() -> W.Effect:
  W.Parts{"parts", "POST", "/form", [], [W.Header{"load", "1"}], [W.OneFile{"list", "#pick"}, W.EachFile{"data", "#many"}, W.OneFile{"shifts", "#none"}]}

def named() -> W.Effect:
  W.Fetched{"named", "GET", "/named", [], "", ["Content-Disposition", "X-None", "content-type"]}

def download() -> W.Effect:
  W.Download{"fit-1.csv", "text/csv", "x,y\n1,ü😀\n"}

def clip() -> W.Effect:
  W.Clip{"citation ü😀\nline 2"}

def told(+tag: String, r: W.Reply) -> String:
  match r:
    case W.Reply{+st, b}:
      tag ++ " " ++ U32.show(st) ++ " " ++ Bool.pick(String, W.reply.ok(W.Reply{st, ""}), "ok", "not ok") ++ " " ++ b ++ ";"

def told.named(r: W.Replied) -> String:
  match r:
    case W.Replied{+st, +b, +hs}:
      "named " ++ U32.show(st) ++ " " ++ b ++ " " ++ String.join(hs, "|") ++ ";"

def told.any(named: Bool, +tag: String, +v: String) -> String:
  match named:
    case True{}:
      told.named(W.replied(v))
    case False{}:
      told(tag, W.reply(v))

# what an answer sends next
def after.go(e: Bool, m: Bool, f: Bool, u: Bool, s: Bool, z: Bool, p: Bool) -> List<&2, W.Effect>:
  match e m f u s z p:
    case True{} _ _ _ _ _ _:
      [missing()]
    case False{} True{} _ _ _ _ _:
      [form()]
    case False{} False{} True{} _ _ _ _:
      [unchosen()]
    case False{} False{} False{} True{} _ _ _:
      [forms()]
    case False{} False{} False{} False{} True{} _ _:
      [forms0()]
    case False{} False{} False{} False{} False{} True{} _:
      [parts()]
    case False{} False{} False{} False{} False{} False{} True{}:
      [named()]
    case False{} False{} False{} False{} False{} False{} False{}:
      []

def after(+tag: String) -> List<&2, W.Effect>:
  after.go(String.eq(tag, "echo"), String.eq(tag, "missing"), String.eq(tag, "form"), String.eq(tag, "unchosen"), String.eq(tag, "forms"), String.eq(tag, "forms0"), String.eq(tag, "parts"))

def answered(+tag: String) -> Bool:
  String.eq(tag, "kept") || String.eq(tag, "read") || String.eq(tag, "unread") || String.eq(tag, "asked") || String.eq(tag, "echo") || String.eq(tag, "missing") || String.eq(tag, "form") || String.eq(tag, "unchosen") || String.eq(tag, "forms") || String.eq(tag, "forms0") || String.eq(tag, "parts") || String.eq(tag, "named") || String.eq(tag, "pasted")

# what an answer sends next: after the kept Parts, the kept file read as
# text (ReadText), then a handle never given read (0, why, "")
def next(+tag: String, +k: U32) -> List<&2, W.Effect>:
  Bool.pick(List<&2, W.Effect>, String.eq(tag, "named"), kept(k),
    Bool.pick(List<&2, W.Effect>, String.eq(tag, "kept"), [W.ReadText{"read", k}],
      Bool.pick(List<&2, W.Effect>, String.eq(tag, "read"), [W.ReadText{"unread", 99}], after(tag))))

# an answer told as its fields, joined by "|"
def told.fields(+tag: String, +v: String) -> String:
  tag ++ " " ++ String.join(W.fields(v), "|") ++ ";"

def upd(go: Bool, dl: Bool, cl: Bool, vi: Bool, ans: Bool, +x: String, +k: U32, +tag: String, +v: String) -> S & W.Next:
  match go dl cl vi ans:
    case True{} _ _ _ _:
      (S{x, k}, W.Keep{[echo()]})
    case False{} True{} _ _ _:
      (S{x, k}, W.Keep{[download()]})
    case False{} False{} True{} _ _:
      (S{x, k}, W.Keep{Bool.pick(List<&2, W.Effect>, String.eq(tag, "ask"), [W.Prompt{"asked", "Save as", "x.json"}], [W.Measure{"clipok", [W.QClip{}]}, clip(), W.ClipRead{"pasted"}])})
    case False{} False{} False{} True{} _:
      (S{x, k}, W.Keep{[W.Visit{"#went"}]})
    case False{} False{} False{} False{} True{}:
      +plain = String.eq(tag, "read") || String.eq(tag, "unread") || String.eq(tag, "asked")
      (S{x ++ Bool.pick(String, plain, told.fields(tag, v), told.any(String.eq(tag, "named"), tag, v)), k}, W.Draw{next(tag, k)})
    case False{} False{} False{} False{} False{}:
      # the first step (start) draws: a Keep then would leave the page blank
      (S{x, k}, W.Draw{[]})

# QClip's answer, asked for at each copy: whether the page may use the
# clipboard ("1" in a secure context with the Clipboard API, else "0")
def clip.ok(gs: List<&2, W.Got>) -> String:
  match gs:
    case Con{W.AStr{+s}, r}:
      s
    case r:
      "?"

def picked(pick: Bool, got: Bool, ok: Bool, +x: String, +k: U32, +tag: String, +v: String) -> S & W.Next:
  match pick got ok:
    case True{} _ _:
      (S{x, k}, W.Keep{[W.Measure{"pickedm", [W.QFiles{}]}]})
    case False{} True{} _:
      (S{x, handle.of(W.answers([W.QFiles{}], v))}, W.Keep{[]})
    case False{} False{} True{}:
      (S{x ++ "clipok " ++ clip.ok(W.answers([W.QClip{}], v)) ++ ";", k}, W.Draw{[]})
    case False{} False{} False{}:
      upd(String.eq(tag, "go"), String.eq(tag, "dl"), String.eq(tag, "clip") || String.eq(tag, "ask"), String.eq(tag, "visit"), answered(tag), x, k, tag, v)

def update(s: S, i: W.Input) -> S & W.Next:
  match s i:
    case S{+x, +k} W.Input{at, +tag, +v}:
      picked(String.eq(tag, "picked"), String.eq(tag, "pickedm"), String.eq(tag, "clipok"), x, k, tag, v)

def view(s: S) -> W.Html:
  match s:
    case S{+x, k}:
      W.el("div", [], [W.el("button", [W.Prop{"id", "go"}, W.On{"click", "go"}], [W.text("go")]),
                       W.el("input", [W.Prop{"type", "file"}, W.Prop{"id", "pick"}, W.On{"change", "picked"}], []),
                       W.el("input", [W.Prop{"type", "file"}, W.Prop{"id", "none"}], []),
                       W.el("input", [W.Prop{"type", "file"}, W.Prop{"id", "many"}, W.Prop{"multiple", "true"}], []),
                       W.el("button", [W.Prop{"id", "dl"}, W.On{"click", "dl"}], [W.text("download")]),
                       W.el("button", [W.Prop{"id", "clip"}, W.On{"click", "clip"}], [W.text("copy")]),
                       W.el("button", [W.Prop{"id", "visit"}, W.On{"click", "visit"}], [W.text("visit")]),
                       W.el("button", [W.Prop{"id", "ask"}, W.On{"click", "ask"}], [W.text("ask")]),
                       W.el("p", [W.Prop{"id", "said"}], [W.text(x)])])

def step(s: S, i: W.Input) -> S & W.Out:
  W.app.keep.step(~S, ~update, ~view, s, i)
