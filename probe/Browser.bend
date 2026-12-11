import Base
import ../Web.bend as W

# The browser layer on a small page (probe/browser.html; probe/browser.sh
# drives it in WebKit): the page read (Measure), an event listened to and its
# default stopped by a decision in Bend (Listen, Prevent), steps that keep the
# view (Keep: no view made, no diff), HTML put into ready-made HTML (Graft,
# Mark), what the view leaves alone set (SetClass), files given to the page
# (the first read back as a data: URL), and a failure told. The state says
# what came back, so the view (and the driver) can check it.

type S is Data:
  S{+read: String, +keys: U32, +stopped: U32, +grafted: Bool, +quiet: U32, +files: String, +failed: String}

def init() -> S:
  S{"", 0, 0, False{}, 0, "", ""}

def q.read() -> List<&2, W.Query>:
  [W.QBox{"#out"}, W.QBoxes{"#list > li"}, W.QProp{"#box", "value"}, W.QWin{}, W.QBox{"#nothing"}]

def q.key() -> List<&2, W.Query>:
  [W.QEvent{"key"}, W.QTarget{"#box", ""}]

def ats.ids(xs: List<&2, W.At>) -> List<&2, String>:
  match xs:
    case Nil{}:
      []
    case Con{W.At{i, t, b}, r}:
      i <> ats.ids(r)

def found(+f: Bool) -> String:
  Bool.pick(String, f, "found", "none")

# What a Measure read, as words: whether the box is there and shown, the
# list's ids, the value typed (any text, as it was), whether the window has
# a height, and that an element not there is not found.
def read.words(gs: List<&2, W.Got>) -> String:
  match gs:
    case [W.ABox{W.Box{+f, t, b, +h, w, +hd}}, W.ABoxes{xs}, W.AProp{v}, W.AWin{W.Win{y, +wh, ww, p, vt, vh, fx}}, W.ABox{W.Box{+f2, t2, b2, h2, w2, hd2}}]:
      found(f) ++ Bool.pick(String, F32.is_gt(h, 0.0), " tall", " flat") ++ Bool.pick(String, hd, " hidden", "")
        ++ " | " ++ String.join(ats.ids(xs), ",") ++ " | " ++ Maybe.default(&2, String, v, "?")
        ++ " | " ++ Bool.pick(String, F32.is_gt(wh, 0.0), "window", "no window") ++ " | " ++ found(f2)
    case _:
      "unread"

def files.words(xs: List<&2, W.Picked>) -> String:
  match xs:
    case Nil{}:
      ""
    case Con{W.Picked{h, +n, +k, +sz}, r}:
      n ++ " " ++ k ++ " " ++ U32.show(sz) ++ ";" ++ files.words(r)

def files.of(gs: List<&2, W.Got>) -> String:
  match gs:
    case [W.AFiles{xs}]:
      files.words(xs)
    case _:
      "?"

# the first file given, read as a data: URL
def files.read(gs: List<&2, W.Got>) -> List<&2, W.Effect>:
  match gs:
    case [W.AFiles{Con{W.Picked{h, n, k, sz}, r}}]:
      [W.ReadUrl{"url", h}]
    case _:
      []

def url.of(p: Maybe<&2, String> & List<&2, String>) -> String:
  match p:
    case (Some{u}, r):
      u
    case (None{}, r):
      "unread"

# A key on the page: x in the box is stopped (its default, typing an x,
# does not happen: the decision is made here, as the event is dispatched),
# others go on.
def key.stop(gs: List<&2, W.Got>) -> Bool:
  match gs:
    case [W.AStr{+k}, W.ATarget{W.Target{+f, a, t, i}}]:
      String.eq(k, "x") && f
    case _:
      False{}

def on.key(stop: Bool, s: S) -> S & W.Next:
  match stop s:
    case True{} S{r, +n, +st, g, q, f, e}:
      (S{r, (n + 1 : U32), (st + 1 : U32), g, q, f, e}, W.Draw{[W.Prevent{}]})
    case False{} S{r, +n, st, g, q, f, e}:
      (S{r, (n + 1 : U32), st, g, q, f, e}, W.Draw{[]})

# A Keep: the count goes up, the view is not made again (so it still shows
# the count as it was), and the class goes on.
def on.quiet(s: S) -> S & W.Next:
  match s:
    case S{r, n, st, g, +q, f, e}:
      (S{r, n, st, g, (q + 1 : U32), f, e}, W.Keep{[W.SetClass{"#out", "quiet", True{}}]})

# A recursion that is no loop: a frame a step, past what a JavaScript stack
# holds, so the step throws (as every step did on an iPhone on 11-23), and
# runtime.js tells the app (Fails).
def deep(n: Nat) -> Nat:
  match n:
    case 0n:
      0n
    case 1n+p:
      1n+deep(p)

def on.tag(start: Bool, measure: Bool, read: Bool, key: Bool, graft: Bool, q: Bool, fl: Bool, boom: Bool, failed: Bool, url: Bool, s: S, +v: String) -> S & W.Next:
  match start measure read key graft q fl boom failed url s:
    case _ _ _ _ _ _ _ _ _ True{} S{r, n, st, g, q, f, e}:
      (S{r, n, st, g, q, f ++ " " ++ url.of(W.rd.prop(W.fields(v))), e}, W.Draw{[]})
    case True{} _ _ _ _ _ _ _ _ _ t:
      (t, W.Draw{[W.listen("key", W.SDoc{}, "keydown", q.key()), W.Fails{"failed", "#fail"}]})
    case False{} True{} _ _ _ _ _ _ _ _ t:
      (t, W.Keep{[W.Measure{"read", q.read()}]})
    case False{} False{} True{} _ _ _ _ _ _ _ S{r, n, st, g, q, f, e}:
      (S{read.words(W.answers(q.read(), v)), n, st, g, q, f, e}, W.Draw{[]})
    case False{} False{} False{} True{} _ _ _ _ _ _ t:
      on.key(key.stop(W.answers(q.key(), v)), t)
    case False{} False{} False{} False{} True{} _ _ _ _ _ S{r, n, st, +g, q, f, e}:
      (S{r, n, st, Bool.not(g), q, f, e}, W.Draw{[]})
    case False{} False{} False{} False{} False{} True{} _ _ _ _ t:
      on.quiet(t)
    case False{} False{} False{} False{} False{} False{} True{} _ _ _ S{r, n, st, g, q, f, e}:
      (S{r, n, st, g, q, files.of(W.answers([W.QFiles{}], v)), e}, W.Draw{files.read(W.answers([W.QFiles{}], v))})
    case False{} False{} False{} False{} False{} False{} False{} True{} _ _ t:
      (t, W.Draw{[W.SetVar{"--deep", Nat.show(deep(300000n))}]})
    case False{} False{} False{} False{} False{} False{} False{} False{} True{} _ S{r, n, st, g, q, f, e}:
      (S{r, n, st, g, q, f, v}, W.Draw{[]})
    case False{} False{} False{} False{} False{} False{} False{} False{} False{} _ t:
      (t, W.Keep{[]})

def update(s: S, i: W.Input) -> S & W.Next:
  match i:
    case W.Input{at, +tag, +v}:
      on.tag(String.eq(tag, "start"), String.eq(tag, "measure"), String.eq(tag, "read"), String.eq(tag, "key"),
             String.eq(tag, "graft"), String.eq(tag, "quiet"), String.eq(tag, "files"), String.eq(tag, "boom"),
             String.eq(tag, "failed"), String.eq(tag, "url"), s, v)

def grafts(on: Bool) -> List<&2, W.Attr>:
  match on:
    case True{}:
      [W.Graft{"q1", "<b class=\"g\">grafted</b>"}, W.Mark{"q1", "on sel"}]
    case False{}:
      []

def view(s: S) -> W.Html:
  match s:
    case S{+r, +n, +st, +g, +q, +f, +e}:
      W.el("div", [W.cls("probe")],
        [W.el("textarea", [W.Prop{"id", "box"}], []),
         W.el("button", [W.Prop{"id", "measure"}, W.On{"click", "measure"}], [W.text("measure")]),
         W.el("button", [W.Prop{"id", "graft"}, W.On{"click", "graft"}], [W.text("graft")]),
         W.el("button", [W.Prop{"id", "quiet"}, W.On{"click", "quiet"}], [W.text("quiet")]),
         W.el("button", [W.Prop{"id", "boom"}, W.On{"click", "boom"}], [W.text("boom")]),
         W.el("ul", [W.Prop{"id", "list"}], [W.el("li", [W.Prop{"id", "a"}], [W.text("a")]), W.el("li", [W.Prop{"id", "b"}], [W.text("b")])]),
         W.HRaw{"div", "", W.Prop{"id", "raw"} <> grafts(g), "<p id=\"q1\" class=\"ask\">a question?</p>"},
         W.el("p", [W.Prop{"id", "out"}], [W.text(r)]),
         W.el("p", [W.Prop{"id", "keys"}], [W.text(U32.show(n) ++ " " ++ U32.show(st))]),
         W.el("p", [W.Prop{"id", "quiets"}], [W.text(U32.show(q))]),
         W.el("p", [W.Prop{"id", "files"}], [W.text(f)]),
         W.el("p", [W.Prop{"id", "failed"}], [W.text(e)]),
         W.el("p", [W.Prop{"id", "fail"}, W.Once{"hidden", ""}], [])])

def step(s: S, i: W.Input) -> S & W.Out:
  W.app.keep.step(~S, ~update, ~view, s, i)
