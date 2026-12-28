import Base
import ../Web.bend as W

# SVG and Insert on a small page (probe/svg.html; probe/browser.sh drives it
# in WebKit). An svg element and what it holds are made in SVG's namespace,
# as the page is first drawn, as an element is added inside one (more: a
# rect), and as one is made again in its place (more: the circle becomes an
# ellipse); a foreignObject's inside, and what is beside the svg, are HTML.
# Insert: the box's text from 1 to 4 (UTF-16 units: the b and the emoji
# after it) replaced, the result's 2 to 5 selected; the box's input event
# says what the box then holds (said).
#
# Then, told in got: a double click's point in the svg's own units
# (QSvgPt, the svg drawn at twice its viewBox: a click 20 px right of its
# corner is at 10), in tenths; a check box's change, carrying whether it is
# checked (data-carry="checked"); and SetAttr putting points on the
# polyline #line, which the view does not write (so a redraw keeps them).
# Resync: the fields in #form set back to what the view says, but the one
# with the caret. Shut: a press (the document's mousedown, captured) shuts
# the open details.menu it is not in. SvgPng (png): #plain as a PNG at
# twice its viewBox.
# QSvgAt: the double click's point again, exact, as JavaScript writes it.

type S is Data:
  S{+more: Bool, +said: String, +got: String}

def init() -> S:
  S{False{}, "", ""}

def tenths(x: F32) -> String:
  U32.show(F32.to_u32(F32.round(F32.mul(x, 10.0))))

def pt.of(p: W.SvgPt) -> String:
  match p:
    case W.SvgPt{f, x, y}:
      Bool.pick(String, f, "found", "lost") ++ " " ++ tenths(x) ++ " " ++ tenths(y)

def at.of(p: W.SvgAt) -> String:
  match p:
    case W.SvgAt{f, x, y}:
      Bool.pick(String, f, "found", "lost") ++ " " ++ x ++ " " ++ y

def pt.got(g: W.Got) -> String:
  match g:
    case W.ASvgPt{p}:
      pt.of(p)
    case W.ASvgAt{p}:
      "at " ++ at.of(p)
    case other:
      "other"

def pt.show(gs: List<&2, W.Got>) -> String:
  match gs:
    case Con{g, rest}:
      pt.got(g) ++ " " ++ pt.show(rest)
    case Nil{}:
      "none"

# QSvgPt (rounded to thousandths, read as F32) and QSvgAt (as JavaScript
# writes the numbers)
def pt.qs() -> List<&2, W.Query>:
  [W.QSvgPt{"#pic"}, W.QSvgAt{"#pic"}]

# the rest: png (SvgPng); files, a file input's change carrying how many
# files it has chosen (data-carry="files.length"); svgfile and svgfilepng
# (SvgFile: #fig as an SVG file, and as a PNG at twice its viewBox)
def upd.rest.at(files: Bool, +tag: String, +more: Bool, +said: String, +got: String, +v: String) -> S & W.Next:
  match files:
    case True{}:
      (S{more, said, got ++ "files " ++ v ++ ";"}, W.Draw{[]})
    case False{}:
      (S{more, said, got}, W.Draw{Bool.pick(List<&2, W.Effect>, String.eq(tag, "png"), [W.SvgPng{"#plain", "pic.png", 2.0}], Bool.pick(List<&2, W.Effect>, String.eq(tag, "svgfile"), [W.SvgFile{"#fig", "fig.svg", 0}], Bool.pick(List<&2, W.Effect>, String.eq(tag, "svgfilepng"), [W.SvgFile{"#fig", "fig.png", 2}], Bool.pick(List<&2, W.Effect>, String.eq(tag, "shut"), [W.Shut{"details.menu"}], []))))})

def upd.sent(sd: Bool, st: Bool, +tag: String, +more: Bool, +said: String, +got: String, +v: String) -> S & W.Next:
  match sd st:
    case True{} _:
      (S{more, said, got}, W.Draw{[W.Send{"sent", "v1 ü"}]})
    case False{} True{}:
      (S{more, said, got ++ "sent " ++ v ++ ";"}, W.Draw{[]})
    case False{} False{}:
      upd.rest.at(String.eq(tag, "files"), tag, more, said, got, v)

def upd.rest(+tag: String, +more: Bool, +said: String, +got: String, +v: String) -> S & W.Next:
  upd.sent(String.eq(tag, "send"), String.eq(tag, "sent"), tag, more, said, got, v)

def upd.more(go: Bool, ins: Bool, typed: Bool, rs: Bool, +tag: String, +more: Bool, +said: String, +got: String, +v: String) -> S & W.Next:
  match go ins typed rs:
    case True{} _ _ _:
      (S{True{}, said, got}, W.Draw{[]})
    case False{} True{} _ _:
      (S{more, said, got}, W.Draw{[W.Insert{"#box", 1, 4, "<b😀>", 2, 5}]})
    case False{} False{} True{} _:
      (S{more, said ++ v ++ ";", got}, W.Draw{[]})
    case False{} False{} False{} True{}:
      (S{more, said, got}, W.Draw{[W.Resync{"#form"}]})
    case False{} False{} False{} False{}:
      upd.rest(tag, more, said, got, v)

def upd(start: Bool, pt: Bool, tick: Bool, pts: Bool, +tag: String, +more: Bool, +said: String, +got: String, +v: String) -> S & W.Next:
  match start pt tick pts:
    case True{} _ _ _:
      (S{more, said, got}, W.Draw{[W.listen("pt", W.SDoc{}, "dblclick", pt.qs()), W.listen.capture("shut", W.SDoc{}, "mousedown", [])]})
    case False{} True{} _ _:
      (S{more, said, got ++ "pt " ++ pt.show(W.answers(pt.qs(), v)) ++ ";"}, W.Draw{[]})
    case False{} False{} True{} _:
      (S{more, said, got ++ "tick " ++ v ++ ";"}, W.Draw{[]})
    case False{} False{} False{} True{}:
      (S{more, said, got}, W.Draw{[W.SetAttr{"#line", "points", "1,2 3,4"}]})
    case False{} False{} False{} False{}:
      upd.more(String.eq(tag, "more"), String.eq(tag, "insert"), String.eq(tag, "typed"), String.eq(tag, "resync"), tag, more, said, got, v)

def update(s: S, i: W.Input) -> S & W.Next:
  match s i:
    case S{+m, +x, +g} W.Input{at, +tag, +v}:
      upd(String.eq(tag, "start"), String.eq(tag, "pt"), String.eq(tag, "ticked"), String.eq(tag, "pts"), tag, m, x, g, v)

def fo() -> W.Html:
  W.el("foreignObject", [W.Prop{"id", "fo"}], [W.el("p", [W.Prop{"id", "inner"}], [W.text("html")])])

def line() -> W.Html:
  W.el("polyline", [W.Prop{"id", "line"}, W.Prop{"fill", "none"}, W.Prop{"stroke", "black"}], [])

def shapes(more: Bool) -> List<&2, W.Html>:
  match more:
    case True{}:
      [line(),
       W.el("ellipse", [W.Prop{"id", "dot"}, W.Prop{"cx", "10"}, W.Prop{"cy", "10"}, W.Prop{"rx", "4"}, W.Prop{"ry", "2"}], []),
       W.el("rect", [W.Prop{"id", "added"}, W.Prop{"width", "3"}, W.Prop{"height", "3"}], [W.el("title", [], [W.text("a rect")])]),
       fo()]
    case False{}:
      [line(), W.el("circle", [W.Prop{"id", "dot"}, W.Prop{"cx", "10"}, W.Prop{"cy", "10"}, W.Prop{"r", "4"}], []), fo()]

def view(s: S) -> W.Html:
  match s:
    case S{+m, +x, +g}:
      W.el("div", [], [
        W.el("svg", [W.Prop{"id", "pic"}, W.Prop{"viewBox", "0 0 20 20"}, W.Prop{"width", "40"}, W.Prop{"height", "40"}],
          shapes(m)),
        W.el("p", [W.Prop{"id", "beside"}], [W.text("beside")]),
        # an svg with no foreignObject (one with HTML inside taints the
        # canvas it is drawn on, and the browser then gives no PNG)
        W.el("svg", [W.Prop{"id", "plain"}, W.Prop{"viewBox", "0 0 20 20"}, W.Prop{"width", "30"}], [W.el("rect", [W.Prop{"width", "10"}, W.Prop{"height", "10"}, W.Prop{"fill", "red"}], [])]),
        W.el("button", [W.Prop{"id", "more"}, W.On{"click", "more"}], [W.text("more")]),
        W.el("textarea", [W.Prop{"id", "box"}, W.On{"input", "typed"}], []),
        W.el("button", [W.Prop{"id", "insert"}, W.On{"click", "insert"}], [W.text("insert")]),
        W.el("input", [W.Prop{"type", "checkbox"}, W.Prop{"id", "tick"}, W.Prop{"data-carry", "checked"}, W.On{"change", "ticked"}], []),
        W.el("button", [W.Prop{"id", "pts"}, W.On{"click", "pts"}], [W.text("points")]),
        W.el("button", [W.Prop{"id", "png"}, W.On{"click", "png"}], [W.text("png")]),
        # a figure to export (SvgFile): its ink in the page's stylesheet
        # (svg.html's), a hidden circle and a .hidden rect left out
        W.el("svg", [W.Prop{"id", "fig"}, W.Prop{"viewBox", "0 0 20 20"}],
          [W.el("rect", [W.Prop{"class", "inked"}, W.Prop{"width", "10"}, W.Prop{"height", "10"}], []),
           W.el("circle", [W.Prop{"cx", "5"}, W.Prop{"cy", "5"}, W.Prop{"r", "2"}, W.Prop{"visibility", "hidden"}], []),
           W.el("rect", [W.Prop{"class", "hidden"}, W.Prop{"width", "4"}, W.Prop{"height", "4"}], [])]),
        W.el("button", [W.Prop{"id", "svgfile"}, W.On{"click", "svgfile"}], [W.text("svg file")]),
        W.el("button", [W.Prop{"id", "svgfilepng"}, W.On{"click", "svgfilepng"}], [W.text("svg file as png")]),
        # a file input that tells how many files it has chosen
        W.el("input", [W.Prop{"type", "file"}, W.Prop{"id", "files"}, W.Prop{"multiple", ""}, W.Prop{"data-carry", "files.length"}, W.On{"change", "files"}], []),
        # a select whose value no option has: none chosen
        W.el("select", [W.Prop{"id", "none-pick"}, W.Prop{"value", "z"}], [W.el("option", [W.Prop{"value", "a"}], [W.text("a")]), W.el("option", [W.Prop{"value", "b"}], [W.text("b")])]),
        W.el("div", [W.Prop{"id", "form"}], [
          W.el("input", [W.Prop{"type", "text"}, W.Prop{"id", "kept"}, W.Prop{"value", "v0"}], []),
          W.el("input", [W.Prop{"type", "checkbox"}, W.Prop{"id", "kept-on"}, W.Prop{"checked", "checked"}], []),
          W.el("select", [W.Prop{"id", "kept-pick"}, W.Prop{"value", "b"}],
            [W.el("option", [W.Prop{"value", "a"}], [W.text("a")]), W.el("option", [W.Prop{"value", "b"}, W.Prop{"selected", "selected"}], [W.text("b")])]),
          W.el("input", [W.Prop{"type", "text"}, W.Prop{"id", "kept-caret"}, W.Prop{"value", "c0"}], [])]),
        W.el("button", [W.Prop{"id", "resync"}, W.On{"click", "resync"}], [W.text("resync")]),
        # Send: an input made at once (sent, its value)
        W.el("button", [W.Prop{"id", "send"}, W.On{"click", "send"}], [W.text("send")]),
        # two menus: a press shuts the open ones it is not in (Shut)
        W.el("details", [W.Prop{"id", "menu-a"}, W.Prop{"class", "menu"}], [W.el("summary", [], [W.text("a")]), W.el("button", [W.Prop{"id", "in-a"}], [W.text("in a")])]),
        W.el("details", [W.Prop{"id", "menu-b"}, W.Prop{"class", "menu"}], [W.el("summary", [], [W.text("b")])]),
        W.el("p", [W.Prop{"id", "said"}], [W.text(x)]),
        W.el("p", [W.Prop{"id", "got"}], [W.text(g)])])

def step(s: S, i: W.Input) -> S & W.Out:
  W.app.keep.step(~S, ~update, ~view, s, i)
