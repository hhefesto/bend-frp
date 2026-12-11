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

type S is Data:
  S{+more: Bool, +said: String}

def init() -> S:
  S{False{}, ""}

def upd(go: Bool, ins: Bool, typed: Bool, +more: Bool, +said: String, +v: String) -> S & W.Next:
  match go ins typed:
    case True{} _ _:
      (S{True{}, said}, W.Draw{[]})
    case False{} True{} _:
      (S{more, said}, W.Draw{[W.Insert{"#box", 1, 4, "<b😀>", 2, 5}]})
    case False{} False{} True{}:
      (S{more, said ++ v ++ ";"}, W.Draw{[]})
    case False{} False{} False{}:
      (S{more, said}, W.Draw{[]})

def update(s: S, i: W.Input) -> S & W.Next:
  match s i:
    case S{+m, +x} W.Input{at, +tag, +v}:
      upd(String.eq(tag, "more"), String.eq(tag, "insert"), String.eq(tag, "typed"), m, x, v)

def fo() -> W.Html:
  W.el("foreignObject", [W.Prop{"id", "fo"}], [W.el("p", [W.Prop{"id", "inner"}], [W.text("html")])])

def shapes(more: Bool) -> List<&2, W.Html>:
  match more:
    case True{}:
      [W.el("ellipse", [W.Prop{"id", "dot"}, W.Prop{"cx", "10"}, W.Prop{"cy", "10"}, W.Prop{"rx", "4"}, W.Prop{"ry", "2"}], []),
       W.el("rect", [W.Prop{"id", "added"}, W.Prop{"width", "3"}, W.Prop{"height", "3"}], [W.el("title", [], [W.text("a rect")])]),
       fo()]
    case False{}:
      [W.el("circle", [W.Prop{"id", "dot"}, W.Prop{"cx", "10"}, W.Prop{"cy", "10"}, W.Prop{"r", "4"}], []), fo()]

def view(s: S) -> W.Html:
  match s:
    case S{+m, +x}:
      W.el("div", [], [
        W.el("svg", [W.Prop{"id", "pic"}, W.Prop{"viewBox", "0 0 20 20"}, W.Prop{"width", "20"}, W.Prop{"height", "20"}],
          shapes(m)),
        W.el("p", [W.Prop{"id", "beside"}], [W.text("beside")]),
        W.el("button", [W.Prop{"id", "more"}, W.On{"click", "more"}], [W.text("more")]),
        W.el("textarea", [W.Prop{"id", "box"}, W.On{"input", "typed"}], []),
        W.el("button", [W.Prop{"id", "insert"}, W.On{"click", "insert"}], [W.text("insert")]),
        W.el("p", [W.Prop{"id", "said"}], [W.text(x)])])

def step(s: S, i: W.Input) -> S & W.Out:
  W.app.keep.step(~S, ~update, ~view, s, i)
