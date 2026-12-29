# bend-frp

Functional reactive programming in [Bend](https://bend-lang.com), after
Conal Elliott: a precise meaning first, and an implementation proved to
agree with it. A web layer on top (as reflex-dom is to reflex) builds pages
whose state is a behavior of their input events. First user: mugen-web's
chat, ported from Reflex-DOM.

The name says what it is: FRP for Bend.

Status: the core is proved (`bend PROOF.bend --verdict` prints ALL PROOFS
CHECK) and the web layer runs a real page: mugen-web's chat
([`bend` branch](https://github.com/hhefesto/mugen-web/tree/bend), `web/`). A small
one is in `examples/todo`.

## The meaning

- `Time` means a real number of seconds: dense, so between any two moments
  there is another (see "Time" below for how it is held).
- `Behavior<A>` means a function `Time -> A`.
- `Event<A>` means a list of occurrences `(Time, A)` in time order.

Every operation is defined by what it does to meanings, and every instance
agrees with the meaning's own (Elliott's type class morphisms):

| bend-frp | its meaning |
|---|---|
| `B.map(f, b)` | `t => f(b(t))` |
| `B.pure(x)` | `t => x` |
| `B.ap(bf, bx)` | `t => bf(t)(bx(t))` |
| `B.time` | `t => t` |
| `B.warp(f, b)` | `t => b(f(t))`: `b` on another clock (Elliott's time transformation) |
| `B.delay(d, b)`, `B.faster(k, b)` | `B.warp` by `t => t - d`, by `t => k * t` |
| `B.seconds` | `t =>` the seconds of `t` as an `F32`, for arithmetic |
| `E.map(f, e)` | each occurrence's value through `f` |
| `E.filter(p, e)` | the occurrences whose value passes `p` |
| `E.merge(e1, e2)` | both, in time order (`e1` first at equal times) |
| `E.never` | no occurrences |
| `E.accum(f, x, e)` | each occurrence carries `f` folded over the values so far, from `x` |
| `B.stepper(x, e)` | `x` before `e`'s first occurrence, then its latest value |
| `B.switcher(fam, k, e)` | `fam(k)`, then `fam` of each key `e` delivers, from its occurrence on (a behavior is a closure, which an occurrence cannot carry, so `e` carries keys into a family) |
| `E.snapshot(f, e, b)` | each occurrence `(t, a)` as `(t, f(a, b(t)))` |
| `E.snapshot.stepper(f, e, x, d)` | `E.snapshot(f, e, B.stepper(x, d))`, with the behavior as data |

`Dyn.bend` adds dynamic values (Reflex's `Dynamic`, Elliott's reactive
value): a `Dyn<A>` is a first value and an event of later values, and it
means a behavior with the event of its changes:

| bend-frp | its meaning |
|---|---|
| `Dyn.current(d)` | `B.stepper(first value, changes)` |
| `Dyn.updated(d)` | its changes |
| `Dyn.hold(x, e)` (`holdDyn`) | `x`, then each value `e` delivers |
| `Dyn.fold(f, x, e)` (`foldDyn`) | at `t`, `f` folded from `x` over `e`'s values before `t`; changes at each of `e`'s occurrences |
| `Dyn.pure(x)` (`constDyn`) | `x`, never changing |
| `Dyn.map(f, d)` | current: `t => f(current(d)(t))`; changes when `d` does |
| `Dyn.zip(da, db)`, `Dyn.zip_with(f, da, db)` (`zipDyn`, `zipDynWith`) | current: the pair of currents, `f` of both; changes when either does, once when both change at one time |
| `Dyn.join(dd)` | current: `t => current(current(dd)(t))(t)` |

A `Dyn` of functions cannot be built (an event's values are data, and a
closure is not), so the applicative is `zip` and `zip_with`: Elliott's
morphism law for it is that current of a zip is the pair of currents.

`Ops.bend` adds reflex's other event combinators:

| bend-frp | its meaning |
|---|---|
| `E.merge_with(f, e1, e2)` (`mergeWith`) | both in time order; where both occur at one time, one occurrence of `f` of the two values |
| `E.leftmost(e1, e2)` | `merge_with`, keeping `e1`'s value |
| `E.difference(e1, e2)` | `e1`'s occurrences at times `e2` does not occur |
| `E.gate(b, e)` | `e`'s occurrences at times `b` is `True` |
| `E.head(e)`, `E.tail(e)` (`headE`, `tailE`) | the first occurrence; the others |
| `E.take(e, n)`, `E.drop(e, n)` | the first `n`; the others |
| `E.fan(e)`, `E.select(same, e, k)` | keyed values spread one per key; the values at key `k`, in place |
| `E.delay(d, e)` | each occurrence `d` later |
| `E.debounce(d, e)` | an occurrence, `d` later, if the next does not come before then |
| `E.throttle(d, e)` | the first occurrence, then each at least `d` after the last that passed |

`throttle` here passes the leading occurrence and drops the rest of a burst;
reflex's also fires the burst's last at the end of the window.

What bend-frp leaves out, on purpose:

- **A behavior's "changes" event.** A behavior that varies continuously has
  no discrete changes, so `updated` (Reflex) has no meaning for it. Only a
  `Dyn` has one.
- **Frames and ticks in the interface.** Sampling is the renderer's
  business: a view is sampled when an input arrives, and on display frames
  only while it depends on `B.time`.

## Time

Elliott's time is the reals, and his implementations held it as a `Double`
(`type Time = Double` in Fran; `TimeT = Double` in Reactive, whose events and
behaviors take any ordered time type). A `Double` is not continuous, yet it did
the job, for four reasons:

1. **The meaning is over the reals, and programs are written against the
   meaning.** No operation asks for "the next moment" or counts ticks: a
   program compares times, adds durations and samples. The representation
   shows only as rounding, as `Double` stands in for the reals in any
   numerical code.
2. **Sampling is chosen last.** A program says what a value is at every time;
   the runtime decides when to look. The resolution never leaks into the
   program, and composing (transforming time, integrating) does not amplify
   sampling artifacts (Elliott, *Why program with continuous time?*).
3. **Its resolution is far finer than any clock that stamps an input.** 53
   bits of mantissa are under a microsecond for a century of seconds, so two
   inputs never collapse into one time, and order is all an event needs.
4. **It is a number.** `time` goes into arithmetic (`sin time`, durations,
   scaling), and it has infinities for "never" (Reactive's `AddBounds`).

bend-frp held time as `U32` milliseconds. That kept 1 and 2, but not 3 or 4:
it wrapped after 49.7 days, two quick inputs could share a millisecond (so a
sample could miss a value set just before it), and `B.time` was a count of
milliseconds.

Bend has no 64-bit float. `F32` (24-bit mantissa) is coarser than a
millisecond once a page has been open 4.6 hours, and its operations are
primitives whose laws cannot be proved. So bend-frp holds `Time` as 64-bit
fixed-point seconds, `Time{sec, frac}`, the fraction in units of 2^-32 s.
It does what the `Double` did, all four:

1. The meaning is still the reals, and programs only compare (`Time.lt`,
   `Time.le`), do arithmetic and sample.
2. The runtime still picks the times to sample at.
3. It resolves 0.23 ns for 136 years, and the runtime never gives two inputs
   one time: `Web.bend`'s `stamp` passes the clock's reading through
   `Time.after(last, now)`, which is the reading when it is past the last
   input's time and the next time after that one otherwise, and the laws
   prove it after the last (`time_after`).
4. It is a number: `Time.add`, `Time.sub`, `Time.mul` (two times as numbers:
   `Time{2, 2^31}` is 2.5), `Time.scale` (by a whole number), and to and from
   numbers: `Time.to_f32` (for the sine of time; within a microsecond for the
   first 16 s, a millisecond for 4.6 hours), `Time.from_f32`, `Time.from_ms`
   and `Time.from_clock` (whole seconds, milliseconds and the part of one, as
   `runtime.js` reads `performance.now()`). For behaviors: `B.warp` (Elliott's
   time transformation), `B.delay`, `B.faster` and `B.seconds`. It needs no
   infinities: `never` is the event with no occurrences.

Unlike a `Double` it orders exactly, by a plain definition on Base's 32-bit
words, so the order's laws are proved: it is a strict total order, as the
reals' is. The arithmetic is checked against values worked out by hand
(`probe/Time.bend`, the flake's `time` check), not proved: a proof would go
through 32-bit multiplication and `F32` primitives, which Bend's checker does
not reduce on unknown values. It wraps past 2^32 s.

## Laws

`LAWS.bend` states the laws; `PROOF.bend` proves them (`bend PROOF.bend` prints
ALL PROOFS CHECK when every law holds; `--verdict` rechecks with BendTT's kernel):

- behaviors, Elliott's type class morphisms (each pointwise, at every `t`):
  `map` keeps identity and composes; `ap`'s four applicative laws (identity,
  composition, homomorphism, interchange); `map(f, b)` is `ap(pure(f), b)`;
  `time` at `t` is `t`;
- events: `map` keeps identity and composes; the meanings of `map` (each
  occurrence keeps its time, its value goes through `f`), `filter` (exactly the
  occurrences whose value passes, in place) and `merge` (of two first
  occurrences the earlier goes first, `e1`'s at equal times), each stated
  occurrence by occurrence, so that with `never` (`merge`'s identity on both
  sides) they pin the operation down;
- `stepper` at `t` is the value of the last occurrence strictly before `t`, or
  its first value when there is none; sampled after all of an event it is the
  event's last value;
- `switcher` at `t` is the family's behavior for the key the keys' stepper
  holds at `t`;
- `snapshot`: each occurrence keeps its time and pairs its value with the
  behavior's at that time;
- machines agree with the meaning: `E.run` of `lift` is `E.map`, of `accum` is
  `E.accum`; `then` is composition (`E.run` of `then(a, b)` is `b` over `a`'s
  outputs, the morphism of the category of machines into functions on events);
  `each` over an event is the machine over the event spread;
- `par`: each half of its output is that machine alone (`E.run` of `par`,
  mapped through `Both.fst` or `Both.snd`);
- `E.snapshot` at `B.stepper(x, d)` is `E.snapshot.stepper(f, e, x, d)`;
- `switch` agrees with the meaning: over an event of inputs (`Fire`) and keys
  (`Set`), its outputs are `E.switched`'s: the inputs before the first key
  through the machine it runs, then from each key on the inputs before the
  next through that key's machine from its start;
- `snap` agrees with the meaning: over one event of samples (`Fire`) and
  values (`Set`) whose order `snap.ok` accepts (no value set before a sample
  listed ahead of it, every sample listed after a value later than it: two
  time-ordered events merged, samples first at equal times), the samples it
  answers are the samples snapshotted against the values' stepper;
- time: `Time.lt` is a strict total order (no time is before itself, before
  is transitive, and two times neither before the other are one time);
  `Time.tick(t)` is after `t`; `Time.after(last, now)` is after `last`, and is
  `now` when `now` is past `last` (short of the end of time, 136 years on);
- time transformation (Elliott's): warping by the identity changes nothing,
  two warps are one by the composite clock, `time` warped is the warp, and
  `delay` and `faster` are warps;
- every operation keeps events in time order (`E.ordered`): `map`, `accum`,
  `snapshot` and any machine (`E.run`) keep every time, so an event is in
  order after them exactly when it was before; `filter` and `justs` keep the
  order; `merge` of two ordered events is ordered; `flat`, which spreads
  values at one time, keeps it;
- `merge` is associative;
- `Dyn`: current of `hold` is the stepper and its updated is the event; current
  of `fold` at `t` is the fold of the values before `t`, and its updated is
  `E.accum`; `pure` is constant and never changes; current of `map` is the
  map of current, its updated is the map of updated, and `map` keeps identity
  and composes; current of `zip` is the pair of currents, of `zip_with` `f`
  of both; current of `join` at `t` is current at `t` of current of the outer
  at `t`; `join` of `pure` and `join` of `map(pure)` are the `Dyn` itself;
- the combinators of `Ops.bend`, each pinned down occurrence by occurrence:
  `merge_with` against `never` on both sides and at its two first
  occurrences (the earlier first, `f` of both at one time), `leftmost` at one
  time; `difference` against `never`, keeping an occurrence `e2` has none at
  and dropping one it has; `gate` keeping where `b` is `True` and dropping
  where it is `False`; `head` then `tail`, and `take` then `drop`, are the
  event, and `head` is `take` of 1; `select` keeping the occurrences at its
  key and dropping the others; `delay` at `never` and at one occurrence;
  `debounce` keeping an occurrence the next does not follow within `d`, and
  dropping one it does; `throttle` passing the first, then passing an
  occurrence at or after the time it waits for and dropping one before it;
  and `gate`, `take`, `drop`, `select` and `fan` keep time order;
- the page's diff (`Web.bend`): applying `diff(a, b)` to `a` gives `b`, and
  applying `diff.kids` of two lists of children to the first gives the second;
  `diff(a, a)` is `EKeep`; escaped text has no `<`, `>` or `"`;
- steps that keep the view (`app.keep`): a Draw's output is `app`'s, a Keep's
  is `Same`, and the page shows the new state's view after a Keep whose view
  is the old one's; the answers the runtime writes read back as they were
  (fields of no characters, of colons and digits);
- a `Fetch`'s answer (`PROPOSED.bend`, proved in `PROOF.bend` beside
  LAWS.bend's): `W.reply` reads back the status and body runtime.js writes,
  whatever the body holds (colons, digits, a newline, nothing), no answer is
  status 0, and `W.reply.ok` is a 2xx (200 and 299 are; 199, 300, 404 and 0
  are not).

The laws are tested by breaking the library on purpose, one mistake at a time
(`probe/mutants.sh`): a `map` that drops occurrences or shifts their times, a
`merge` that ignores time, puts `e2` first at equal times, puts the later
first, or drops an occurrence when its left side is empty, a `filter` that
keeps everything or inverts its test, `time` off by one, `ap` sampling its
function at time 0, an inclusive `stepper`, a `switcher` that ignores its
keys, a `snapshot` that samples late, an `accum` that outputs its old state,
a time order that ignores the fraction, lets a time be before itself, or
means "different", an event order that wants each time strictly later, a
`warp` that ignores its clock, a `delay` that runs early, and machines whose
outputs all happen at time 0; a `Dyn.map` that forgets the changes, a `zip`
that ignores the right side's change, or keeps only the left at a tie, a
`join` that switches to a stale value or keeps the old inner's changes, an
`updated` that never fires; a `merge_with` that keeps one value at a tie, a
`difference` that keeps everything, a `gate` turned round, a `head` that keeps
the rest, a `take` that skips, a `select` that ignores the key, a `delay`
that does not wait, a `debounce` that keeps every occurrence, a
`throttle` that lets all through; a page diff that misses a text's change or an
element's new attributes, keeps old children that should go, or calls a
changed element kept, an escape that lets `<` through; an answer reader
that drops a field of no characters or misreads a length's digits, a Keep
that draws, a graft taken for a mark; a Fetch reader that loses the status,
takes a 3xx for a 2xx, or calls no answer a 200. Each one makes `PROOF.bend`
fail.

`PROOF.bend` fills each law from lemmas in `proof/`: `Logic.bend` (absurdity,
clashes of constructors, the cases of a `Bool`), `Order.bend` (the order of
times, from the bits of a `U32` up), `Events.bend` (`merge` and `filter` one
occurrence at a time, time order, associativity), `Dyn.bend` (steppers of
mapped, folded, zipped and joined events), `Ops.bend` (`merge_with`, `gate`,
`throttle` at one occurrence, `take` then `drop`, `select` in time order) and
`Web.bend` (string and attribute equality is equality; diff then apply gives
the new children; a diff that keeps every child came from equal children).

## Building

`nix develop` gives `bend` (2.0.39, the one horas and ana pin), Lean 4.34.0 with
BendTT for `--verdict`, and node. `nix flake check` runs the gate: the proofs
with `--verdict`, every module checked, the machines of `probe/Snap.bend`
and `probe/Switch.bend` run against their meanings, Time's arithmetic run
against worked values (`probe/Time.bend`), `zip` and `join` against their
meanings (`probe/Dyn.bend`), `Ops.bend`'s combinators against worked values
(`probe/Ops.bend`), a view rendered to HTML and addresses split
(`probe/Page.bend`), the mutants, and the probe, browser and todo
pages bundled (`nix build .#todo` is the todo page's web directory).
`probe/browser.sh` (by hand: it needs a browser, WebKit from nixpkgs) runs
the browser layer's page in headless WebKit.

## How it runs in Bend

Bend closures can be called once, and every recursion must end, so a
behavior cannot be a stored function sampled again and again, nor an
endless stream. So bend-frp runs a network a step at a time, as Base's `App`
runs a window:

- A network's running form is a value `Run{init, step}`: its state (Data),
  and a step from an input to the next state and an output. Operations are
  ordinary defs that build one from others (`then(a, b)` runs `b` on `a`'s
  outputs; its state holds both states).
- The runner takes the network as a template (`~r`), as `App.loop` takes an
  app, so each step builds it afresh and its closures are new each time. A
  user's own functions are top-level defs, or templates (`~f`), which Bend
  inlines and lets you call freely.
- A new input occurrence costs work in the size of the network, not of the
  history. The laws above are what make that the same thing as the
  meaning.

## The web layer

- A view is data (`Web.bend`): an HTML tree with keyed nodes, attributes, and
  handlers named by data rather than closures. An effect is data too (a request,
  a timer, a call to the page's own script), and its answer comes back as an
  input.
- An app means `Event<Input> -> Behavior<View>`: `init()` and `step(state, input)`.
- The page's diff is Bend's: `Web.bend`'s `diff(a, b)` is an edit tree (keep
  a node; build a new one in its place; a text's new text; an element's new
  attributes, and its children's edits: kept in place and edited, dropped, or
  added at the end). `LAWS.bend` proves that applying `diff(a, b)` to `a`
  gives `b` (`page_diff_apply`) and that `diff(a, a)` keeps everything
  (`page_diff_self`). Children compare by place: one whose tag or key changed
  is built afresh, so removing a child from the middle rebuilds those after it.
  The diff runs in the browser, so it is loops: `str.eq` and `diff.kids.loop`
  are tail calls, which Bend's JavaScript makes `for` loops, and take no
  stack per character or per child (an iPhone's JavaScript stack is a fraction
  of a desktop's: mugen-app's chat, whose messages run to thousands of
  characters, overflowed it at every step). `proof/Web.bend` proves the loop
  gives `diff.kids`'s edits (`loop_eq`), and the two laws above of the loop.
- `runtime.js` is what must be JavaScript: it turns DOM events into timed
  `Input` occurrences (their times from `Web.bend`'s `stamp`), calls the step
  (Bend compiles it with `bend page.html -o dist`), and does each edit `diff`
  gives with a DOM call or two. It also builds new nodes, writes an element's
  changed attributes (properties for `value`, `checked`, `disabled` and
  `selected`), keeps the listeners, and does the effects. A step that throws
  is told (`host.error`, and the console) and the page goes on: an input
  whose step throws is dropped, the state as it was; a diff that throws edits
  nothing (the DOM stays the last view); an edit that throws has the page
  built again whole from the new view (the text in its inputs kept;
  `host.rebuilt` then); an effect that throws is skipped. (Before, a throw
  ended the step half way: the state moved on, the DOM did not, the effects
  were lost, and every later step threw again.) `host.input(tag, value)`, if
  there is one, sees every input as it is stepped (a test's trace), and
  `host.timed(tag, step, diff, dom, effects)` how long each part of its step
  took, in milliseconds: the step (the new state and view), the diff, the
  DOM's edits and the effects (a profile; nothing is timed without it).
- Requests: `Http{tag, method, url, body}` (a JSON body; the answer the
  body, or `tag:failed` when the status is not 2xx), and `Fetch{tag,
  method, url, headers, body}`, whose headers are the app's own (a session's
  token, a Content-Type: none is added) and whose answer comes back whatever
  its status, as fields that `W.reply` reads: `W.Reply{status, body}`, status
  0 when no answer came (the network, the page going). A page that needs a
  request's headers or a 4xx's body needs no script of its own for it.
  `Fetched{tag, method, url, headers, body, want}` is a Fetch whose answer
  also carries the response's headers named in `want` (each its value, ""
  when absent or not shown to the page), read by `W.replied`:
  `W.Replied{status, body, heads}` (`W.replied.head(r, n)`; with bend-wire's
  `url.disposition`, a download saved under the server's name). A
  header may be `W.FromCookie{name, cookie}`: its value is that cookie's as
  the request goes (none when there is no such cookie), as a double-submit
  token (servant-auth's `XSRF-TOKEN` as `X-XSRF-TOKEN`) must be: a server
  may set the cookie afresh with any answer, an image's included, so a value
  read earlier and kept in the state can be stale by the time it is sent.
  `Form{tag, method, url, headers, fields, part, sel}` sends a form as a
  browser's form is (multipart/form-data, the type and boundary the
  browser's): the fields (Headers: a name and its text, or a cookie's),
  then the file a file input (`sel`) has chosen as the part `part`, under
  its own name; answered as a Fetch is, or, when no file is chosen, with
  nothing sent and status 0, body "no file". `Forms{tag, method, url,
  headers, fields, first, rest, sel}` sends every file a `multiple` input
  has chosen, in the order chosen: the first as the part `first`, each one
  after it as `rest` and its place among those (`rest0`, `rest1`, ...; with
  `first` "", all of them so, from 0), as reflex-dom's postForms of one
  map does. `Parts{tag, method, url, headers, fields, parts}` sends the
  files of several file inputs as one form: the fields, then each
  `W.Part` in order, `OneFile{name, sel}` the first file `sel` has chosen
  as the part `name`, `EachFile{name, sel}` every one, numbered (`name0`,
  `name1`, ...); an input with none chosen adds nothing (an app that
  needs a file asks `QProp{sel, "value"}` first: "" for none). It is the
  form of a list file, its data files and an optional shifts file.
  `Kept{name, file}` is a file kept by its handle (`QFiles`) as the part
  `name`: one no input holds any longer (the input emptied so the same
  file can be chosen again, or drawn afresh), until `Forget`.
  `Made{name, file, kind, text}` is a file made of the text (UTF-8),
  named `file`, of the type `kind`: a document the page holds, sent as if
  it had been chosen.
- `Prompt{tag, text, value}`: the browser's question with a box, starting
  from `value`, done at once as a `Confirm` is: `Input{tag, fields: 1 and
  the text typed}`, 0 and "" when dismissed (`W.reply`).
- `ReadText{tag, file}`: a file kept by handle (`QFiles`) read whole as
  text, as UTF-8 (a byte order mark dropped) when it is, else as
  Windows-1252: `Input{tag, fields: 1, the text, "utf-8" or
  "windows-1252"}`; 0, why and "" when it cannot be read (`W.replied`, the
  encoding its first header).
- `Download{name, kind, text}`: text the app made offered as a file to
  save (a CSV, an exported SVG), as a page's download link to a blob is.
  The browser may change the name to suit its own rules (WebKit puts `_`
  for a space), so a name of letters, digits, `-`, `_` and `.` stays as
  given. probe/browser.mjs checks Forms, Parts, Download, `Clip`, the
  check box's carry, a file input's, `QSvgPt`, `QSvgAt`, `SvgPng`,
  `SvgFile`, a select's value, `SetAttr` and `Resync` in WebKit.
- `SvgPng{sel, name, scale}`: the SVG `sel` matches, as it shows, drawn on
  white at its viewBox's size times `scale` and offered as a PNG (a plot's
  "Export PNG"); an SVG with a foreignObject taints the canvas, and gives
  none.
- `SvgFile{sel, name, scale}`: the SVG `sel` matches as a file that
  stands alone (a figure's "Export SVG" and "Export PNG"): a copy with
  what is hidden in it left out (`[visibility="hidden"]`, `.hidden`: a
  view's pool of hidden elements is right on the page and wrong in a
  file), the page's CSS rules that match inside it written into a
  `<style>` of its own (its ink is in the page's stylesheet, which a file
  cannot reach), on white paper, its viewBox's size as its width and
  height; `scale` 0 offers that SVG (an XML header first), more a PNG of
  it drawn at `scale` times that size.
- `Clip{text}`: text put on the clipboard, as a page's "Copy" button
  puts it: through the Clipboard API in a secure context, else (a page
  served over plain http on a LAN) through a hidden textarea's copy
  command. Sent from a click's step, which runs while the browser still
  dispatches the click, as a browser asks of a page that writes the
  clipboard.
- `ClipRead{tag}`: the clipboard's text, read through the Clipboard API
  (a secure context, and the browser's leave): `Input{tag, fields: 200
  and the text}`, read as a Fetch's answer (`W.reply`); 0 and "" when
  the page may not read it (a page then asks for the text in a box).
- A check box's or a radio's change carries whether it is checked now
  ("true", "false") when the element has `data-carry="checked"`, as
  reflex-dom's checkedChange does (otherwise its `value`, "on"): an app
  whose box shows a document the server keeps sends what the user set,
  not the flip of what the view last drew. Any other `data-carry` is a
  path of the element's properties, carried as text ("" when it is not
  there): `data-carry="files.length"` on a file input carries how many
  files it has chosen.
- A select's `value` is set once its options are made (as reflex-dom's
  selectElement sets it), so one that no option has chooses none
  (`selectedIndex` -1, as the browser has it) rather than the first.
- Effects (as reflex-dom's): `Http`, `Fetch` and `Form` requests, `After` timers,
  `FocusId` (the focus to an element; `Focus` before Bend 2.0.40's Base took
  that name), `Host`
  (the page's own functions); WebSockets (`WsOpen`, `WsSend`, `WsClose`: an
  input when one opens, one for each message, one when it closes); the page's
  address (`Route`: an input now and at each change, back and forward
  included; `Navigate`: go to an address in the history; `W.path` splits an
  address into the segments to route on); the browser's storage (`StoreSet`,
  `StoreGet`, `StoreDel`, on `localStorage`); and the browser itself (the
  next section).
- Server-side rendering: `W.render(view)` is the view as HTML, for a server to
  send before the script runs: text and attribute values escaped (`LAWS.bend`
  proves escaped text has no `<`, `>` or `"`, `page_escape_safe`), properties
  as attributes, handlers left to the script.

## The browser layer

Until 11-28 a page whose behaviour depends on the browser itself needed a
script of its own beside its Bend (mugen-app's chat had `mugen.js`, 1131
lines). bend-frp gave an app events in and DOM edits out, and effects that
were calls with strings; what it lacked, and that script did:

1. **reading the page**: where elements are and how big (to keep the view
   still as the chat grows above it, to follow its end, to tell which
   message is under the bar), the scroll, the visual viewport (an iPhone's
   keyboard), the focus, computed CSS;
2. **deciding inside an event**: stopping a key's or a paste's default only
   for some, opening a tab (a browser opens one only within a tap);
3. **acting before the next paint**: scrolling back by as much as the chat
   moved, before the user sees it move;
4. **the window's own events and observers**: scroll, resize, the visual
   viewport, touches, the wheel, keys and clicks anywhere, paste, drag and
   drop, images loading, errors and failed promises; sizes changing, an
   element coming near the view;
5. **files**: from a picker, a paste or a drop; read as images and drawn
   again smaller (a phone's photo as a JPEG a model takes); posted as they
   are;
6. **the browser's zone and words** for times ("today"-aware);
7. **HTML inside ready-made HTML** (a question's answers to tap, in a
   message the server rendered);
8. **what the view leaves alone**: a class on the page's root, a CSS
   property, a box's text or caret, a click, an animation played again;
9. **steps that cost nothing**: a scroll redrew the whole view (13 ms with
   142 messages, at every frame).

All of it is in Bend now, as data, and `runtime.js` is the shim that
makes the browser's calls each one names (`Web.bend`'s Query and Effect
types say what each does):

- `Measure{tag, queries}`: the page read (`QWin`, `QBox`, `QBoxes`,
  `QProp`, `QStyle`, `QFocus`, `QLocal`, `QPlace`, `QClip`: whether the
  page may use the clipboard, so an app can show a box to copy from and
  paste into from the start where it may not, and `QClock`: the
  wall clock, seconds since 1970 and milliseconds, for a countdown to a
  date, which an input's time cannot give), answered at once, as
  an input, before the browser draws again. `W.answers(queries, value)`
  reads the answer back as data (`AWin{W.Win{y, h, ...}}`, `ABox{...}`,
  ...), so an app matches on it; any text crosses as it was (`fields`:
  each field its length, `:`, its characters).
- `Listen{tag, src, event, passive, capture, frame, queries}` (`W.listen`,
  `listen.passive`, `listen.capture`, `listen.frame`): an event at the
  window, the document or the visual viewport, with the queries answered as
  it happens, and five that read the event (`QEvent{path}`,
  `QTarget{sel, attr}`, `QFiles`, `QData{kind}`, and `QSvgPt{sel}`: the
  pointer in the user units of an SVG, through the inverse of its screen
  transform, so a plot's viewBox, its scaling and letterboxing, are
  undone; `QSvgAt{sel}` the same point through the svg's own SVGPoint, as
  texts JavaScript wrote, not rounded, for an app that reads them as
  Doubles); `frame` coalesces a burst
  (a scroll) to one input a display frame. `Observe{tag, WResize | WNear,
  sel, queries}`: ResizeObserver and IntersectionObserver, bound again to
  the nodes a redraw makes. `Frame{tag}`: the next display frame.
- Inside the event: an input that an event began, and the inputs its
  measures answer, are stepped while the browser still dispatches it, so
  `Prevent`, `NoBubble`, `EventSet` (a drop's `dropEffect`) and `Open` (a
  tab) act on it.
- The view port and what the view leaves alone: `ScrollTo`, `ScrollBy`,
  `ScrollInto`, `SetVar`, `SetClass`, `Replay`, `SetStyle`, `SetProp`,
  `SetAttr` (an attribute that is no property: an SVG shape's `points`),
  `Resync{sel}` (the form fields under sel, but the one with the caret,
  set back to what the view says, as a view built again would have them:
  a box the user changed that the app's state did not take shows the
  state's again, which a redraw leaves alone as the view did not change),
  `Caret`, `Click`, `Reload`, `Confirm`, `Visit{url}` (the page goes to
  url as a followed link does: a mailto: link a form wrote, its fields
  filled in, opens the reader's mail app).
- A box's text edited as typing would edit it: `Insert{sel, from, to,
  text, start, end}` replaces the span from..to with text through
  `document.execCommand("insertText")` (the box's undo takes it back, its
  input event fires) and selects start..end of the result, the offsets in
  UTF-16 units as the browser counts them (`QProp`'s `selectionStart`).
  A formatting toolbar or a shortcut (Ctrl+B) is this after a `Measure` of
  the box's value and selection.
- SVG: an `svg` element and what it holds are made in SVG's namespace (an
  `svg` made as HTML is parsed and never drawn), as the HTML parser makes
  them, a `foreignObject`'s inside HTML again; the view writes them as it
  writes any element (`HNode{"svg", ...}`).
- The page's scroller: the window, or the element marked
  `data-scroll-root` while its CSS lets it scroll (`overflow-y: auto` or
  `scroll`). Then `QWin`'s scroll and page height are the element's,
  `ScrollTo` and `ScrollBy` move it, a `Listen` to the window's `scroll`
  hears it, and `WNear`'s margin is around it. A page whose fixed bars
  must hold still over an iPhone's keyboard scrolls in such an element:
  with the keyboard up iOS pans what shows as the window scrolls, and the
  fixed bars move with the window (mugen-app's chat, 11-29).
- Files: `QFiles` gives handles; `Decode` (an image's size), `Redraw` (w x h
  on a colour, as a kind, at a quality: a new handle and its size),
  `Upload` (posted as they are: the status and the body), `Forget`.
  `mount(...).files(tag, files)` gives files from elsewhere (a test).
- HTML inside ready-made HTML: two attributes of an `HRaw`, `Graft{id,
  html}` (put at the end of the element with that id) and `Mark{id, cls}`
  (classes added to it). They are attributes, so the diff and its proofs
  hold them as they hold any other (`attr_parts` has two more cases); the
  runtime takes the old ones out (their nodes, the classes they added)
  and puts the new ones in when they change, or when the HTML does.
- Steps that keep the view: `W.app.keep.step` takes an update that answers
  `Draw{effects}` or `Keep{effects}`; a Keep's output is `Same{effects}`,
  and the runtime makes no view and no diff. `LAWS.bend`: a Draw is
  `app`'s step, a Keep is `Same`, and the page then shows the new state's
  view whenever that view is the old one's, which is what an app says by a
  Keep (`page_keep_draw`, `page_keep_keep`, `page_keep_shown`,
  `page_draw_shown`). An app's first step should Draw.
- Failures: `Fails{tag, sel}` has the runtime's failures told to the app
  as an input; if that input fails too (a page whose every step throws),
  the text goes into `sel`, shown.

`probe/Browser.bend` (`probe/browser.html`) is a page of these, and
`probe/browser.sh` drives it in headless WebKit: a measure read back with
any text (colons, digits, emoji, a newline), a key stopped by a decision
made in Bend while it is dispatched, a Keep that draws nothing, a graft put
in and taken out, files given to the page, and a step that overflows the
stack told to the app; then `probe/fetch.html` (`probe/Fetch.bend`), a Fetch
with its own headers and body answered 201 and one answered 404, both read
back in Bend, the first's cookie headers as the cookies were when it went
(one set again after the page started; one with no cookie, so absent),
then a Form with two fields (one a cookie's) and the file the probe chose,
its parts read back by the server, and one with no file chosen, which
sends nothing; then `probe/svg.html` (`probe/Svg.bend`), each element's
namespace as first drawn and after an element is added inside the svg and
one made again in its place, and an Insert across an emoji, its selection,
its input event and its undo (`fails: []`). mugen-app's chat is the large one:
its browser tests (`web/test/`, iPhone and desk) gave the same reports on
its Bend page as on the mugen.js one.

## A widget kit

`Kit.bend` (prefix `kit.`) is what reflex-dom's `el`, `elClass`,
`elAttr`, `text`, a router's link and an input with its `holdDyn` are to a
Reflex page: functions that build a view and name its inputs by tags, so
a page reads like the Reflex one it ports.

```python
import ../../bend-frp/Kit.bend as K

K.kit.elc("nav", "navbar", [
  K.kit.link([K.kit.cls("nav-link")], "/wiki", [K.kit.t("Wiki")]),
  K.kit.input.enter([K.kit.id("q")], "q", K.kit.get(fields, "q"), "search"),
  K.kit.button([K.kit.cls("btn")], "search", [K.kit.t("Search")])])
```

- Views: `kit.t`, `kit.el`, `kit.elc` (a class), `kit.ela` (attributes),
  `kit.keyed`, `kit.void`, `kit.raw`; attributes `kit.at`, `kit.cls`,
  `kit.id`, `kit.style`, `kit.at.if`; `kit.when`, `kit.pick`, `kit.cats`.
- Tags the widgets fire: a link within the page `go:URL` (an `<a href>`
  whose click is stopped; `kit.go(url)` answers its effects: `Navigate`,
  and `ScrollTo` the top unless the URL has a `#fragment`, as a Reflex
  router's pushState and scroll do), `in:NAME` for an input's, a
  textarea's or a select's new value, `do:NAME` for a button, a check box
  or Enter (`kit.input.enter`). `kit.tag.is` and `kit.tag.arg` read them.
- Texts kept by name (`kit.Kv`: a form's fields, a page's flags):
  `kit.get`, `kit.set`, `kit.del`, `kit.has`, `kit.on`, `kit.flip`.
- `kit.cookie(document.cookie, name)`: a cookie's value, as servant's
  clients read an XSRF token (the first of that name, pieces trimmed).
- A responsive image: `kit.img(base, ext, w, h, widths, sizes, alt,
  eager, attrs)`, an `<img>` of `base-W.ext` at each width (`kit.srcset`),
  its own width and height given (no layout shift), lazy unless eager (an
  image of the first view: `fetchpriority=high`), `src` last.

Every walk is a tail call, a loop in JavaScript: `checks.kit` runs
`probe/Kit.bend`'s worked cases natively and on node with a 256 KB stack
(an iPhone's is small), over a 50000-piece cookie text and list.

## Records

A page's state is one record of many fields, and Bend has no record
update: a step that changes one field would spell out all of them.
`Record.bend` (prefix `rec.`) writes a record's Bend source from a list of
its fields (a name, a type, a first value): the type, the def that makes
its first value, and a getter `f(s)` and a setter `f.to(s, v)` for each
field, a record's prefix before each name. An app runs it from a small
program of its own (`bend StateGen.bend > State.bend`), so a field added
to the list changes no other line. `probe/Record.bend` (`checks.record`)
is its worked case. (mugen-app's chat wrote its State.bend so, from a
StateGen of its own; Spectra2's web client is the first to use this one.)

## Desks

`Desk.bend` (prefix `desk.`) is a desk of free windows that overlap, as a
desktop's: moved by the title bar, stretched by the bottom right corner,
brought to the front by a click, opened and closed, pulled by a magnet
(8 px) to the desk's edges and the other open windows' (Alt turns it off),
always reachable (80 px of the title bar stay on the desk). It is pure: the
page measures the desk and the pointer and hands them in as `desk.Hand`s
(`desk.step`, `desk.steps`); `desk.place` says where to draw each window and
`desk.style` writes it as CSS. `desk.save` writes the desk as aeson writes
it (`{"stack":[…],"v":1,"wins":{…}}`, keys in order), the text a page keeps
under `desk.key()`; `desk.restore` fits a saved desk, read by the page, to
the browser's size. `desk.step.chosen` keeps each window where its user put
it across a smaller browser and back.

It is a port of AASpectra's `AAnalyzer.Desk` (aanalyzer-frontend-reflex,
698c6df1). `probe/Desk.bend` (`checks.desk`) is that module's hspec suite:
its worked cases one by one and its 16 properties, each over 256 generated
desks (a fixed seed), all 4096 cases split in halves so they run on every
core (about 0.7 s, near 300 % CPU on 8 cores: the 33 worked cases run one
after another first).

## Phones

`bend page.html -o dist` writes a plain web directory: the page and one
JavaScript file (1.7 KB for `probe/page.html`), no server needed. Capacitor
takes that directory as its `webDir` and wraps it as an app: iOS from a Mac
with Xcode, Android with Gradle (Linux works).

## From the Bend hub

Published as `hhefesto-frp@1.6.0.0` (`0x4fe62fe5f303701e054d22654c4b3949`, public and permanent, MIT), the package
`nix build .#hub` makes (`checks.hub` checks it alone, under --verdict):

```python
import hhefesto-frp@1.6.0.0/Web.bend as M
```

Every module is in it at the path it has here (Desk.bend, Web.bend's QClock and Visit and Kit.bend's kit.img came after 1.6.0.0: not on the hub yet; `hub/Package.bend`, its
entry, imports them all). runtime.js is JavaScript and so not on the hub: take it from here. Fetched from the hub into an empty
`BEND_LIB`, it checks and runs under Bend 2.0.39 (2026-12-15; 1.5.0.0,
`0xaab089cb894f0df0cd11abe2ec7c35b2`, without Web.bend's Parts, QSvgAt,
SvgPng and SvgFile and Record.bend's rec.source.by, the same day; 1.4.0.0,
`0x66d117a0032b7bc1194ecea118535cf5`, without Web.bend's Clip, the same
day; 1.3.0.0,
`0x29b203b7fdc10a469a3d2136315e5ec3`, without Web.bend's Resync, the same
day; 1.2.0.0,
`0xdfc27afe1442cf88328a89c8d16c305f`, without Record.bend and Web.bend's
Forms, Download, SetAttr and QSvgPt, on 2026-12-11; 1.1.0.0,
`0xc5cffdc3610e006cecbf120df37f1132`, without Web.bend's Form and Insert, on
2026-12-11; 1.0.0.0, without Kit.bend, ReadUrl and FromCookie, under 2.0.39
and 2.0.40 on 2026-12-09).
To publish a new version, in a writable copy of `nix build .#hub`:
`bend Package.bend --publish hhefesto-frp@VERSION` (after `bend login`).
