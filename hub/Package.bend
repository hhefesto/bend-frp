# bend-frp on the Bend hub: every module of it, so that an import of any
# one (hhefesto-frp@VERSION/FILE.bend) finds it: Frp.bend (events and
# behaviors, as reflex's), Dyn.bend (dynamics), Ops.bend (their operators),
# Web.bend (the browser layer: a page's view, inputs and effects, as
# reflex-dom's), Kit.bend (a widget kit on it, as reflex-dom's el and
# elClass), Record.bend (a record's getters and setters, written as Bend
# source), Desk.bend (a desk of windows: drag, snap, stack, save, as
# AAnalyzer.Desk); the laws in LAWS.bend and PROPOSED.bend, proved in
# PROOF.bend and proof/.
#
# A page mounts its app with runtime.js, which is JavaScript and so not on
# the hub: take it, with the README and the examples, from
# https://github.com/hhefesto/bend-frp. Checked with Bend 2.0.39 and 2.0.40.
import Base
import ./Frp.bend as Frp
import ./Dyn.bend as Dyn
import ./Ops.bend as Ops
import ./Web.bend as Web
import ./Kit.bend as Kit
import ./Record.bend as Record
import ./Desk.bend as Desk
import ./LAWS.bend as LAWS
import ./PROPOSED.bend as PROPOSED
import ./PROOF.bend as PROOF
