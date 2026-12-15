module

public import Tools.Figures.Fmt
public import PropertyKindCalculus.FrameRotation
import all PropertyKindCalculus.Frame

/-!
An orbit read in two frames: the figure of the blueprint's worked example of frame identity
(`PropertyKindCalculus.DimensionExamples.OrbitFrames`).

Every point of the orbit plane is given by its components in the orbit plane's own frame and
placed in the reference frame by `FrameChange.thirdFirstThird` at `Float`: the matrix the
example proves equal to its fused change of frame (`toReference_eq`). Nothing is drawn from
reference-frame coordinates worked out by hand, so a wrong matrix gives a wrong picture.

The view is an orthographic projection of the reference frame; the angles are chosen for
legibility, not taken from a mission.
-/

namespace Tools.Figures.Orbit

open PropertyKindCalculus

def RED := "#E4002B"
def REDFILL := "#FDECEF"
def BLACK := "#000000"
def GRAY5 := "#767676"
def GRAY2 := "#C8C8C8"
def GRAYFILL := "#EDEDED"
def SANS := "Helvetica Neue, Helvetica, Arial, sans-serif"
def W : Float := 960.0
def H : Float := 550.0

def f0 := fmtFixed 0
def f1 := fmtFixed 1
def f2 := fmtFixed 2

def rad (deg : Float) : Float := deg * 3.141592653589793 / 180.0

/-! ## The orbit and the view -/

/-- `Ω`, the longitude of the ascending node. -/
def NODE : Float := rad 50.0
/-- `i`, the inclination. -/
def INCL : Float := rad 40.0
/-- `ω`, the argument of periapsis. -/
def PERI : Float := rad 55.0
/-- The eccentricity and the semi-latus rectum of the drawn orbit, and the body's true anomaly. -/
def ECC : Float := 0.45
def SEMILATUS : Float := 0.62
def ANOMALY : Float := rad 75.0

/-- The viewer's azimuth and elevation in the reference frame, and the scale and center. -/
def AZ : Float := rad 40.0
def EL : Float := rad 24.0
def SCALE : Float := 215.0
def CX : Float := 470.0
def CY : Float := 300.0

abbrev V3 := Fin 3 → Float

def v3 (x y z : Float) : V3 := fun i => match i.val with | 0 => x | 1 => y | _ => z

def lab : Frame := { id := "reference" }
def orb : Frame := { id := "perifocal" }
def nodeOrb : Frame := { id := "ascending node, orbit plane" }
def nodeLab : Frame := { id := "ascending node, reference plane" }

/-- From the orbit plane's frame to the reference frame, the inclination and the argument of
periapsis left as arguments so the arcs of the two angles can be swept. -/
def place (incl peri : Float) (p : V3) : V3 :=
  (FrameChange.thirdFirstThird orb nodeOrb nodeLab lab NODE.cos NODE.sin incl.cos incl.sin peri.cos peri.sin).mulVec p

/-- A point given in the orbit plane's frame, in the reference frame. -/
def fromOrbit (p : V3) : V3 := place INCL PERI p

/-- The orthographic projection of a reference-frame point to the page. -/
def project (p : V3) : Float × Float :=
  let x := p 0; let y := p 1; let z := p 2
  (CX + SCALE * (-x * AZ.sin + y * AZ.cos),
   CY - SCALE * (-(x * AZ.cos + y * AZ.sin) * EL.sin + z * EL.cos))

/-- A point of the orbit plane at polar angle `t` from periapsis and distance `r` from the focus. -/
def polar (r t : Float) : V3 := v3 (r * t.cos) (r * t.sin) 0.0

/-- The radius of the orbit at true anomaly `t`. -/
def radius (t : Float) : Float := SEMILATUS / (1.0 + ECC * t.cos)

/-- `n + 1` evenly spaced values from `a` to `b`. -/
def sweep (a b : Float) (n : Nat) : List Float :=
  (List.range (n + 1)).map fun j => a + (b - a) * j.toFloat / n.toFloat

/-! ## Drawing -/

def pt (p : Float × Float) : String := s!"{f1 p.1} {f1 p.2}"

def polyline (ps : List (Float × Float)) (closed := false) : String :=
  match ps with
  | [] => ""
  | p :: rest => "M " ++ pt p ++ String.join (rest.map fun q => " L " ++ pt q) ++
      (if closed then " Z" else "")

def path (d : String) (stroke := BLACK) (w : Float := 1.6) (fill := "none")
    (opacity : Option Float := none) (dash : Option String := none) : String :=
  s!"<path d=\"{d}\" fill=\"{fill}\" stroke=\"{stroke}\" stroke-width=\"{f2 w}\"" ++
    (opacity.map (s!" fill-opacity=\"{f2 ·}\"")).getD "" ++
    (dash.map (s!" stroke-dasharray=\"{·}\"")).getD "" ++
    " stroke-linecap=\"round\" stroke-linejoin=\"round\"/>"

def txt (p : Float × Float) (s : String) (dx : Float := 0.0) (dy : Float := 0.0)
    (size : Float := 13.0) (fill := BLACK) (anchor := "start")
    (style : Option String := none) (weight : Option String := none) : String :=
  s!"<text x=\"{f1 (p.1 + dx)}\" y=\"{f1 (p.2 + dy)}\" font-size=\"{f1 size}\" fill=\"{fill}\"" ++
    (if anchor != "start" then s!" text-anchor=\"{anchor}\"" else "") ++
    (style.map (s!" font-style=\"{·}\"")).getD "" ++
    (weight.map (s!" font-weight=\"{·}\"")).getD "" ++
    ">" ++ escape s ++ "</text>"

/-- A segment from `a` to `b` on the page with an arrowhead at `b`. -/
def arrow (a b : Float × Float) (stroke := BLACK) (w : Float := 1.8) : String :=
  let dx := b.1 - a.1; let dy := b.2 - a.2
  let len := Float.sqrt (dx * dx + dy * dy)
  let ux := dx / len; let uy := dy / len
  let hl : Float := 11.0; let hw : Float := 4.2
  let base := (b.1 - ux * hl, b.2 - uy * hl)
  path (polyline [a, base]) (stroke := stroke) (w := w) ++
  path (polyline [b, (base.1 - uy * hw, base.2 + ux * hw), (base.1 + uy * hw, base.2 - ux * hw)]
    (closed := true)) (stroke := stroke) (w := 1.0) (fill := stroke)

def dot (p : Float × Float) (r : Float := 4.5) (fill := BLACK) : String :=
  s!"<circle cx=\"{f1 p.1}\" cy=\"{f1 p.2}\" r=\"{f1 r}\" fill=\"{fill}\"/>"

/-! ## The parts of the figure -/

def origin : Float × Float := project (v3 0.0 0.0 0.0)

/-- The reference plane, a disc about the primary focus. -/
def referencePlane : String :=
  path (polyline ((sweep 0.0 (rad 360.0) 120).map fun t => project (v3 (1.5 * t.cos) (1.5 * t.sin) 0.0))
    (closed := true)) (stroke := GRAY5) (w := 1.2) (fill := GRAYFILL)

/-- The orbit plane, a disc about the primary focus placed by the change of frame, and the orbit in it. -/
def orbitPlane : String :=
  path (polyline ((sweep 0.0 (rad 360.0) 120).map fun t => project (fromOrbit (polar 1.25 t)))
    (closed := true)) (stroke := RED) (w := 1.2) (fill := REDFILL) (opacity := some 0.72) ++
  path (polyline ((sweep 0.0 (rad 360.0) 180).map fun t => project (fromOrbit (polar (radius t) t)))
    (closed := true)) (stroke := RED) (w := 2.2)

/-- The reference frame's axes. -/
def referenceAxes : String :=
  let x := project (v3 1.85 0.0 0.0); let y := project (v3 0.0 1.85 0.0); let z := project (v3 0.0 0.0 1.25)
  arrow origin x ++ arrow origin y ++ arrow origin z ++
  txt x "X" (dx := -18.0) (dy := 14.0) (size := 15.0) (style := some "italic") ++
  txt y "Y" (dx := 8.0) (dy := 5.0) (size := 15.0) (style := some "italic") ++
  txt z "Z" (dx := 8.0) (dy := 4.0) (size := 15.0) (style := some "italic")

/-- The orbit plane's frame: first axis to periapsis, third along the orbit normal. -/
def orbitAxes : String :=
  let p := project (fromOrbit (v3 1.45 0.0 0.0)); let q := project (fromOrbit (v3 0.0 1.45 0.0))
  let w := project (fromOrbit (v3 0.0 0.0 0.75))
  arrow origin p (stroke := RED) ++ arrow origin q (stroke := RED) ++ arrow origin w (stroke := RED) ++
  txt p "P" (dx := 8.0) (dy := -4.0) (size := 15.0) (fill := RED) (style := some "italic") ++
  txt q "Q" (dx := -16.0) (dy := -6.0) (size := 15.0) (fill := RED) (style := some "italic") ++
  txt w "W" (dx := -20.0) (dy := 2.0) (size := 15.0) (fill := RED) (style := some "italic")

/-- The line of nodes, where the two planes meet: the orbit plane's points at `∓ω` from periapsis. -/
def lineOfNodes : String :=
  let asc := project (fromOrbit (polar 1.4 (-PERI)))
  let desc := project (fromOrbit (polar 1.4 (rad 180.0 - PERI)))
  path (polyline [desc, asc]) (stroke := BLACK) (w := 1.4) (dash := some "6 4") ++
  dot (project (fromOrbit (polar (radius (-PERI)) (-PERI)))) (r := 3.6) ++
  txt asc "ascending node" (dx := 8.0) (dy := 16.0) ++
  txt desc "line of nodes" (dx := -8.0) (dy := -8.0) (anchor := "end")

/-- The three angles, each an arc swept through the change of frame. -/
def angles : String :=
  let node := (sweep 0.0 NODE 24).map fun t => project (v3 (0.62 * t.cos) (0.62 * t.sin) 0.0)
  let peri := (sweep (-PERI) 0.0 24).map fun t => project (fromOrbit (polar 0.42 t))
  let incl := (sweep 0.0 INCL 16).map fun t => project (place t 0.0 (v3 1.0 0.3 0.0))
  path (polyline node) (w := 1.4) ++ path (polyline peri) (stroke := RED) (w := 1.4) ++
  path (polyline incl) (w := 1.4) ++
  txt (project (v3 (0.74 * (NODE / 2).cos) (0.74 * (NODE / 2).sin) 0.0)) "Ω" (dx := -4.0) (dy := 12.0)
    (size := 15.0) (style := some "italic") ++
  txt (project (fromOrbit (polar 0.54 (-PERI / 2)))) "ω" (dx := 2.0) (dy := 6.0) (size := 15.0) (fill := RED)
    (style := some "italic") ++
  txt (project (place (INCL / 2) 0.0 (v3 1.0 0.42 0.0))) "i" (dx := 8.0) (dy := 16.0) (size := 15.0)
    (style := some "italic")

/-- The body, its radius vector, and periapsis. -/
def body : String :=
  let b := project (fromOrbit (polar (radius ANOMALY) ANOMALY))
  let peri := project (fromOrbit (polar (radius 0.0) 0.0))
  arrow origin b (stroke := BLACK) (w := 1.6) ++ dot b ++ dot peri (r := 3.6) (fill := RED) ++ dot origin (r := 3.6) ++
  txt b "body" (dx := 8.0) (dy := -8.0) (weight := some "700") ++
  txt (((origin.1 + b.1) / 2), ((origin.2 + b.2) / 2)) "r" (dx := -14.0) (dy := -2.0) (size := 15.0)
    (style := some "italic") ++
  txt peri "periapsis" (dx := 10.0) (dy := 14.0) (fill := RED)

def labels : String :=
  txt (project (v3 0.0 (-1.25) 0.0)) "reference plane" (fill := GRAY5) (anchor := "middle") ++
  txt (project (fromOrbit (polar 1.02 (rad 45.0)))) "orbit plane" (fill := RED) (anchor := "middle")

public def build : String :=
  s!"<svg xmlns=\"http://www.w3.org/2000/svg\" viewBox=\"0 0 {f0 W} {f0 H}\" " ++
  s!"font-family=\"{SANS}\" role=\"img\" aria-label=\"An orbit read in the reference frame and in the orbit plane's frame\">" ++
  s!"<rect x=\"0\" y=\"0\" width=\"{f0 W}\" height=\"{f0 H}\" fill=\"#FFFFFF\"/>" ++
  referencePlane ++ orbitPlane ++ lineOfNodes ++ referenceAxes ++ orbitAxes ++ angles ++ body ++ labels ++
  "</svg>"

end Tools.Figures.Orbit
