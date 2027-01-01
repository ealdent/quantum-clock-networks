import SplitTree

/-! # Arbitrary further linear commutators remain exact -/
noncomputable section
namespace ADM.Split
open SplitLimit SplitWick Finset
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open Filter TorusSpace
namespace W
open SplitWick.Wave.Cube (Frequency side scale frame)
variable {κ : Type} [DecidableEq κ] [Fintype κ]

variable {x y : SplitLimit.Tree κ} {e : Form κ}
omit [Fintype κ] in
theorem Safe.linear (h : Safe y) (he : bound x ≤ 1) (hx : Safe x) :
    Safe (.fork x y) := by
  refine ⟨hx,h,fun j => ?_⟩
  apply exact_words (p:=fun l => l.length ≤ 1) (q:=fun _ => True)
    (fun i hi _ => le_trans (degrees _ x i hi) he) (fun _ _ _ => trivial)
  intro l m hl _
  cases l with
  | nil => exact Family.exact_symmetric _ _ _ (by simp)
  | cons a l =>
    have hz : l = [] := List.length_eq_zero_iff.mp (by simp only [List.length_cons] at hl; omega)
    subst l
    exact Family.exact_linear _ _ _

omit [Fintype κ] in
theorem Safe.insertLinear (h : Safe y) (he : degree e ≤ 1) :
    Safe (.fork y (.leaf e)) := (h.linear (x:=.leaf e) he trivial).flip

def probe (x : SplitLimit.Tree κ) : List (Form κ) → SplitLimit.Tree κ
  | [] => x
  | e::es => probe (.fork x (.leaf e)) es

omit [Fintype κ] in
theorem Safe.probes (h : Safe x) (es : List (Form κ)) (he : ∀ e ∈ es, degree e ≤ 1) :
    Safe (probe x es) := by
  induction es generalizing x with
  | nil => exact h
  | cons e es ih => exact ih (h.insertLinear (he e (by simp))) (fun a ha => he a (by simp [ha]))

theorem probe_continuum (h : x.continuum = y.continuum) (es : List (Form κ)) :
    (probe x es).continuum = (probe y es).continuum := by
  induction es generalizing x y with
  | nil => exact h
  | cons e es ih =>
    apply ih (x:=.fork x (.leaf e)) (y:=.fork y (.leaf e))
    simp only [Tree.continuum, h]

/-- A matched continuum bracket can be tested by any fixed number of
linear insertions on either side. These are ordinary operator commutators. -/
theorem response (hx : Safe x) (hy : Safe y) (h : x.continuum = y.continuum)
    (es : List (Form κ)) (he : ∀ e ∈ es, degree e ≤ 1) (u v : Grid.Poly Frequency κ) :
    Tendsto (fun j => Grid.gram u (quantum j (probe x es) v) -
      Grid.gram u (quantum j (probe y es) v)) atTop (𝓝 0) :=
  (hx.probes es he).compare (hy.probes es he) (probe_continuum h es) u v

end W

#print axioms W.Safe.linear
#print axioms W.Safe.insertLinear
#print axioms W.Safe.probes
#print axioms W.probe_continuum
#print axioms W.response

end ADM.Split
