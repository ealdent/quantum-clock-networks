import SlicePairMetric

/-! # A single conormal test at each point instead of all component pairs -/
noncomputable section
namespace ADM.Slice.Pair
open Filter Set
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 3300
set_option maxHeartbeats 1200000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {F : X → ℝ} {x y p q : X} {h t s : ℝ}
variable {G : Field E} {f : Frame}

/-- The conormal is frozen at the central graph when constructing a scalar
coordinate multiplier on the whole section chart. -/
def covector (p : X) : V →L[ℝ] ℝ :=
  ContinuousLinearMap.fst ℝ ℝ X - (slopeCov p).comp (ContinuousLinearMap.snd ℝ ℝ X)

theorem covector_apply (p : X) (w : V) : covector p w = w.1 - dotProduct p w.2 := by
  change w.1 - slopeCov p w.2 = _
  rw [slopeCov_apply]

theorem covector_graph (hd : DifferentiableAt ℝ F x) (v : X) :
    covector (slope F x) (fderiv ℝ (slopeGraph F) x v) = 0 := by
  have hs : ∀ w, fderiv ℝ F x w = dotProduct (slope F x) w := by
    intro w
    have h : w = ∑ i, w i • TorusSpace.axis i := by
      ext j
      simp [Finset.sum_apply, TorusSpace.axis]
    conv => lhs; rw [h]
    rw [map_sum]
    simp only [map_smul, smul_eq_mul, dotProduct, slope, mul_comm]
  change covector (slope F x) (fderiv ℝ (fun z => (F z, id z)) x v) = 0
  rw [(hd.hasFDerivAt.prodMk (hasFDerivAt_id x)).fderiv, covector_apply]
  exact sub_eq_zero.mpr (hs v)

theorem covector_component (p : X) (i : TiltIndex) :
    covector p (tiltAxis i) = component i (tiltCovector p) := by
  cases i <;> simp [covector_apply, tiltAxis, component_time, component_space, tiltCovector]

theorem covector_normal (p : X) (n : TiltIndex → Op E) :
    ∑ i, covector p (tiltAxis i) • n i = tiltBeta p n := by
  simp only [covector_component, conormal]

/-- Here the operator rules are required only for one mixed product per
graph and lapse pair. The vector of normal components is used only at the
center, through its contraction with that graph's conormal. -/
structure ConormalTests (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    (h : ℝ) (F : X → ℝ) (x y : X) where
  Ω : Type
  χ : Ω → Surface
  o : Ω
  base : χ o = slopeGraph F
  D : Submodule ℂ (Ω → E)
  const : ∀ v : E, (fun _ : Ω => v) ∈ D
  left : Symbol.Stable D (Symbol.coord χ o x (covector (slope F x)))
  right : Symbol.Stable D (Symbol.coord χ o y (covector (slope F y)))
  H : Module.End ℂ D
  K : Symbol.Channel → Module.End ℂ D
  R : Symbol.Channel → Module.End ℂ D
  n : X → TiltIndex → Op E
  a : Ω → Module.End ℂ E
  b : Ω → Module.End ℂ E
  atX : a o = (∑ i, covector (slope F x) (tiltAxis i) • n x i).toLinearMap
  atY : b o = (∑ i, covector (slope F y) (tiltAxis i) • n y i).toLinearMap
  one : Symbol.Rule H left right h 1 x y a b
  pulse : ∀ k, Symbol.Rule (K k) left right h (Symbol.pulse k) x y a b
  first : ∀ k, Symbol.FirstOrder (R k) (Symbol.mult left) (Symbol.mult right)
  close : ∀ k v, (Symbol.br H (K k) (Symbol.testSection left right v (const v))).val o =
    (R k (Symbol.testSection left right v (const v))).val o

theorem ConormalTests.commute (r : ConormalTests E h F x y) (hh : h ≠ 0)
    (hxy : SlopeSeparated x y) :
    Commute (tiltBeta (slope F x) (r.n x)) (tiltBeta (slope F y) (r.n y)) := by
  have he := Symbol.section_seven hh (separated hxy) r.one r.pulse r.const r.first r.close
  rw [r.atX, r.atY, covector_normal, covector_normal] at he
  show _ * _ = _ * _
  ext v
  exact DFunLike.congr_fun he v

#print axioms covector_graph
#print axioms covector_normal
#print axioms ConormalTests.commute
end ADM.Slice.Pair
