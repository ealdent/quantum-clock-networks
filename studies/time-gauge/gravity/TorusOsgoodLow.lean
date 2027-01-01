import TorusOsgoodCommutator

/-! # A low-only observable costs O(ℏ) uniformly in the outer dimension -/
noncomputable section
namespace ADM.Quantum.Osgood
open Filter Set MeasureTheory
open scoped Topology
open Real (log exp)
variable {D C T A x y : ℝ}

open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 480000
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {h t δ ε : ℝ}

variable {ι : Type} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

variable {p : Bands ι} {u w : ι → E → H} {high : Bool} {b d : ℝ}
  {F G W B R P : E →L[ℂ] E}

/-- Signs at a single canonical pair for Z=(Q−iP)/√2. -/
theorem orientation (fq fp gq gp : ℝ) :
    (((fq:ℂ) + Complex.I*fp) * ((gq:ℂ) - Complex.I*gp) -
      ((gq:ℂ) + Complex.I*gp) * ((fq:ℂ) - Complex.I*fp)) / 2 =
      Complex.I * (↑(gq*fp - gp*fq) : ℂ) := by
  push_cast
  ring

def HessianBound (p : Bands ι) (h b : ℝ) (u : ι → E → H) : Prop :=
  ∀ (x : E) (S : Finset ι), ∑ i ∈ S, p.pairs i * ‖u i x‖^2 ≤ h^2*b^2*‖x‖^2

omit [InnerProductSpace ℂ E] [InnerProductSpace ℂ H] in
theorem HessianBound.low (hu : HessianBound p h b u) (hh : 0 ≤ h) :
    Budget p false h (Real.sqrt (h/2)*b) u := by
  refine budget_of_frames (g:=0) (l:=b^2) hh (by intro h; contradiction) hu ?_
  rw [mul_pow,Real.sq_sqrt (by positivity)]
  simp

/-- The first symbol can use arbitrarily many high variables. No high
first-derivative bounds are required on either symbol. -/
theorem low_commutator (hh : 0 < h) (hb : 0 ≤ b) (hd : 0 ≤ d)
    (hu : HessianBound p h b u) (hw : HessianBound p h d w)
    (hlo : ∀ i, p.high i ≠ 0 → ∀ y, w i y = 0)
    (h1 : Levels p u w F G W B) (h2 : Levels p w u G F W R)
    (ha : B-R = (Complex.I*(h:ℂ)) • P) :
    ‖bracket h F G - P‖ ≤ b*d*h := by
  refine (commutator_bound hh (by positivity) (by positivity)
    (hu.low hh.le) (hw.low hh.le) (cancel_low p u hlo) h1 h2 ha).trans (le_of_eq ?_)
  have e := Real.sq_sqrt (show 0 ≤ h/2 by positivity)
  calc
    _ = 2 * (Real.sqrt (h/2))^2 * b * d := by ring
    _ = _ := by rw [e]; ring

/-- At fixed ℏ and inner cutoff, a uniform outer estimate passes even
under strong operator convergence of the generator and the bracket symbol. -/
theorem outer_limit {ν : Type*} {L : Filter ν} [NeBot L] {F₀ P₀ : ν → E →L[ℂ] E}
    (hf : ∀ x, Tendsto (fun i => F₀ i x) L (𝓝 (F x)))
    (hp : ∀ x, Tendsto (fun i => P₀ i x) L (𝓝 (P x)))
    (hb : 0 ≤ b) (hb' : ∀ᶠ i in L, ‖bracket h (F₀ i) G - P₀ i‖ ≤ b) :
    ‖bracket h F G - P‖ ≤ b := by
  apply ContinuousLinearMap.opNorm_le_bound _ hb
  intro x
  have hl := (((hf (G x)).sub (G.continuous.continuousAt.tendsto.comp (hf x))).const_smul
    (Complex.I/(h:ℂ))).sub (hp x)
  change Tendsto (fun i => (bracket h (F₀ i) G - P₀ i) x) L (𝓝 ((bracket h F G - P) x)) at hl
  apply le_of_tendsto hl.norm
  filter_upwards [hb'] with i hi
  exact (bracket h (F₀ i) G - P₀ i).le_of_opNorm_le hi x

#print axioms orientation
#print axioms low_commutator
#print axioms outer_limit
end ADM.Quantum.Osgood
