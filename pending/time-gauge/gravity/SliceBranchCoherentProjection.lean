import SliceBranchCoherentCost

/-! # Rank-one interference versus observables preserving the branch split -/
noncomputable section
namespace ADM.Slice.Branch.Coherent
open Pair
open scoped Topology InnerProductSpace InnerProduct ComplexConjugate
set_option synthInstance.maxHeartbeats 330000
set_option synthInstance.maxSize 3800
set_option maxHeartbeats 1400000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {P A L : Op E} {x y u v : E} {ε : ℝ}

/-- At accuracy ε the selected projection has false-positive probability
at most 16 ε². Its commutator approaches the universal upper bound 1/2. -/
structure Contrast (P : Op E) (u v : E) (ε : ℝ) : Prop where
  unit : ‖u‖ = 1
  other : ‖v‖ = 1
  overlap : ‖⟪u,v⟫_ℂ‖ ≤ 4*ε
  gap : ∀ L : Op E, Commute L P → ‖L‖ ≤ 1 →
    ‖⟪u,L u⟫_ℂ - ⟪v,L v⟫_ℂ‖ ≤ 8*ε
  projector : IsStarProjection (select u)
  accept : born (select u) u = 1
  reject : born (select u) v ≤ (4*ε)^2
  obstruction : ¬ Commute (select u) P
  lower : 1/2 - 6*ε ≤ ‖select u * P - P * select u‖
  upper : ‖select u * P - P * select u‖ ≤ 1/2

theorem contrast (hP : IsStarProjection P) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (hp : ‖P x-x‖ ≤ ε) (hn : ‖P y‖ ≤ ε) (he : ε ≤ 1/16) :
    Contrast P (plus x y) (minus x y) ε := by
  have hε := (norm_nonneg _).trans hp
  have hs : ε ≤ 1/4 := he.trans (by norm_num)
  obtain ⟨hu,hv,ho⟩ := unit_phases hx hy (arm_overlap hP hx hy hp hn) hs
  let u := plus x y
  let v := minus x y
  let A := select u
  have hA : IsStarProjection A := select_projection hu
  have hy₁ : born A u = 1 := by
    change (⟪u,select u u⟫_ℂ).re = 1
    rw [select_fix hu]
    exact (inner_self_eq_norm_sq (𝕜:=ℂ) u).trans (by rw [hu,one_pow])
  have hy₂ : born A v ≤ (4*ε)^2 := by
    unfold A
    rw [select_born hu]
    exact pow_le_pow_left₀ (norm_nonneg _) ho 2
  have hl : 1/2-6*ε ≤ ‖A*P-P*A‖ := by
    have hh : born A u - born A v ≤ 2*‖A*P-P*A‖ + 8*‖A‖*ε := by
      rw [born,born,← Complex.sub_re]
      exact (Complex.re_le_norm _).trans (cost hP hx hy hp hn A)
    have hb := mul_le_mul_of_nonneg_right (projection_norm hA) hε
    have hf := mul_le_mul_of_nonneg_right hs hε
    linarith only [hh,hy₁,hy₂,hb,hf]
  refine ⟨hu,hv,ho,?_,hA,hy₁,hy₂,?_,hl,half_upper hA hP⟩
  · intro L hc hn'
    exact (commutant_gap hP hx hy hp hn hc).trans
      (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by norm_num) hn') hε)
  · intro hc
    change Commute A P at hc
    rw [hc.eq,sub_self,norm_zero] at hl
    linarith only [he,hl]

/-- For exact arms all complex expectations agree on the full commutant.
One orthogonal yes/no projection outside it has perfect contrast. -/
theorem exact_pair (hP : IsStarProjection P) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (hp : P x = x) (hn : P y = 0) :
    let u := plus x y
    let v := minus x y
    let A := select u
    ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ ⟪u,v⟫_ℂ = 0 ∧
    (∀ L : Op E, Commute L P → ⟪u,L u⟫_ℂ = ⟪v,L v⟫_ℂ) ∧
    IsStarProjection A ∧ A u = u ∧ A v = 0 ∧ born A u = 1 ∧ born A v = 0 ∧
    ¬ Commute A P ∧ ‖A*P-P*A‖ = 1/2 := by
  have h := contrast (ε:=0) hP hx hy (by rw [hp,sub_self,norm_zero])
    (by rw [hn,norm_zero]) (by norm_num)
  have ho : ⟪plus x y,minus x y⟫_ℂ = 0 := norm_le_zero_iff.mp (by
    simpa only [mul_zero] using h.overlap)
  refine ⟨h.unit,h.other,ho,fun _ hc => indistinguishable hP hx hy hp hn hc,
    h.projector,select_fix h.unit,?_,h.accept,?_,h.obstruction,h.upper.antisymm ?_⟩
  · rw [select_apply,ho,zero_smul]
  · rw [select_born h.unit,ho,norm_zero]
    norm_num
  · simpa only [mul_zero,sub_zero] using h.lower

#print axioms contrast
#print axioms exact_pair
end ADM.Slice.Branch.Coherent
