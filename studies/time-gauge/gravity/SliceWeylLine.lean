import SliceWeylLineEigen
import SliceBranchCoherentBase

/-! # Sharpness with a single neutral preparation and a fixed rank-one yes effect -/
noncomputable section
namespace ADM.Slice.Tidal.Fock.Line
open Filter MeasureTheory WaveSharp
open Quantum.AntiWick.Infinite (neutral)
open scoped Real Topology InnerProductSpace ComplexConjugate
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 3000

open Branch.Coherent (select select_apply select_projection select_fix)

/-- A common phase choice gives the two equal-amplitude arms without square roots. -/
private def halfKet (μ : Occ) (hm : ¬HasZero μ) : Space :=
  ((1 + Complex.I)/2) • atom μ hm

private theorem half_inner {μ ν : Occ} {hm : ¬HasZero μ} {hn : ¬HasZero ν} :
    ⟪halfKet μ hm,halfKet ν hn⟫_ℂ = if μ = ν then 1/2 else 0 := by
  rw [halfKet,halfKet,inner_smul_left,inner_smul_right,atom_inner]
  split
  · simp only [map_div₀,map_add,map_one,Complex.conj_I,map_ofNat]
    linear_combination (-1/4:ℂ) * Complex.I_mul_I
  · simp

private theorem half_flow {μ : Occ} (hm : ¬HasZero μ) (t : ℝ) :
    flow t (halfKet μ hm) = phase (-(total μ*t)) • halfKet μ hm := by
  rw [halfKet,map_smul,atom_flow,smul_comm]

private theorem half_neutral {μ : Occ} (hm : ¬HasZero μ) (hq : charge μ = 0) :
    toAmbient (halfKet μ hm) ∈ neutral := by
  rw [halfKet,map_smul]
  exact neutral.smul_mem _ (atom_neutral hm hq)

/-- Every nonzero neutral gap is observed with Bohr coefficient exactly one quarter
on a single unit preparation, measured by projection back to that preparation. -/
theorem realize_gap {μ ν : Occ} (hm : ¬HasZero μ) (hn : ¬HasZero ν)
    (hq : charge μ = 0) (hr : charge ν = 0) {freq : ℝ}
    (hf : freq ≠ 0) (he : total μ - total ν = freq) :
    ∃ v : Space, ‖v‖ = 1 ∧ toAmbient v ∈ neutral ∧ IsStarProjection (select v) ∧
      Tendsto (coefficient freq (select v) v v) atTop (𝓝 (1/4)) := by
  have hne : μ ≠ ν := by
    intro h
    exact hf (by rw [← he,h,sub_self])
  let v := halfKet ν hn + halfKet μ hm
  have hu : ‖v‖ = 1 := by
    have hh : ⟪v,v⟫_ℂ = 1 := by
      simp only [v,inner_add_left,inner_add_right,half_inner,if_neg hne,if_neg hne.symm]
      norm_num
    rw [norm_eq_sqrt_re_inner (𝕜:=ℂ),hh]
    simp
  refine ⟨v,hu,?_,select_projection hu,?_⟩
  · unfold v
    rw [map_add]
    exact neutral.add_mem (half_neutral hn hr) (half_neutral hm hq)
  · have hl := pair_limit (half_flow hn) (half_flow hm) hf he.symm (select v)
    have hw : ⟪halfKet ν hn,select v (halfKet μ hm)⟫_ℂ = 1/4 := by
      rw [select_apply,inner_smul_right]
      simp only [v,inner_add_left,inner_add_right,half_inner,if_neg hne.symm]
      norm_num
    rw [hw] at hl
    exact hl

/-- A rational frequency occurs in the Born probability for some fixed projection
and one neutral unit state exactly when it is an even integer. -/
theorem visible_iff (r : ℚ) :
    (∃ v : Space, ‖v‖ = 1 ∧ toAmbient v ∈ neutral ∧
      ∃ A : Pair.Op Space, IsStarProjection A ∧
      ∃ c : ℂ, c ≠ 0 ∧ Tendsto (coefficient (r:ℝ) A v v) atTop (𝓝 c)) ↔
      ∃ m : ℤ, r = 2*(m:ℚ) := by
  constructor
  · rintro ⟨v,_,hv,A,_,c,hc,hl⟩
    by_contra hn
    exact hc (tendsto_nhds_unique hl (vanish hn A hv hv))
  · intro h
    obtain ⟨μ,ν,hm,hn,hq,hr,he⟩ := (Parity.rational_gap_iff r).mpr h
    by_cases hf : (r:ℝ) = 0
    · let v := atom μ hm
      have hu : ‖v‖ = 1 := Particles.ket_unit μ
      refine ⟨v,hu,atom_neutral hm hq,select v,select_projection hu,1,one_ne_zero,?_⟩
      have hl := eigen_limit (atom_flow hm) (atom_flow hm) (r:ℝ) (select v)
      rw [if_pos (by rw [hf,zero_add,sub_self]),select_fix hu,atom_inner,if_pos rfl] at hl
      exact hl
    · obtain ⟨v,hv,hqv,hp,hl⟩ := realize_gap hm hn hq hr hf he
      exact ⟨v,hv,hqv,select v,hp,1/4,by norm_num,hl⟩

#print axioms realize_gap
#print axioms visible_iff
end ADM.Slice.Tidal.Fock.Line
