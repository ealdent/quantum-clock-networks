import SliceWaveSharpField

/-! # A local Klein–Gordon field and its exact vacuum cost -/
noncomputable section
namespace ADM.Slice.WaveSharp
open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate InnerProductSpace
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2600
set_option maxHeartbeats 1000000

open Quantum.AntiWick (Fock basis basis_left)
namespace Particles

open LocalAction.Torus (chord)
variable {δ r t : ℝ} {x y : X}

def vacuum : D := ket 0

theorem vacuum_norm : ‖j vacuum‖ = 1 := ket_unit _

theorem vacuum_zero (k : Momentum) : lower k vacuum = 0 := by
  refine val_ext fun μ => ?_
  have hn : k ::ₘ μ ≠ 0 := by simp
  rw [lower_apply,vacuum,ket_coeff,if_neg hn,mul_zero,map_zero]
  rfl

theorem vac_sq (a : Momentum → ℂ) (ha : Summable fun k => ‖a k‖^2) :
    ‖j (field a ha vacuum)‖^2 = ∑' k, ‖a k‖^2 := by
  refine tendsto_nhds_unique ((field_limit ha vacuum).norm.pow 2) ?_
  have ho (s : Finset Momentum) : death s a vacuum = 0 := by
    simp only [death,LinearMap.sum_apply,LinearMap.smul_apply,vacuum_zero,smul_zero,
      Finset.sum_const_zero]
  have h (s : Finset Momentum) :
      ‖j (trunc s a vacuum)‖^2 = ∑ k ∈ s, ‖a k‖^2 := by
    rw [trunc,LinearMap.add_apply,ho,add_zero,birth_sq,ho,map_zero,norm_zero,vacuum_norm]
    ring
  simp only [h]
  exact ha.hasSum

/-- Outside the range 0 < δ ≤ 1 take the zero operator. -/
def wave (δ t : ℝ) (x : X) : Op :=
  if h : 0 < δ ∧ δ ≤ 1 then field _ (amplitude_sum h.1 h.2 t x) else 0

theorem wave_eq (hd : 0 < δ) (hu : δ ≤ 1) (t : ℝ) (x : X) :
    wave δ t x = field _ (amplitude_sum hd hu t x) := dif_pos ⟨hd,hu⟩

theorem wave_sym (δ t : ℝ) (x : X) (u v : D) :
    ⟪j (wave δ t x u),j v⟫_ℂ = ⟪j u,j (wave δ t x v)⟫_ℂ := by
  unfold wave
  split
  · exact field_sym _ _ _
  · simp

theorem wave_local (hd : 0 < δ) (hu : δ ≤ 1)
    (h : δ + |t-r|/2 < chord x y) :
    Commute (wave δ r x) (wave δ t y) := by
  rw [wave_eq hd hu,wave_eq hd hu]
  have h' := field_comm (amplitude_sum hd hu r x) (amplitude_sum hd hu t y) (skew_local hd hu h)
  rw [zero_smul,sub_eq_zero] at h'
  exact h'

theorem wave_form (hd : 0 < δ) (hu : δ ≤ 1)
    (h : δ + |t-r|/2 < chord x y) (u v : D) :
    ⟪j (wave δ r x u),j (wave δ t y v)⟫_ℂ = ⟪j (wave δ t y u),j (wave δ r x v)⟫_ℂ := by
  rw [wave_sym,wave_sym δ t y u,← Module.End.mul_apply,
    (wave_local hd hu h).eq,Module.End.mul_apply]

theorem wave_sq (hd : 0 < δ) (hu : δ ≤ 1) (t : ℝ) (x : X) :
    ‖j (wave δ t x vacuum)‖^2 = ∑' k, mass δ k := by
  rw [wave_eq hd hu,vac_sq]
  simp only [amplitude_sq]

theorem wave_budget (hd : 0 < δ) (hu : δ ≤ 1) (t : ℝ) (x : X) :
    ‖j (wave δ t x vacuum)‖ ≤ bound / δ :=
  le_of_sq_le_sq ((wave_sq hd hu t x).le.trans (budget hd hu)) (div_nonneg bound_pos.le hd.le)

theorem wave_bound (hd : 0 < δ) (hu : δ ≤ 1) (t : ℝ) (x : X) {N : ℕ} {u : D}
    (hn : Below N (j u)) :
    ‖j (wave δ t x u)‖^2 ≤ (bound / δ)^2 * toll N u := by
  rw [wave_eq hd hu]
  have h := field_norm (amplitude_sum hd hu t x) hn
  simp only [amplitude_sq] at h
  exact h.trans (mul_le_mul_of_nonneg_right (budget hd hu) (by unfold toll; positivity))

#print axioms wave_local
#print axioms wave_form
#print axioms wave_budget
#print axioms wave_bound
end Particles
end ADM.Slice.WaveSharp
