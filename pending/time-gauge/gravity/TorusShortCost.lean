import TorusShortReserve
import TorusShortUniform

/-! # Any fixed contrast requires critical occupation on a finite list of modes -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Clip.Short
open Filter Set
open LatticeCharge (Site idx)
open TorusUnitary (Path)
open AntiWick.Infinite (AllMode AllOcc neutral physical component vacuum vacuum_unit)
open AntiWick (Invariant)
open AntiWick.Infinite.Packet (Localized scaled observable)
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

variable {s c a : ℝ} {u : Atlas s c}

open AntiWick.Infinite.Occupation
variable {A : Family} {L κ D ε : ℝ}

def gap (A : Family) (κ s h v : ℝ) (x : ↥neutral) (B : ↥neutral →L[ℂ] ↥neutral) :=
  let y := propagator A κ s h v x
  ‖⟪y,B y⟫_ℂ - ⟪x,B x⟫_ℂ‖

theorem cost (ha : Stable A s) (hc : Center A s 0 L) (κ : ℝ) (hD : 0 ≤ D) (he : 0 < ε) :
    ∃ (R : Finset AllMode) (b : ℝ), 0 < b ∧ ∀ᶠ h : ℝ in 𝓝[>] 0,
      ∀ x : ↥neutral, ‖x‖ = 1 → ∀ v ∈ Icc 0 D, ∀ B : ↥neutral →L[ℂ] ↥neutral,
        ‖B‖ ≤ 1 → ε ≤ gap A κ s h v x B → ∃ i ∈ R, ¬ ModeBound x.val i (b/h) := by
  let μ := (ε/4)/(|κ| * D + 1)
  have hm : 0 < μ := by unfold μ; positivity
  obtain ⟨R,b,hb,hx⟩ := required hc (half_pos hm)
  obtain ⟨δ,hd,hg⟩ := ha _ (half_pos hm)
  refine ⟨R,b,hb,?_⟩
  filter_upwards [self_mem_nhdsWithin,hx,small_step hd s D]
    with h hh h0 ht x hu v hv B hB hc'
  change 0 < h at hh
  by_contra! hM
  have hs := h0 x hu hM
  have hl (r : ℝ) (hr : r ∈ Icc s (s+h*v)) :
      ‖(A h).H r x - (L:ℂ) • x‖ ≤ μ := by
    have hr' : |r-s| < δ := by
      rw [abs_of_nonneg (sub_nonneg.mpr hr.1)]
      exact ((sub_le_sub_right hr.2 s).trans (le_abs_self _)).trans_lt (ht v hv)
    have hq := ContinuousLinearMap.le_of_opNorm_le _ (hg _ hh _ hr') x
    rw [ContinuousLinearMap.sub_apply,hu,mul_one] at hq
    exact (norm_sub_le_norm_sub_add_norm_sub _ ((A h).H s x) _).trans
      ((add_le_add hq hs.le).trans_eq (add_halves μ))
  have hp : ‖propagator A κ s h v x - phasor κ L v • x‖ ≤ ε/4 := by
    refine (phase_error hh hv.1 κ x hl).trans ?_
    exact (mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_left hv.2 (abs_nonneg _)).trans
        (le_add_of_nonneg_right zero_le_one)) hm.le).trans_eq
          (div_mul_cancel₀ _ (by positivity))
  have h1 : ‖propagator A κ s h v x‖ = 1 := by rw [propagator,Path.U_norm,hu]
  have h2 : ‖phasor κ L v • x‖ = 1 := by rw [norm_smul,phasor_norm,hu,mul_one]
  have h3 := expectation_bound hB h1 h2
  have h4 : conj (phasor κ L v) * phasor κ L v = 1 := by
    rw [mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq,phasor_norm]; norm_num
  rw [map_smul,inner_smul_left,inner_smul_right,← mul_assoc,h4,one_mul] at h3
  have ht' := hc'.trans (h3.trans (mul_le_mul_of_nonneg_left hp zero_le_two))
  linarith

theorem hard_cost (ha : Stable A s) (hc : Center A s 0 L) (κ : ℝ) (hD : 0 ≤ D) (he : 0 < ε) :
    ∃ b > 0, ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ x : ↥neutral, ‖x‖ = 1 →
      ∀ v ∈ Icc 0 D, ∀ B : ↥neutral →L[ℂ] ↥neutral, ‖B‖ ≤ 1 →
        ε ≤ gap A κ s h v x B → ∀ n : ℕ, ParticleCap x.val n → b < h * n := by
  obtain ⟨R,b,hb,hg⟩ := cost ha hc κ hD he
  refine ⟨b,hb,?_⟩
  filter_upwards [self_mem_nhdsWithin,hg] with h hh ht x hx v hv B hB hgap n hn
  have hm := hn.total (by rw [Submodule.norm_coe,hx])
  obtain ⟨i,_,hi⟩ := ht x hx v hv B hB hgap
  by_contra! hle
  have hd : (n:ℝ) ≤ b/h := (le_div_iff₀ (show 0 < h from hh)).mpr (by rwa [mul_comm])
  exact hi fun T => (hm.mode i T).trans hd

#print axioms cost
#print axioms hard_cost

end ADM.Quantum.TorusAtlas.Clip.Short
