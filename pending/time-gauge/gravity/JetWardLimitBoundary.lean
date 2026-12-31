import JetWardLimitMoment
import JetWardLimitExample

/-! # Separating the tree and output Ward tests on normalized states -/
noncomputable section
namespace ADM.Quantum.JetWard.Regulated.Example
open TorusSpace Filter
open scoped Topology InnerProductSpace
set_option synthInstance.maxHeartbeats 280000
set_option maxHeartbeats 1800000

theorem finite : FiniteMoments A 1 := by
  intro f g w hw
  obtain ⟨h,rfl⟩ := List.length_eq_one_iff.mp hw
  refine ⟨‖det f g • J (L h low)‖^2,?_⟩
  simp only [Stage.moment_sq]
  change Tendsto (fun n => ‖(A n).signal f g h‖^2) _ _
  simp only [signal]
  exact tendsto_const_nhds

theorem off : OffMoments A 1 := by
  intro f g h w hw
  have hb := (weak_at 3 1).off f g h w hw
  unfold Fades at hb
  simpa only [Stage.moment_sq,zero_pow (by decide : 2 ≠ (0:ℕ))] using hb.pow 2

theorem no_full : ¬ FullSpatial (Signals A) := by
  intro hf
  have hv := signal_limit (weak_at _ _) smeared (cap 3 le_rfl).signals hf 1 s 1
  unfold Fades at hv
  have hz := hv.pow 2
  simp only [signal_sq,zero_pow (by decide : 2 ≠ (0:ℕ))] at hz
  have : (4:ℝ) = 0 := tendsto_nhds_unique tendsto_const_nhds hz
  norm_num at this

theorem no_square : ¬ SquareWard (Signals A) := fun h => no_full (square_iff.mp h)

theorem no_weak : ¬ WeakHD A 3 := fun h => no_full h.excited_full

theorem no_rep : ¬ Represented A := fun h => no_weak (h.covariant.weak _)

def mix (n : ℕ) : V := (A n).seed + (A n).H 1 (A n).seed
def prepared (n : ℕ) : V := (‖mix n‖⁻¹:ℝ) • mix n

theorem mix_eq (n : ℕ) : mix n = seed n + ((N n)⁻¹)^2 • X low := by
  have he : N n * α n = ((N n)⁻¹)^2 := by
    have hn := pos n
    unfold α
    field_simp
  rw [mix,first,he,L_one]
  rfl

theorem mix_sq (n : ℕ) : ‖mix n‖^2 = 1 + ((N n)⁻¹)^4 := by
  have h : ⟪seed n,X low⟫_ℝ = 0 := by
    rw [seed,inner_add_left,real_inner_smul_left,real_inner_smul_left,
      ← symm_X vac low,vac_X,inner_zero_left,X_low_perp,mul_zero,mul_zero,zero_add]
  rw [mix_eq,norm_add_sq_real,seed_unit,real_inner_smul_right,h,norm_smul,mul_pow,
    Real.norm_eq_abs,sq_abs,← real_inner_self_eq_norm_sq,X_low_sq]
  ring

theorem mix_pos (n : ℕ) : 0 < ‖mix n‖ := by
  nlinarith [mix_sq n,norm_nonneg (mix n),show 0 ≤ ((N n)⁻¹)^4 by positivity]

theorem prepared_unit (n : ℕ) : ‖prepared n‖ = 1 := by
  rw [prepared,norm_smul,Real.norm_of_nonneg (inv_pos.mpr (mix_pos n)).le,
    inv_mul_cancel₀ (mix_pos n).ne']

theorem prepared_limit : Tendsto prepared atTop (𝓝 vac) := by
  have hc : Tendsto α atTop (𝓝 0) := by
    simpa only [α,inv_pow,zero_pow (by decide : 3 ≠ (0:ℕ))] using N_inv.pow 3
  have hs : Tendsto seed atTop (𝓝 vac) := by
    have hv := (((tendsto_const_nhds (x:=(1:ℝ))).sub (hc.pow 2)).sqrt.smul
      (tendsto_const_nhds (x:=vac))).add (hc.smul (tendsto_const_nhds (x:=low)))
    simpa [seed] using hv
  have hm : Tendsto mix atTop (𝓝 vac) := by
    rw [show mix = _ from funext mix_eq]
    simpa using hs.add ((N_inv.pow 2).smul (tendsto_const_nhds (x:=X low)))
  have hv : ‖vac‖ = 1 := by
    nlinarith [show ‖vac‖^2 = 1 by rw [← real_inner_self_eq_norm_sq,unit_vac],norm_nonneg vac]
  simpa [prepared,hv] using (hm.norm.inv₀ (by simp [hv])).smul hm

theorem mix_signal (n : ℕ) :
    (A n).bracket 1 s (mix n) = (N n)⁻¹ • J low + J (X low) := by
  rw [mix,map_add,initial]
  change _ + (A n).signal 1 s 1 = _
  rw [signal,det_one,one_smul,one_smul,L_one]

theorem mix_moment (n : ℕ) :
    (A n).moment 1 s (mix n) = ((N n)⁻¹)^2 * 4 + 4 := by
  rw [Stage.moment_sq,mix_signal,norm_add_sq_real,real_inner_smul_left,J_low_perp,
    J_X_sq,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,← real_inner_self_eq_norm_sq,J_low_sq]
  ring

theorem prepared_moment (n : ℕ) :
    (A n).moment 1 s (prepared n) = (((N n)⁻¹)^2 * 4 + 4) / (1 + ((N n)⁻¹)^4) := by
  rw [Stage.moment_sq,prepared,map_smul,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,
    inv_pow,mix_sq,← Stage.moment_sq,mix_moment,div_eq_mul_inv,mul_comm]

theorem prepared_cost : Tendsto (fun n => (A n).moment 1 s (prepared n)) atTop (𝓝 4) := by
  simp only [prepared_moment]
  have h := (((N_inv.pow 2).mul_const 4).add_const 4).div
    (tendsto_const_nhds (x:=(1:ℝ)) |>.add (N_inv.pow 4)) (by norm_num)
  simpa using h

#print axioms finite
#print axioms no_square
#print axioms no_rep
#print axioms prepared_unit
#print axioms prepared_limit
#print axioms prepared_cost
end ADM.Quantum.JetWard.Regulated.Example
