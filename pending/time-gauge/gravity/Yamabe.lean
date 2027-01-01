import YamabeProfiles

/-! External analytic inputs, as propositions only. The bridge requires
neither normalization nor uniqueness nor the sign of the Yamabe solution
in its existence premise. -/
noncomputable section
namespace ADM.Quantum.Yamabe
open TorusSpace Wheeler HJ
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
open Half (Positive)
open Filter
open scoped Topology

local notation "κ" => algebraMap ℝ R

/-- Existence of a smooth positive periodic solution to the scalar
curvature equation with some (unrestricted) real constant. -/
def Solvable : Prop := ∀ z : Q, ∃ u : R, Positive u ∧ ∃ k : ℝ,
  u * (g z).ric - 8 * (g z).w * lap z u = u^5 * κ k

/-- The topological input. -/
def NoPositive : Prop := ∀ z : Q, ¬ Positive (g z).ric

private theorem lap_constant (z : Q) (r : ℝ) : lap z (κ r) = 0 := by
  simp [lap,flux,applyVec,grad,Derivation.map_algebraMap,Electric.Chart.div]

private theorem scalar_multiple {u : R} {y z : Q} (hu : Positive u)
    (hq : (g y).q = (u^4) • (g z).q) {k : ℝ}
    (he : u * (g z).ric - 8 * (g z).w * lap z u = u^5 * κ k) :
    (g y).ric = κ k := by
  apply eval_ext
  intro x
  apply mul_left_cancel₀ (pos_pow hu 5 x).ne'
  rw [← map_mul,← map_mul,ric_conformal hu hq,he]

theorem constant_admits {z : Q} {k : ℝ} (he : (g z).ric = κ k) (hk : k ≤ 0) : Admits z := by
  let a := Real.exp (-Real.log (volume z) / 6)
  have ha : 0 < a := Real.exp_pos _
  have ha6 : a^6 = (volume z)⁻¹ := by
    unfold a
    rw [← Real.exp_nat_mul]
    push_cast
    rw [show 6 * (-Real.log (volume z) / 6) = -Real.log (volume z) by ring,
      Real.exp_neg,Real.exp_log (volume_pos _)]
  have hp : Positive (κ a) := fun _ => ha
  let y := ShapeTime.conformal z (pos_pow hp 4)
  have hq : (g y).q = (κ a ^ 4) • (g z).q := rfl
  refine ⟨y,⟨_,hp,hq⟩,k * (a^4)⁻¹,?_,?_,mul_nonpos_of_nonpos_of_nonneg hk (by positivity)⟩
  · rw [scale_volume hp hq,← map_pow,ha6,← Algebra.smul_def,map_smul,smul_eq_mul]
    exact inv_mul_cancel₀ (volume_pos z).ne'
  · apply scalar_multiple hp hq
    rw [lap_constant,mul_zero,sub_zero,he,← map_pow,← map_mul,← map_mul]
    congr 1
    field_simp

theorem global_of_analytic (hs : Solvable) (hn : NoPositive) : GlobalExistence := by
  intro z
  obtain ⟨u,hu,k,hk⟩ := hs z
  let y := ShapeTime.conformal z (pos_pow hu 4)
  have hq : (g y).q = (u^4) • (g z).q := rfl
  have he := scalar_multiple hu hq hk
  have hsign : k ≤ 0 := by
    by_contra! hp
    apply hn y
    rw [he]
    exact fun _ => hp
  exact (Related.symm (y:=y) (z:=z) ⟨u,hu,hq⟩).admits (constant_admits he hsign)

theorem no_positive_in_chart {z : Q} (hz : Admits z) : ¬ Positive (g z).ric := by
  intro hp
  obtain ⟨y,⟨u,hu,hq⟩,k,hk⟩ := hz
  have h := K_conformal hu hq
  rw [show (8:R)*u*lap z u = (8:ℝ) • (u*lap z u) by
    rw [Algebra.smul_def,map_ofNat,mul_assoc]] at h
  have ha := congrArg avg h
  rw [hk.total,map_sub,map_smul,smul_eq_mul,green] at ha
  have hv : 0 < avg (u^2 * K z) := avg_pos _
    (pos_mul (pos_pow hu 2) (pos_mul (g_positive z) hp))
  linarith [hk.sign,energy_nonneg z u]

theorem global_iff_analytic : GlobalExistence ↔ Solvable ∧ NoPositive := by
  refine ⟨?_,fun h => global_of_analytic h.1 h.2⟩
  intro h
  refine ⟨fun z => ?_,fun z => no_positive_in_chart (h z)⟩
  obtain ⟨y,⟨u,hu,hq⟩,k,hk⟩ := h z
  exact ⟨u,hu,k,by rw [← ric_conformal hu hq,hk.constant]⟩

#print axioms no_positive_in_chart
#print axioms global_iff_analytic
#print axioms constant_admits
#print axioms global_of_analytic
end ADM.Quantum.Yamabe
