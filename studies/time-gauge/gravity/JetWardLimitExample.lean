import JetWardLimitExampleScheme

/-! # Scalar Ward limits need not kill the second commutator moment -/
noncomputable section
namespace ADM.Quantum.JetWard.Regulated.Example
open TorusSpace Filter
open scoped Topology InnerProductSpace
set_option synthInstance.maxHeartbeats 280000
set_option maxHeartbeats 1800000

theorem bracket (n : ℕ) (f g : R) (v : V) :
    (A n).bracket f g v = (N n)^2 • (det f g • J v) := by
  have he : L f (L g v) - L g (L f v) = det f g • J v :=
    DFunLike.congr_fun (comm f g) v
  rw [Stage.bracket_apply,H,H,H,H,map_smul,map_smul,← smul_sub,← smul_sub,he,
    smul_smul,pow_two]

theorem vac_J : J vac = 0 := by
  simp only [J,LinearMap.sub_apply,Module.End.mul_apply,vac_X,vac_Y,map_zero,sub_zero]

theorem initial (n : ℕ) (f g : R) :
    (A n).bracket f g (A n).seed = (N n)⁻¹ • (det f g • J low) := by
  rw [bracket]
  change (N n)^2 • (det f g • J (seed n)) = _
  rw [seed,map_add,map_smul,map_smul,vac_J,smul_zero,zero_add,
    smul_comm (det f g),smul_smul]
  have he : (N n)^2 * α n = (N n)⁻¹ := by
    have hn := pos n
    unfold α
    field_simp
  rw [he]

theorem signal (n : ℕ) (f g h : R) :
    (A n).signal f g h = det f g • J (L h low) := by
  rw [Stage.signal,first,bracket,map_smul,smul_comm (det f g),smul_smul]
  have he : (N n)^2 * (N n * α n) = 1 := by
    have hn := pos n
    unfold α
    field_simp
  rw [he,one_smul]

theorem nested (n : ℕ) (f g h : R) : (A n).nest f g h = 0 := by
  change (A n).signal f g h - (A n).H h ((A n).bracket f g (A n).seed) = 0
  rw [signal,initial,H,map_smul,smul_smul,mul_inv_cancel₀ (pos _).ne',one_smul,
    map_smul,J_L,sub_self]

theorem det_one : det 1 s = 1 := by simp only [det,d_one,ds,c,cs_eval,Pi.zero_apply,
  Real.cos_zero,map_one,map_zero,mul_one,zero_mul,sub_zero]

theorem signal_sq (n : ℕ) : ‖(A n).signal 1 s 1‖^2 = 4 := by
  rw [signal,det_one,one_smul,L_one,J_X_sq]

theorem initial_sq (n : ℕ) : ‖(A n).bracket 1 s (A n).seed‖^2 = ((N n)⁻¹)^2 * 4 := by
  rw [initial,det_one,one_smul,norm_smul,Real.norm_of_nonneg (inv_pos.mpr (pos _)).le,
    mul_pow,← real_inner_self_eq_norm_sq,J_low_sq]

theorem fourth_eq (n : ℕ) : (A n).fourth 1 s 1 = (A n).H 1 ((A n).signal 1 s 1) := by
  have he : (A n).signal 1 s 1 = (A n).H 1 ((A n).bracket 1 s (A n).seed) :=
    sub_eq_zero.mp (nested n 1 s 1)
  rw [he]
  rfl

theorem fourth_sq (n : ℕ) : ‖(A n).fourth 1 s 1‖^2 = (N n)^2 * 12 := by
  rw [fourth_eq,H,signal,det_one,one_smul,L_one,norm_smul,
    Real.norm_of_nonneg (pos _).le,mul_pow,J_XX_sq]

theorem N_inv : Tendsto (fun n => (N n)⁻¹) atTop (𝓝 0) := by
  have h : Tendsto N atTop atTop :=
    tendsto_atTop_mono (fun n => (show (n:ℝ) ≤ N n by unfold N; linarith))
      tendsto_natCast_atTop_atTop
  exact h.inv_tendsto_atTop

theorem spatial_of_zero {ι : Type} [DecidableEq ι] [Fintype ι]
    {T : Net ι (fun _ => V)} (ht : ∀ f : ι → R, Tendsto (fun n => T n f) atTop (𝓝 0)) :
    Spatial T := by
  intro h _ f g
  have ht' (x : ι → R) :
      Tendsto (fun n => response (fun _ => 1/2) h (T n) x) atTop (𝓝 0) := by
    unfold response
    rw [← Finset.sum_const_zero (s := (Finset.univ : Finset ι)) (M := V)]
    exact tendsto_finset_sum _ fun i _ => ht _
  simpa only [inner_zero_right,zero_add] using
    ((ht' f).inner (𝕜 := ℝ) (ht g)).add ((ht f).inner (𝕜 := ℝ) (ht' g))

theorem spatial_two : Spatial (fun n => (A n).two) := by
  apply spatial_of_zero
  intro f
  simp only [Stage.two_apply,initial]
  simpa only [zero_smul] using N_inv.smul_const (det (f 0) (f 1) • J low)

theorem spatial_three : Spatial (fun n => (A n).three) := by
  apply spatial_of_zero
  intro f
  simp only [Stage.three_apply,nested]
  exact tendsto_const_nhds

/-- The example passes the scalar hypotheses including exact disjointness. -/
theorem passes : Collapse A := regulated_words weak_local smeared
    (cap 2 (by decide)) (cap 3 le_rfl) spatial_two spatial_three

theorem matrix_zero (f g h : R) (v : List R) (hv : v.length ≤ 2) :
    Tendsto (fun n => ⟪(A n).word v,(A n).signal f g h⟫_ℝ) atTop (𝓝 0) :=
  passes.word_test f g h v (cap _ (by omega)) (cap _ (by omega))

#print axioms passes
#print axioms matrix_zero
#print axioms signal_sq
#print axioms fourth_sq
end ADM.Quantum.JetWard.Regulated.Example
