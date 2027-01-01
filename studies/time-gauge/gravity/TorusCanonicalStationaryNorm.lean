import TorusCanonicalStationaryBase

/-! # Exact norm control and asymptotic recovery -/
noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical.Stationary
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate
open LatticeCharge (Site)
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window)
open AntiWick.Infinite (End neutral)
open Pair.Sample (signal)
open Sequence (origin)

set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000
variable {a s c ε δ : ℝ} {u : Atlas s c} {A : Finset Site}
  {K : Set ↥neutral} {n m : ℕ} {P Q : instruments}

variable (w : Window u a)

theorem detector_smul (z : ℂ) (P : instruments) (n m : ℕ) :
    (detector w (z • P) n m).val = z • (detector w P n m).val := by
  have hs (t : ℝ) : (install s c t (z • P)).val = z • (install s c t P).val :=
    congrArg Subtype.val (map_smul (geometry s c t).action.symm z P)
  apply ContinuousLinearMap.ext
  intro x
  simp only [detector,Control.detector_val,installed,Bernstein.blend,ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.mul_apply,hs,ContinuousLinearMap.smul_apply,map_smul,Finset.smul_sum]

theorem detector_add (P Q : instruments) (n m : ℕ) :
    (detector w (P + Q) n m).val = (detector w P n m).val + (detector w Q n m).val := by
  have hs (t : ℝ) : (install s c t (P + Q)).val =
      (install s c t P).val + (install s c t Q).val :=
    congrArg Subtype.val (map_add (geometry s c t).action.symm P Q)
  simp only [detector,Control.detector_val,installed,Bernstein.blend,hs,mul_add,
    Finset.sum_add_distrib]

theorem detector_one (n m : ℕ) : (detector w 1 n m).val = 1 := by
  have hs (t : ℝ) : (install s c t 1).val = 1 :=
    congrArg Subtype.val (map_one (geometry s c t).action.symm)
  simp only [detector,Control.detector_val,installed,Bernstein.blend,hs,mul_one]
  exact Bernstein.W_sum _ _

theorem detector_le (hp : Supported A P.val) (hm : Disjoint A (Pair.band m)) (n : ℕ) :
    ‖(detector w P n m).val‖ ≤ ‖P.val‖ := by
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  let M := ‖P.val‖+δ
  have hM : 0 < M := add_pos_of_nonneg_of_pos (norm_nonneg P.val) hδ
  let z : ℂ := (M:ℂ)⁻¹
  have hz : ‖z‖ = M⁻¹ := by rw [show z = (M:ℂ)⁻¹ from rfl,norm_inv,Complex.norm_real,
      Real.norm_eq_abs,abs_of_pos hM]
  have h₁ : ‖(z • P).val‖ ≤ 1 := by
    change ‖z • P.val‖ ≤ 1
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
    rw [ContinuousLinearMap.smul_apply,norm_smul,hz,inv_mul_le_iff₀ hM,one_mul]
    exact P.val.le_of_opNorm_le (le_add_of_nonneg_right hδ.le) x
  have h₂ := detector_norm w (P:=z • P) (hp.scale z) h₁ hm n
  rw [detector_smul] at h₂
  refine ContinuousLinearMap.opNorm_le_bound _ hM.le fun x => ?_
  have hx := (z • (detector w P n m).val).le_of_opNorm_le h₂ x
  rwa [ContinuousLinearMap.smul_apply,norm_smul,hz,inv_mul_le_iff₀ hM,one_mul] at hx

/-- Uniform norm bounds are sharp in the stationary limit. -/
theorem norm_lower (hp : Supported A P.val) (hb : ‖P.val‖ ≤ 1)
    {r : ℝ} (hr : 0 ≤ r) (hl : r < ‖P.val‖) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ m : ℕ in atTop, r < ‖(detector w P n m).val‖ := by
  let Q := installed s c P (origin w)
  have hq : r < ‖Q.val‖ := by rw [show Q = install s c (origin w).val P from rfl,install_norm]; exact hl
  obtain ⟨x,hx⟩ := Q.val.exists_mul_lt_of_lt_opNorm hr hq
  filter_upwards [Control.limit w (F:=installed s c P)
    (fun t => install_support s c t hp) (fun t => (install_norm s c t P).trans_le hb)
    (fun x => (install_continuous s u.branch P x).comp continuous_subtype_val)
    (isCompact_singleton (x:=x)) (sub_pos.mpr hx)] with n hn
  filter_upwards [hn] with m hm
  have h₁ := hm x (Set.mem_singleton x) (origin w)
  rw [dynamics_self,dynamics_self] at h₁
  change ‖(detector w P n m).val x - Q.val x‖ < _ at h₁
  by_contra! h₂
  have hy := ((detector w P n m).val.le_of_opNorm_le h₂ x)
  have h₃ := norm_sub_norm_le (Q.val x) ((detector w P n m).val x)
  rw [norm_sub_rev] at h₃
  exact (not_lt_of_ge ((sub_le_sub_left hy _).trans h₃)) h₁

theorem norm_limit (hp : Supported A P.val) (hb : ‖P.val‖ ≤ 1) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ m : ℕ in atTop,
      |‖(detector w P n m).val‖ - ‖P.val‖| < ε := by
  have h : ∀ᶠ n : ℕ in atTop, ∀ᶠ m : ℕ in atTop, ‖P.val‖ - ε < ‖(detector w P n m).val‖ := by
    by_cases h₀ : 0 ≤ ‖P.val‖ - ε
    · exact norm_lower w hp hb h₀ (sub_lt_self _ he)
    · exact Eventually.of_forall fun n => Eventually.of_forall fun m =>
        (lt_of_not_ge h₀).trans_le (norm_nonneg (detector w P n m).val)
  filter_upwards [h] with n hn
  filter_upwards [hn,Pointer.far A] with m hl hm
  rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (detector_le w hp hm.1 n))]
  exact sub_lt_comm.mp hl

#print axioms detector_add
#print axioms detector_smul
#print axioms detector_one
#print axioms detector_le
#print axioms norm_limit
end ADM.Quantum.Osgood.Quadratic.Canonical.Stationary
