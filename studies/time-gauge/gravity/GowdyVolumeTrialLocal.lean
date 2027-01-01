import GowdyVolumeTrialStep
import GowdyVolumeGraphModel

/-! # Local regulator estimates for the cyclic product -/

noncomputable section
namespace ADM.Gowdy.VolumeTrial
open VolumeGraph VolumeRotor
open scoped InnerProductSpace
set_option maxHeartbeats 1200000
set_option maxRecDepth 3300
set_option synthInstance.maxHeartbeats 350000
set_option synthInstance.maxSize 3200

variable {m N : ℕ} [NeZero m] [NeZero N] {δ η : ℝ}

theorem Controlled.momentum_bound {t : ℝ} {u d : ZMod m × ZMod m}
    (h : Controlled δ η t u d) (ht : 0 < t) (hbar : ℝ) (i : ZMod N) :
    ‖momentum t hbar i u (product N m δ η)‖ ≤
      3*|hbar| * (‖product N m δ η‖ / spacing N) := by
  have hs := spacing_pos N
  change ‖(-Complex.I * (factor N t hbar : ℂ)) •
    (pull (shiftAt i u) (product N m δ η) -
      (pull (shiftAt i u)).symm (product N m δ η))‖ ≤ _
  rw [norm_smul,norm_mul,norm_neg,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs]
  refine (mul_le_mul_of_nonneg_left (h.center ht i) (abs_nonneg _)).trans_eq ?_
  rw [factor,abs_div,abs_of_pos (show 0 < 2*t*spacing N by positivity)]
  field_simp
  ring

theorem diagonal_bound {ι : Type} [Fintype ι] {x : Wave ι} {U : ι → ℝ} {D : ℝ}
    (hD : 0 ≤ D) (h : ∀ c, x c ≠ 0 → |U c| ≤ D) : ‖diagonal U x‖ ≤ D * ‖x‖ := by
  apply norm_bound hD
  intro c
  rw [diagonal_apply,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  by_cases hx : x c = 0
  · rw [hx,norm_zero,mul_zero,mul_zero]
  exact mul_le_mul_of_nonneg_right (h c hx) (norm_nonneg _)

theorem diff_bound {ι : Type} [Fintype ι] {x : Wave ι} {U : ZMod N → Operator ι}
    (h : ∀ i, ‖U i x‖ ≤ 2*‖x‖) (i : ZMod N) :
    ‖diff U i x‖ ≤ 4*(‖x‖ / spacing N) := by
  have hs := spacing_pos N
  rw [diff,ContinuousLinearMap.smul_apply,ContinuousLinearMap.sub_apply,norm_smul,
    Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hs)]
  refine (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans
    (add_le_add (h (i+1)) (h i))) (inv_pos.mpr hs).le).trans_eq ?_
  rw [div_eq_mul_inv]
  ring

variable (hbar : ℝ)
local notation "A" => lattice N m δ η hbar
local notation "x" => product N m δ η

theorem p_bound (hδ : 0 < δ) (i : ZMod N) :
    ‖(A).p i (x)‖ ≤ 3*|hbar| * (‖x‖ / spacing N) := by
  obtain ⟨d,hd⟩ := controlled_q (m := m) hδ η
  exact hd.momentum_bound hδ hbar i

theorem M_bound (hη : 0 < η) (i : ZMod N) :
    ‖(A).M i (x)‖ ≤ 3*|hbar| * (‖x‖ / spacing N) := by
  obtain ⟨d,hd⟩ := controlled_psi (m := m) δ hη
  exact hd.momentum_bound hη hbar i

theorem q_bound (i : ZMod N) : ‖diff (A).q i (x)‖ ≤ 4*(‖x‖ / spacing N) := by
  apply diff_bound
  intro j
  exact diagonal_bound (U := readQ δ j) (by norm_num)
    (fun _ hx => (product_support hx j).1.le)

theorem psi_bound (i : ZMod N) : ‖diff (A).ψ i (x)‖ ≤ 4*(‖x‖ / spacing N) := by
  apply diff_bound
  intro j
  exact diagonal_bound (U := readPsi η j) (by norm_num)
    (fun _ hx => (product_support hx j).2.le)

theorem M_support (i : ZMod N) (c : Config N m) (h : (A).M i (x) c ≠ 0) :
    |readQ δ i c| < 2 := by
  contrapose! h
  have h₁ : (x) (c + kick i (0,1)) = 0 := by
    by_contra hz
    have hh := (product_support hz i).1
    simp only [readQ,Pi.add_apply,kick_apply,if_true,Prod.fst_add,add_zero] at hh
    exact (not_lt.mpr h) hh
  have h₂ : (x) (c - kick i (0,1)) = 0 := by
    by_contra hz
    have hh := (product_support hz i).1
    simp only [readQ,Pi.sub_apply,kick_apply,if_true,Prod.fst_sub,sub_zero] at hh
    exact (not_lt.mpr h) hh
  rw [M_apply,h₁,h₂,sub_zero,mul_zero]

theorem down_M_bound (hη : 0 < η) (i : ZMod N) :
    ‖(A).down i ((A).M i (x))‖ ≤
      Real.exp 2 * (3*|hbar| * (‖x‖ / spacing N)) := by
  apply le_trans _ (mul_le_mul_of_nonneg_left (M_bound (m:=m) (δ:=δ) hbar hη i) (Real.exp_pos _).le)
  apply diagonal_bound (U := fun c => Real.exp (-readQ δ i c)) (Real.exp_pos _).le
  intro c hc
  rw [abs_of_pos (Real.exp_pos _),Real.exp_le_exp]
  exact (neg_le_abs _).trans (M_support hbar i c hc).le

theorem up_psi_bound (i : ZMod N) :
    ‖(A).up i (diff (A).ψ i (x))‖ ≤ Real.exp 2 * (4*(‖x‖ / spacing N)) := by
  apply le_trans _ (mul_le_mul_of_nonneg_left (psi_bound (m:=m) (δ:=δ) (η:=η) hbar i) (Real.exp_pos _).le)
  apply diagonal_bound (U := fun c => Real.exp (readQ δ i c)) (Real.exp_pos _).le
  intro c hc
  rw [abs_of_pos (Real.exp_pos _),Real.exp_le_exp]
  have hx : (x) c ≠ 0 := by
    intro hh
    apply hc
    rw [diff,ContinuousLinearMap.smul_apply,ContinuousLinearMap.sub_apply,
      PiLp.smul_apply,PiLp.sub_apply,ψ_apply,ψ_apply,hh,mul_zero,mul_zero,sub_zero,smul_zero]
  exact (le_abs_self _).trans (product_support hx i).1.le

#print axioms Controlled.momentum_bound
#print axioms diagonal_bound
#print axioms diff_bound
#print axioms p_bound
#print axioms M_bound
#print axioms q_bound
#print axioms psi_bound
#print axioms M_support
#print axioms down_M_bound
#print axioms up_psi_bound

end ADM.Gowdy.VolumeTrial
