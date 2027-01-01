import GowdyVolumeUVPushFieldBase

/-! # Uniqueness of the uncentered shear from its number-state derivatives

Changing the occupation by at most one per derivative gives a binomial
bound on the difference of any two solutions with the same initial values.
On a fixed short interval the bound tends to zero. -/

noncomputable section
namespace ADM.Gowdy.VolumeUV
open Weyl (phase phase_add phase_zero)
open MeasureTheory Filter Set
open scoped Topology InnerProductSpace ComplexConjugate
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 250000
set_option maxRecDepth 3200

private theorem step_bound {A B : Product.Op Oscillator} {j : ℕ} {L : ℝ}
    (h : ∀ i ≤ j+1, ‖A (ket i) - B (ket i)‖ ≤ L) :
    ‖A ((Complex.I/2) • positionKet j) - B ((Complex.I/2) • positionKet j)‖ ≤
      2*((j:ℝ)+1) * L := by
  let v (i : ℕ) := A (ket i) - B (ket i)
  have hL := (norm_nonneg _).trans (h 0 (Nat.zero_le _))
  have hj : ‖(j:ℂ)+1‖ ≤ (j:ℝ)+1 := by
    exact (norm_add_le _ _).trans_eq (by rw [Complex.norm_natCast,norm_one])
  rw [map_smul,map_smul,← smul_sub,norm_smul,norm_div,Complex.norm_I,
    show ‖(2:ℂ)‖ = 2 by simp]
  have he : A (positionKet j) - B (positionKet j) =
      (j:ℂ) • v (j-1) + (2*(j:ℂ)) • v j + ((j:ℂ)+1) • v (j+1) + v j := by
    simp only [positionKet,map_add,map_smul,v,smul_sub]
    abel
  rw [he]
  refine le_trans (b := 1/2 * ((j:ℝ)*L + (2*j)*L + ((j:ℝ)+1)*L + L)) ?_ (by
    nlinarith only [hL])
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  refine (norm_add_le _ _).trans (add_le_add ?_ (h j (by omega)))
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (norm_add_le _ _).trans ?_
    rw [norm_smul,norm_smul,norm_mul,Complex.norm_natCast,show ‖(2:ℂ)‖ = 2 by simp]
    exact add_le_add (mul_le_mul_of_nonneg_left (h _ (by omega)) (by positivity))
      (mul_le_mul_of_nonneg_left (h _ (by omega)) (by positivity))
  · rw [norm_smul]
    exact mul_le_mul hj (h _ le_rfl) (norm_nonneg _) (by positivity)

private def major (n j : ℕ) (x : ℝ) :=
  2 * ((j+n).choose n:ℝ) * (2*x)^n

private theorem major_deriv (n j : ℕ) (x : ℝ) :
    HasDerivAt (major (n+1) j) (2*((j:ℝ)+1)*major n (j+1) x) x := by
  have h : (((j+n+1).choose (n+1)):ℝ) * ((n:ℝ)+1) =
      (((j+n+1).choose n):ℝ) * ((j:ℝ)+1) := by
    have he := Nat.choose_succ_right_eq (j+n+1) n
    rw [show j+n+1-n = j+1 by omega] at he
    exact_mod_cast he
  refine ((((hasDerivAt_id' x).const_mul 2).fun_pow (n+1)).const_mul
    (2 * ((j+(n+1)).choose (n+1):ℝ))).congr_deriv ?_
  simp only [major,Nat.add_sub_cancel,Nat.cast_succ,← Nat.add_assoc,
    show j+1+n = j+n+1 by omega]
  linear_combination 4*(2*x)^n*h

/-- The domain here consists only of individual number states. -/
def GeneratesPosition (A : ℝ → Product.Op Oscillator) : Prop :=
  ∀ j g, HasDerivAt (fun t => A t (ket j)) (A g ((Complex.I/2) • positionKet j)) g

theorem push_generates : GeneratesPosition push := push_ket_deriv

private theorem local_bound {A B : ℝ → Product.Op Oscillator}
    (hA : GeneratesPosition A) (hB : GeneratesPosition B)
    {a d : ℝ} (ha : ∀ i, A a (ket i) = B a (ket i)) (hd : |d| ≤ 1)
    (n j : ℕ) (x : ℝ) (hx : 0 ≤ x) :
    ‖A (a+d*x) (ket j) - B (a+d*x) (ket j)‖ ≤ major n j x := by
  induction n generalizing j x with
  | zero =>
    refine (norm_sub_le _ _).trans ?_
    simp [major,ket_norm]
    norm_num
  | succ n ih =>
    let f (t : ℝ) := A (a+d*t) (ket j) - B (a+d*t) (ket j)
    let v := (Complex.I/2) • positionKet j
    let g (t : ℝ) := d • (A (a+d*t) v - B (a+d*t) v)
    have hf (t : ℝ) : HasDerivAt f (g t) t := by
      have hh : HasDerivAt (fun t => a+d*t) d t := by
        simpa using (((hasDerivAt_id' t).const_mul d).const_add a)
      exact ((hA j (a+d*t)).sub (hB j (a+d*t))).scomp t hh
    have h0 : ‖f 0‖ ≤ major (n+1) j 0 := by simp [f,ha,major]
    have hb (t : ℝ) (ht : t ∈ Ico 0 x) : ‖g t‖ ≤ 2*((j:ℝ)+1)*major n (j+1) t := by
      unfold g
      rw [norm_smul,Real.norm_eq_abs]
      refine (mul_le_of_le_one_left (norm_nonneg _) hd).trans (step_bound ?_)
      intro i hi
      refine (ih i t ht.1).trans ?_
      unfold major
      have ht' := ht.1
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (by exact_mod_cast Nat.choose_le_choose n (Nat.add_le_add_right hi n))
        (by norm_num)) (by positivity)
    exact image_norm_le_of_norm_deriv_right_le_deriv_boundary
      (fun t _ => (hf t).continuousAt.continuousWithinAt)
      (fun t _ => (hf t).hasDerivWithinAt) h0 (major_deriv n j) hb (right_mem_Icc.mpr hx)

private theorem local_eq {A B : ℝ → Product.Op Oscillator}
    (hA : GeneratesPosition A) (hB : GeneratesPosition B)
    {a b : ℝ} (ha : ∀ i, A a (ket i) = B a (ket i))
    (hb : |b-a| < 1/4) (j : ℕ) : A b (ket j) = B b (ket j) := by
  obtain ⟨d,hd,he⟩ : ∃ d : ℝ, |d| ≤ 1 ∧ a+d*|b-a| = b := by
    rcases le_total a b with hab|hab
    · exact ⟨1, by norm_num, by rw [abs_of_nonneg (sub_nonneg.mpr hab)]; ring⟩
    · exact ⟨-1, by norm_num, by rw [abs_of_nonpos (sub_nonpos.mpr hab)]; ring⟩
  have h0 : Tendsto (fun n : ℕ => 2 * (2:ℝ)^j * (4*|b-a|)^n) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by positivity : 0 ≤ 4*|b-a|) (by linarith only [hb])).const_mul (2 * (2:ℝ)^j)
  apply sub_eq_zero.mp
  apply norm_le_zero_iff.mp
  apply ge_of_tendsto' h0
  intro n
  have h := local_bound hA hB ha hd n j _ (abs_nonneg (b-a))
  rw [he] at h
  refine h.trans ?_
  calc
    major n j |b-a| ≤ 2 * (2:ℝ)^(j+n) * (2*|b-a|)^n := by
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by norm_num))
        (by positivity)
      exact_mod_cast Nat.choose_le_two_pow (j+n) n
    _ = _ := by rw [pow_add,mul_assoc,mul_assoc,← mul_pow]; ring

/-- Equality on all number states determines a bounded unitary. -/
private theorem ket_ext {A B : Product.Op Oscillator}
    (h : ∀ i, A (ket i) = B (ket i)) : A = B := by
  have he : A.symm = B.symm := by
    apply LinearIsometryEquiv.ext
    intro x
    apply lp.ext
    funext j
    rw [← coordinate_apply,← coordinate_apply]
    change ⟪ket j,A.symm x⟫_ℂ = ⟪ket j,B.symm x⟫_ℂ
    rw [← LinearIsometryEquiv.inner_map_eq_flip,← LinearIsometryEquiv.inner_map_eq_flip,h]
  simpa only [LinearIsometryEquiv.symm_symm] using congrArg LinearIsometryEquiv.symm he

/-- The basis derivatives and one initial value determine the full evolution.
A group law for either candidate is unnecessary. -/
theorem GeneratesPosition.unique {A B : ℝ → Product.Op Oscillator}
    (hA : GeneratesPosition A) (hB : GeneratesPosition B) {a : ℝ}
    (ha : ∀ i, A a (ket i) = B a (ket i)) : A = B := by
  let S := {t : ℝ | ∀ i, A t (ket i) = B t (ket i)}
  have hc : IsClosed S := by
    rw [show S = ⋂ i : ℕ, {t : ℝ | A t (ket i) = B t (ket i)} by ext t; simp [S]]
    exact isClosed_iInter (fun i => isClosed_eq
      (continuous_iff_continuousAt.mpr fun t => (hA i t).continuousAt)
      (continuous_iff_continuousAt.mpr fun t => (hB i t).continuousAt))
  have ho : IsOpen S := by
    apply isOpen_iff_mem_nhds.mpr
    intro t ht
    refine Filter.mem_of_superset (Metric.ball_mem_nhds t (by norm_num : (0:ℝ) < 1/4)) ?_
    intro u hu
    rw [Metric.mem_ball,Real.dist_eq] at hu
    exact local_eq hA hB ht hu
  have hh : S = univ := (show IsClopen S from ⟨hc,ho⟩).eq_univ ⟨a,ha⟩
  exact funext fun t => ket_ext (show t ∈ S by rw [hh]; exact mem_univ t)

theorem push_unique {U : ℝ → Product.Op Oscillator}
    (h0 : ∀ x, U 0 x = x)
    (hd : ∀ j g, HasDerivAt (fun t => U t (ket j)) (U g ((Complex.I/2) • positionKet j)) g) :
    U = push :=
  GeneratesPosition.unique (A := U) hd push_generates (a := 0)
    (fun i => (h0 (ket i)).trans (push_zero (ket i)).symm)

#print axioms GeneratesPosition.unique
#print axioms push_unique
#print axioms GeneratesPosition
#print axioms push_generates

end ADM.Gowdy.VolumeUV
