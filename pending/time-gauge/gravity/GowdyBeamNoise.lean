import GowdyBeamExpansion

/-! # Infinite vacuum term and uniform bounds for the displaced parts -/
noncomputable section
namespace ADM.Gowdy.Beam
open MeasureTheory Weyl Physical Renorm Product Filter UV Operator
open scoped InnerProductSpace ComplexConjugate Topology Interval
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 325000
set_option synthInstance.maxSize 2600
set_option maxRecDepth 3200


variable {F : Form} {A a b : ℝ}

def Controlled (B : Prescription) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ i, |(B.F i).mean| + ‖(B.F i).pair‖ ≤ C * freq i

theorem from_counter (B : Prescription)
    (D : ℝ) (hd : 0 ≤ D) (h : ∀ i, |B.c i| ≤ D * freq i) :
    Controlled B := by
  let C := ∑' i, |(B.F i).mean-B.c i|
  let P := ∑' i, ‖(B.F i).pair‖^2
  have hc : 0 ≤ C := tsum_nonneg (fun _ => abs_nonneg _)
  have hp : 0 ≤ P := tsum_nonneg (fun _ => sq_nonneg _)
  refine ⟨D+(C+P+1),by positivity,?_⟩
  intro i
  have hw : |(B.F i).mean-B.c i| ≤ C := B.scalar.le_tsum i (fun _ _ => abs_nonneg _)
  have hg : ‖(B.F i).pair‖^2 ≤ P := B.pair.le_tsum i (fun _ _ => sq_nonneg _)
  have hs : |(B.F i).mean| ≤ C+D*freq i :=
    by linarith [abs_sub_abs_le_abs_sub (B.F i).mean (B.c i),h i]
  have ht : ‖(B.F i).pair‖ ≤ P + 1 := by nlinarith [sq_nonneg (‖(B.F i).pair‖-1)]
  linarith [mul_le_mul_of_nonneg_left (freq_one i) (show 0 ≤ C+P+1 by positivity)]

theorem accumulated_control (ha : 0 < a) (hb : 0 < b) :
    Controlled (accumulated zero_lt_one ha hb) := by
  apply from_counter _ (|(b-a)/2| + |(1/a-1/b)/16|) (by positivity)
  intro i
  change |integratedCounter (freq i) a b| ≤ _
  have hk := freq_pos i
  have h1 := freq_one i
  rw [integratedCounter_eq hk ha hb,add_mul]
  apply (abs_add_le _ _).trans
  apply add_le_add
  · rw [show (b-a)*freq i/2 = (b-a)/2*freq i by ring,abs_mul,abs_of_pos hk]
  rw [abs_div,abs_of_pos hk]
  exact (div_le_self (abs_nonneg _) h1).trans (le_mul_of_one_le_right (abs_nonneg _) h1)

theorem label_bound (q p : ℝ) : ‖label q p‖ ≤ |q|+|p| := by
  unfold label
  exact (norm_add_le _ _).trans (by simp)

theorem launch_bound {k d r : ℝ} (hk : 1 ≤ k) (hd : d^2 = 1) (hr : 0 ≤ r) :
    ‖fstZ (launch k d r)‖ ≤ 2*r ∧ ‖sndZ (launch k d r)‖ ≤ 2*r := by
  have hp : 0 < k := by linarith
  have he : |d| = 1 := by nlinarith [sq_abs d,abs_nonneg d]
  have hu := div_le_self hr (show 1 ≤ Real.sqrt k from Real.le_sqrt_of_sq_le (by linarith))
  have hv := div_le_self (show 0 ≤ r/Real.sqrt k by positivity) (show 1 ≤ 2*k by linarith)
  simp only [fstZ,sndZ,launch]
  constructor
  · apply (label_bound _ _).trans
    rw [abs_zero,zero_add,abs_mul,he,one_mul,abs_of_nonneg (by positivity)]
    linarith
  apply (label_bound _ _).trans
  rw [abs_of_nonneg (by positivity),abs_of_nonneg (by positivity)]
  linarith

theorem linear_bound (z : ℂ) :
    ‖linear F z‖ ≤ (|F.mean| + ‖F.pair‖) * ‖z‖ := by
  rw [linear,add_mul]
  exact (norm_add_le _ _).trans (by rw [norm_mul,norm_mul,Complex.norm_conj,
    Complex.norm_real,Real.norm_eq_abs])

def spread := 2*(‖first‖+‖second‖)

theorem fluctuation_bound {k d r : ℝ} (hk : 1 ≤ k) (hd : d^2 = 1) (hr : 0 ≤ r) :
    ‖fluctuation F (launch k d r)‖ ≤ spread * r * (|F.mean| + ‖F.pair‖) := by
  obtain ⟨h1,h2⟩ := launch_bound hk hd hr
  rw [fluctuation]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul]
  have hx : 0 ≤ |F.mean|+‖F.pair‖ := by positivity
  exact (add_le_add
    (mul_le_mul_of_nonneg_right ((linear_bound _).trans (mul_le_mul_of_nonneg_left h1 hx)) (norm_nonneg _))
    (mul_le_mul_of_nonneg_right ((linear_bound _).trans (mul_le_mul_of_nonneg_left h2 hx))
      (norm_nonneg _))).trans_eq (by unfold spread; ring)

theorem remainder_major {B : Prescription} {C : ℝ} (hC : 0 ≤ C)
    (H : ∀ i, |(B.F i).mean| + ‖(B.F i).pair‖ ≤ C * freq i) :
    ∀ n r, 1 ≤ r → ‖remainder B n r‖ ≤ (‖B.act rest‖+2*spread*C)*r*Defect.K n := by
  have hs : 0 ≤ spread := by unfold spread; positivity
  intro n r hr
  have hr' : 0 ≤ r := by linarith
  have hk := Defect.K_gt n
  have hl : ‖extra B (data n r) 0‖ ≤ spread*r*(C*1) := by
    rw [extra_norm,low_data]
    exact (fluctuation_bound le_rfl (by norm_num : (1:ℝ)^2 = 1) hr').trans
      (mul_le_mul_of_nonneg_left (by simpa only [low_freq] using H 0) (by positivity))
  have hh : ‖extra B (data n r) (n+1)‖ ≤ spread*r*(C*Defect.K n) := by
    rw [extra_norm,high_data]
    exact (fluctuation_bound hk.le (by norm_num : (-1:ℝ)^2 = 1) hr').trans
      (mul_le_mul_of_nonneg_left (by simpa only [high_freq] using H (n+1)) (by positivity))
  rw [remainder]
  apply (norm_add_le _ _).trans
  apply (add_le_add (norm_add_le _ _) hh).trans
  rw [LinearIsometryEquiv.norm_map]
  have h1 := mul_le_mul_of_nonneg_left
    (one_le_mul_of_one_le_of_one_le hr hk.le) (norm_nonneg (B.act rest))
  have h2 := mul_le_mul_of_nonneg_left hk.le (show 0 ≤ spread*r*C by positivity)
  linarith

theorem remainder_bound {B : Prescription} (hb : Controlled B) :
    ∃ D : ℝ, ∀ n r, 1 ≤ r → ‖remainder B n r‖ ≤ D*r*Defect.K n := by
  obtain ⟨C,hC,H⟩ := hb
  exact ⟨_,remainder_major hC H⟩

#print axioms accumulated_control
#print axioms remainder_bound

end ADM.Gowdy.Beam
