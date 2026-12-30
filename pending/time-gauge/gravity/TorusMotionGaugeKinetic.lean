import TorusMotionGaugeBase
import TorusMotionNorm

/-! # Quantitative comparison of original and corrected kinetic energies -/
noncomputable section
namespace ADM.Quantum.Motion
open Filter Set
open scoped Topology ContDiff
open TorusSpace Wheeler
open LatticeLift (kin kin_scale_left kin_scale_right kin_add_left kin_add_right
  div_add div_scale pair_rate rate_pair)
open TorusStaticKin (lap hess correction reduce inverse_constant correction_div correction_null
  correction_sym correction_trace correction_pair kin_swap reduce_trace)
open TorusLapse (Cap)
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 1400000

variable {z : Q} {B A : Tensor R} {f : R}


theorem gauge_inverse (hb : ∀ x, Cap x ((g z).q - delta) (1/256000)) (x : Point) :
    Cap x ((g z).b - delta) (1/64000) :=
  (TorusStaticCurv.inverse_bound (hb x) (by norm_num)).le (by norm_num)

theorem gauge_rows {J : Tensor R} {m : ℝ} (hm : m ≤ 1/3)
    (h : ∀ x, Cap x (J - delta) m) (x : Point) (i : I) :
    ∑ j, |eval x (J i j)| ≤ 2 := by
  calc
    _ ≤ ∑ j, (|eval x ((delta : Tensor R) i j)| + m) := by
      refine Finset.sum_le_sum fun j _ => ?_
      have e := h x i j
      simp only [Pi.sub_apply,map_sub] at e
      have a := (abs_sub_abs_le_abs_sub _ _).trans e
      linarith only [a]
    _ = 1 + 3*m := by simp [delta,apply_ite,Finset.sum_add_distrib,I]
    _ ≤ 2 := by linarith only [hm]

theorem gauge_entry {J : Tensor R} {m : ℝ} (hm : m ≤ 1)
    (h : ∀ x, Cap x (J - delta) m) (x : Point) : Cap x J 2 := by
  have hh := (h x).plus (TorusLapse.Cap.delta x)
  rw [sub_add_cancel] at hh
  exact hh.le (by linarith only [hm])

theorem gauge_metric (hb : ∀ x, Cap x ((g z).q - delta) (1/256000)) (A : Tensor R) :
    M A ^ 2 / 4 ≤ avg (kin (g z).q A A) + L (pair (g z).q A)^2 / 2 ∧
    avg (kin (g z).q A A) + L (pair (g z).q A)^2 / 2 ≤ 4 * M A ^ 2 := by
  have hl : avg (pair A A) ≤ avg ((2:ℝ)^2 • pair A (both (g z).q A)) := by
    apply LatticeGauge.compare
    intro x
    rw [map_smul,smul_eq_mul]
    exact TorusStaticKin.metric_lower z A x (gauge_rows (m:=1/64000) (by norm_num) (gauge_inverse hb) x)
  have hu : avg (pair A (both (g z).q A)) ≤ avg ((2:ℝ)^2 • pair A A) := by
    apply LatticeGauge.compare
    intro x
    rw [map_smul,smul_eq_mul]
    exact TorusStaticKin.both_upper (g z).sq A x (gauge_rows (m:=1/256000) (by norm_num) hb x)
  rw [map_smul,smul_eq_mul] at hl hu
  rw [M_sq,L_sq,kin,half,← Algebra.smul_def,map_sub,map_smul,smul_eq_mul]
  constructor <;> linarith only [hl,hu]

theorem gauge_lower (hq : ∀ i j k, chart.d k ((g z).q i j) = 0)
    (hb : ∀ x, Cap x ((g z).q - delta) (1/256000)) (B : Tensor R) (f : R) :
    M (reduce (g z).b B f) ^ 2 / 4 ≤ avg (kin (g z).q B B) +
      L (pair (g z).q (reduce (g z).b B f)) ^ 2 / 2 +
      W (divT chart B) * W (grad chart f) := by
  rw [gauge_kin hq B f]
  linarith only [(gauge_metric hb (reduce (g z).b B f)).1,
    (abs_le.mp (W_cs (divT chart B) (grad chart f))).1]

theorem gauge_upper (hq : ∀ i j k, chart.d k ((g z).q i j) = 0)
    (hb : ∀ x, Cap x ((g z).q - delta) (1/256000)) (B : Tensor R) (f : R) :
    avg (kin (g z).q B B) ≤
      4 * M (reduce (g z).b B f) ^ 2 + W (divT chart B) * W (grad chart f) := by
  rw [gauge_kin hq B f]
  linarith only [(gauge_metric hb (reduce (g z).b B f)).2,
    (abs_le.mp (W_cs (divT chart B) (grad chart f))).2,
    sq_nonneg (L (pair (g z).q (reduce (g z).b B f)))]

theorem gauge_part_le (hq : ∀ i j k, chart.d k ((g z).q i j) = 0)
    (hb : ∀ x, Cap x ((g z).q - delta) (1/256000)) (f : R) :
    M (gaugePart z f) ≤ 2 * L (lap (g z).b f) := by
  have h := (gauge_metric hb (gaugePart z f)).1
  rw [gauge_kin_zero hq,gauge_trace] at h
  apply le_of_sq_le_sq _ (mul_nonneg (by norm_num) (L_nonneg _))
  linarith only [h,sq_nonneg (L (lap (g z).b f))]


/-- Sum estimate in the fixed spatial dimension. -/
theorem gauge_L_sum {v : I → R} {r : ℝ} (h : ∀ i, L (v i) ≤ r) :
    L (∑ i, v i) ≤ 3 * r := by
  rw [show (∑ i, v i) = v 0 + v 1 + v 2 by simp [I,Fin.sum_univ_three,add_assoc]]
  linarith only [L_add (v 0 + v 1) (v 2),L_add (v 0) (v 1),h 0,h 1,h 2]

theorem gauge_L_sub (a b : R) : L (a-b) ≤ L a + L b := by
  have h := L_add a ((-1:ℝ) • b)
  rw [L_smul,abs_neg,abs_one,one_mul,neg_one_smul,← sub_eq_add_neg] at h
  exact h

theorem gauge_pair_cap {m : ℝ} (h : ∀ x, Cap x A m) (B : Tensor R) :
    L (pair A B) ≤ 9 * m * M B := by
  have hm : 0 ≤ m := (abs_nonneg _).trans (h 0 0 0)
  rw [show 9*m*M B = 3*(3*(m*M B)) by ring,pair]
  refine gauge_L_sum fun i => gauge_L_sum fun j => ?_
  exact (L_mul (f := A i j) (fun x => h x i j) _).trans
    (mul_le_mul_of_nonneg_left (L_tensor B i j) hm)

/-- This estimate holds for arbitrary f. There is no error tolerance in
the bound recovering the unreduced momentum. -/
theorem gauge_recover (hq : ∀ i j k, chart.d k ((g z).q i j) = 0)
    (hb : ∀ x, Cap x ((g z).q - delta) (1/256000)) (B : Tensor R) (f : R) :
    M B ≤ 37 * M (reduce (g z).b B f) + 2 * L (pair (g z).q B) := by
  let U := reduce (g z).b B f
  have ht : lap (g z).b f = pair (g z).q B - pair (g z).q U := by
    rw [show U = reduce (g z).b B f from rfl,reduce_trace]
    abel
  have hd := gauge_part_le hq hb f
  rw [ht] at hd
  have he := M_add U (gaugePart z f)
  rw [gauge_split z B f] at he
  have hq' : ∀ x, Cap x (g z).q 2 := gauge_entry (m:=1/256000) (by norm_num) hb
  change M B ≤ 37 * M U + 2 * L (pair (g z).q B)
  linarith only [he,hd,gauge_L_sub (pair (g z).q B) (pair (g z).q U),gauge_pair_cap hq' U]

#print axioms gauge_recover

#print axioms gauge_lower
#print axioms gauge_upper
#print axioms gauge_part_le
end ADM.Quantum.Motion
