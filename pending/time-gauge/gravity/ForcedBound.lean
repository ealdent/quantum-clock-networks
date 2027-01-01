import ForcedBoundAxes
import ForcedBoundMean

/-! # Sharp integrated lower bounds from the complementary minors

The same estimates apply to all smooth scalar fields. All volume and
inverse-density weights refer to the normalized torus average.
-/
noncomputable section
namespace ADM.Quantum.Forced
open TorusSpace Wheeler HJ
set_option synthInstance.maxHeartbeats 205000
set_option maxHeartbeats 1000000

private theorem diagonal_det (q : Tensor ℝ) (hs : Sym q)
    (ha : 0 < q 0 0) (hm : 0 < minor₂ q) (hc : 0 < q 2 2) :
    det q ≤ q 0 0 * q 1 1 * q 2 2 := by
  have h : 0 ≤ q 0 0 * (minor₂ q * q 2 2 - det q) := by
    calc
      0 ≤ (q 0 0 * q 1 2 - q 0 1 * q 0 2)^2 + minor₂ q * (q 0 2)^2 :=
        add_nonneg (sq_nonneg _) (mul_nonneg hm.le (sq_nonneg _))
      _ = _ := by
        rw [minor₂,det,hs 1 0,hs 2 1,hs 2 0]
        ring
  have e : minor₂ q ≤ q 0 0 * q 1 1 := by
    rw [minor₂,hs 1 0]
    exact sub_le_self _ (mul_self_nonneg _)
  exact (sub_nonneg.mp (nonneg_of_mul_nonneg_right h ha)).trans
    (mul_le_mul_of_nonneg_right e hc.le)

theorem diagonal_volume (z : Q) (x : Point) :
    eval x (g z).v ^ 2 ≤ eval x ((g z).q 0 0) * eval x ((g z).q 1 1) * eval x ((g z).q 2 2) := by
  let q : Tensor ℝ := fun i j => eval x ((g z).q i j)
  have hs : Sym q := fun i j => congrArg (eval x) ((g z).sq i j)
  have ha : 0 < q 0 0 := (admissible z).2.1 x
  have hm : 0 < minor₂ q := by
    have h : 0 < eval x (minor₂ (g z).q) := (admissible z).2.2.1 x
    rwa [minor₂,map_sub,map_mul,map_mul] at h
  have hd : eval x (g z).v ^ 2 = det q := by
    have h := congrArg (eval x) (g_square z)
    simp only [det,map_add,map_sub,map_mul] at h
    rw [pow_two]
    exact h
  exact hd.trans_le (diagonal_det q hs ha hm (positive_q22 z x))

private theorem pos_q (z : Q) (i : I) (x : Point) : 0 < eval x ((g z).q i i) := by
  have h : 0 < eval x ((g z).q 0 0) := (admissible z).2.1 x
  fin_cases i
  · exact h
  · have e := (pow_pos (g_positive z x) 2).trans_le (diagonal_volume z x)
    exact pos_of_mul_pos_right (pos_of_mul_pos_left e (positive_q22 z x).le) h.le
  · exact positive_q22 z x

private theorem vw (z : Q) (x : Point) : eval x (g z).v * eval x (g z).w = 1 := by
  rw [← map_mul,(g z).volume,map_one]

private theorem pos_w (z : Q) (x : Point) : 0 < eval x (g z).w :=
  pos_of_mul_pos_right ((vw z x).symm ▸ one_pos) (g_positive z x).le

private theorem pos_L (z : Q) (i : I) (x : Point) :
    0 < eval x (region.read z (lower i)) := by
  rw [read_lower,map_mul]
  exact mul_pos (pos_w z x) (pos_q z i x)

private theorem pos_S (z : Q) (i : I) (x : Point) :
    0 < eval x (region.read z (lowerSq i)) := by
  rw [read_lowerSq,map_mul,map_pow,map_pow]
  exact mul_pos (pow_pos (pos_w z x) _) (pow_pos (pos_q z i x) _)

theorem lower_pointwise (z : Q) (x : Point) :
    1 ≤ eval x (g z).v * eval x (region.read z (lower 0)) *
      eval x (region.read z (lower 1)) * eval x (region.read z (lower 2)) := by
  simp only [read_lower,map_mul]
  calc
    1 = (eval x (g z).v * eval x (g z).w)^3 := by rw [vw,one_pow]
    _ = (eval x (g z).v * eval x (g z).w^3) * eval x (g z).v^2 := by ring
    _ ≤ (eval x (g z).v * eval x (g z).w^3) * (eval x ((g z).q 0 0) *
        eval x ((g z).q 1 1) * eval x ((g z).q 2 2)) :=
      mul_le_mul_of_nonneg_left (diagonal_volume z x)
        (mul_pos (g_positive z x) (pow_pos (pos_w z x) _)).le
    _ = _ := by ring

theorem lowerSq_pointwise (z : Q) (x : Point) :
    1 ≤ eval x (g z).v ^ 5 * eval x (region.read z (lowerSq 0)) *
      eval x (region.read z (lowerSq 1)) * eval x (region.read z (lowerSq 2)) := by
  calc
    1 = (eval x (g z).v * eval x (g z).w)^3 * (1:ℝ)^2 := by rw [vw,one_pow,one_pow,mul_one]
    _ ≤ (eval x (g z).v * eval x (g z).w)^3 *
        (eval x (g z).v * eval x (region.read z (lower 0)) *
          eval x (region.read z (lower 1)) * eval x (region.read z (lower 2)))^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ zero_le_one (lower_pointwise z x) _)
        (by rw [vw,one_pow]; exact zero_le_one)
    _ = _ := by simp only [read_lower,read_lowerSq,map_mul,map_pow]; ring

theorem lower_product (z : Q) :
    1 ≤ region.calculus.value z metric.v * region.calculus.value z (lower 0) *
      region.calculus.value z (lower 1) * region.calculus.value z (lower 2) := by
  change 1 ≤ avg (region.read z metric.v) * _ * _ * _
  rw [read_v]
  simpa only [pow_one] using mean_product (n := 1) (Or.inl rfl) (g z).v
    (fun i => region.read z (lower i)) (g_positive z) (pos_L z)
    (fun x => by rw [pow_one]; exact lower_pointwise z x)

theorem lowerSq_product (z : Q) :
    1 ≤ (region.calculus.value z metric.v)^5 * region.calculus.value z (lowerSq 0) *
      region.calculus.value z (lowerSq 1) * region.calculus.value z (lowerSq 2) := by
  change 1 ≤ (avg (region.read z metric.v))^5 * _ * _ * _
  rw [read_v]
  exact mean_product (n := 5) (Or.inr rfl) (g z).v
    (fun i => region.read z (lowerSq i)) (g_positive z) (pos_S z) (lowerSq_pointwise z)

private theorem volume_pos (z : Q) : 0 < region.calculus.value z metric.v := by
  change 0 < avg (region.read z metric.v)
  rw [read_v]
  exact avg_pos _ (g_positive z)

theorem lower_bound (z : Q) :
    27 ≤ region.calculus.value z metric.v * (∑ i : I, region.calculus.value z (lower i))^3 := by
  rw [Fin.sum_univ_three]
  exact sum_bound (volume_pos z) (avg_pos _ (pos_L z 0)) (avg_pos _ (pos_L z 1))
    (avg_pos _ (pos_L z 2)) (lower_product z)

theorem lowerSq_bound (z : Q) :
    27 ≤ (region.calculus.value z metric.v)^5 *
      (∑ i : I, region.calculus.value z (lowerSq i))^3 := by
  rw [Fin.sum_univ_three]
  exact sum_bound (pow_pos (volume_pos z) 5) (avg_pos _ (pos_S z 0)) (avg_pos _ (pos_S z 1))
    (avg_pos _ (pos_S z 2)) (lowerSq_product z)

#print axioms diagonal_volume
#print axioms lower_pointwise
#print axioms lowerSq_pointwise
#print axioms lower_product
#print axioms lowerSq_product
#print axioms lower_bound
#print axioms lowerSq_bound
end ADM.Quantum.Forced
