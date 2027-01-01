import ForcedBase

/-! # A sharp lower bound from the inverse-metric diagonal

The two leading-minor identities below give the necessary Hadamard
inequality without orthogonalizing the metric in the chosen chart.
-/
noncomputable section
namespace ADM.Quantum.Forced
open TorusSpace Wheeler HJ
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 950000

theorem cofactor_product (q : Tensor ℝ) (hs : Sym q)
    (ha : 0 < q 0 0) (hm : 0 < minor₂ q) (hd : 0 < det q) :
    (det q)^2 ≤ cof q 0 0 * cof q 1 1 * cof q 2 2 := by
  have hm' : minor₂ q ≤ q 0 0 * q 1 1 := by
    rw [minor₂,hs 1 0]
    exact sub_le_self _ (mul_self_nonneg _)
  have hb := pos_of_mul_pos_right (hm.trans_le hm') ha.le
  have e₀ : cof q 0 0 * minor₂ q - q 1 1 * det q =
      (q 1 1 * q 0 2 - q 0 1 * q 1 2)^2 := by
    change (q 1 1 * q 2 2 - q 1 2 * q 2 1) * minor₂ q - q 1 1 * det q = _
    rw [minor₂,det,hs 1 0,hs 2 1,hs 2 0]
    ring
  have e₁ : cof q 1 1 * minor₂ q - q 0 0 * det q =
      (q 0 0 * q 1 2 - q 0 1 * q 0 2)^2 := by
    change (q 0 0 * q 2 2 - q 0 2 * q 2 0) * minor₂ q - q 0 0 * det q = _
    rw [minor₂,det,hs 1 0,hs 2 1,hs 2 0]
    ring
  have h₀ : q 1 1 * det q ≤ cof q 0 0 * minor₂ q := sub_nonneg.mp (e₀.symm ▸ sq_nonneg _)
  have h₁ : q 0 0 * det q ≤ cof q 1 1 * minor₂ q := sub_nonneg.mp (e₁.symm ▸ sq_nonneg _)
  apply le_of_mul_le_mul_right _ hm
  calc
    _ ≤ (det q)^2 * (q 0 0 * q 1 1) := mul_le_mul_of_nonneg_left hm' (sq_nonneg _)
    _ = (q 1 1 * det q) * (q 0 0 * det q) := by ring
    _ ≤ (cof q 0 0 * minor₂ q) * (cof q 1 1 * minor₂ q) :=
      mul_le_mul h₀ h₁ (mul_pos ha hd).le ((mul_pos hb hd).le.trans h₀)
    _ = _ := by rw [show cof q 2 2 = minor₂ q from rfl]; ring

theorem inverse_product (z : Q) (x : Point) :
    1 ≤ eval x (g z).v ^ 2 * eval x ((g z).b 0 0) *
      eval x ((g z).b 1 1) * eval x ((g z).b 2 2) := by
  let q : Tensor ℝ := fun i j => eval x ((g z).q i j)
  let v := eval x (g z).v
  have hv : 0 < v := g_positive z x
  have hs : Sym q := fun i j => congrArg (eval x) ((g z).sq i j)
  have ha : 0 < q 0 0 := (admissible z).2.1 x
  have hm : 0 < minor₂ q := by
    have h : 0 < eval x (minor₂ (g z).q) := (admissible z).2.2.1 x
    rwa [minor₂,map_sub,map_mul,map_mul] at h
  have hd : det q = v^2 := by
    have h := congrArg (eval x) (g_square z)
    simp only [det,map_add,map_sub,map_mul] at h
    rw [pow_two]
    exact h.symm
  have hc (i : I) : cof q i i = v^2 * eval x ((g z).b i i) := by
    have e : cof q i i = eval x (cof (g z).q i i) := by
      fin_cases i <;> simp [cof,q]
    have b : cof (g z).q = ((g z).v * (g z).v) • (g z).b := cof_eq (g z).volume
    rw [e,b]
    change eval x (((g z).v * (g z).v) * (g z).b i i) = _
    rw [map_mul,map_mul,pow_two]
  have h := cofactor_product q hs ha hm (hd.symm ▸ pow_pos hv 2)
  rw [hd,hc,hc,hc] at h
  apply le_of_mul_le_mul_left _ (pow_pos (pow_pos hv 2) 2)
  rw [mul_one]
  exact h.trans_eq (by unfold v; ring)

private theorem density_bound (v a b c : ℝ) (hv : 0 < v)
    (h : 1 ≤ v^2 * a * b * c) : 4 ≤ v + (v*a^2 + v*b^2 + v*c^2) := by
  have h₀ := mul_nonneg (add_nonneg (sq_nonneg (1-a)) (sq_nonneg (b-c)))
    (add_nonneg (sq_nonneg (1+a)) (sq_nonneg (b+c)))
  have h₁ : 16*a*b*c ≤ (1+a^2+b^2+c^2)^2 := by
    linear_combination h₀ + 4 * sq_nonneg (a-b*c)
  have h₂ : 4^2 ≤ (v + (v*a^2 + v*b^2 + v*c^2))^2 := by
    linear_combination 16 * h + mul_le_mul_of_nonneg_left h₁ (sq_nonneg v)
  have hp : 0 ≤ v + (v*a^2 + v*b^2 + v*c^2) := by positivity
  nlinarith

theorem pointwise_gap (z : Q) (x : Point) :
    4 ≤ eval x (region.read z metric.v + ∑ i : I, region.read z (diagSq i)) := by
  simp only [Fin.sum_univ_three,read_v,read_sq,map_add,map_mul,map_pow]
  exact density_bound _ _ _ _ (g_positive z x) (inverse_product z x)

/-- A normalized integral on the smooth three-torus. -/
theorem gap (z : Q) :
    4 ≤ region.calculus.value z metric.v + ∑ i : I, region.calculus.value z (diagSq i) := by
  let F := region.read z metric.v + ∑ i : I, region.read z (diagSq i)
  have h : 4 ≤ avg F := by
    by_contra! he
    have hp : 0 < avg (F - (avg F) • (1:R)) := by
      apply avg_pos
      intro x
      rw [map_sub,map_smul,map_one,smul_eq_mul,mul_one]
      exact sub_pos.mpr (he.trans_le (pointwise_gap z x))
    rw [map_sub,map_smul,avg_one,smul_eq_mul,mul_one,sub_self] at hp
    exact lt_irrefl _ hp
  unfold F at h
  rw [map_add,map_sum] at h
  exact h

theorem gap_flat (f : R) :
    region.calculus.value (flat f) metric.v +
      ∑ i : I, region.calculus.value (flat f) (diagSq i) = 4 := by
  have hb : (g (flat f)).b = delta := by
    have e := (g (flat f)).inverse
    rwa [flat_q,act_delta] at e
  have hv : (g (flat f)).v = 1 := by
    apply eval_ext
    intro x
    change Real.sqrt (eval x (det (delta : Tensor R))) = eval x 1
    simp [det,delta]
  change avg (region.read (flat f) metric.v) +
    ∑ i : I, avg (region.read (flat f) (diagSq i)) = 4
  simp [read_sq,read_v,hv,hb,delta,avg_one]
  norm_num

#print axioms cofactor_product
#print axioms inverse_product
#print axioms pointwise_gap
#print axioms gap
#print axioms gap_flat
end ADM.Quantum.Forced
