import TorusStaticKin
import TorusLapsePoint

/-! # Quantitative coercivity for pointwise metric-trace-free tensors

An absolute row sum bound K on the inverse metric gives the constant
K⁻². The estimates do not require the divergence constraint. -/
noncomputable section
namespace ADM.Quantum.TorusStaticKin
open TorusSpace Wheeler Finset
open LatticeLift (kin)
open TorusLapse (Cap)
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 850000

private theorem quadratic_bound {α : Type} [Fintype α] (W : α → α → ℝ) (u : α → ℝ)
    (hs : ∀ i j, W i j = W j i) {K : ℝ} (hr : ∀ i, ∑ j, |W i j| ≤ K) :
    ∑ i, ∑ j, W i j * (u i * u j) ≤ K * ∑ i, (u i)^2 := by
  have e (i j : α) :
      W i j * (u i * u j) ≤ (|W i j| * (u i)^2 + |W j i| * (u j)^2)/2 := by
    rw [hs j i,← mul_add,mul_div_assoc]
    refine (le_abs_self _).trans ?_
    rw [abs_mul,abs_mul]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    nlinarith only [sq_nonneg (|u i| - |u j|),sq_abs (u i),sq_abs (u j)]
  refine (sum_le_sum fun i _ => sum_le_sum fun j _ => e i j).trans ?_
  simp only [← Finset.sum_div,sum_add_distrib]
  rw [sum_comm (f := fun i j => |W j i| * (u j)^2),add_self_div_two,Finset.mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (hr i) (sq_nonneg _)

theorem both_upper {J : Tensor R} (hs : Sym J) (B : Tensor R) (x : Point)
    {K : ℝ} (hr : ∀ i, ∑ j, |eval x (J i j)| ≤ K) :
    eval x (pair B (both J B)) ≤ K^2 * eval x (pair B B) := by
  let W (i j : I × I) := eval x (J i.1 j.1) * eval x (J i.2 j.2)
  let u (i : I × I) := eval x (B i.1 i.2)
  have hw (i j : I × I) : W i j = W j i := by
    dsimp only [W]
    rw [hs i.1 j.1,hs i.2 j.2]
  have hK : 0 ≤ K := (sum_nonneg fun _ _ => abs_nonneg _).trans (hr 0)
  have hrow (i : I × I) : ∑ j, |W i j| ≤ K^2 := by
    simp only [W,Fintype.sum_prod_type,abs_mul,← Finset.mul_sum,← Finset.sum_mul,sq]
    exact mul_le_mul (hr _) (hr _) (sum_nonneg fun _ _ => abs_nonneg _) hK
  have h := quadratic_bound W u hw hrow
  simp only [Fintype.sum_prod_type,W,u,sq] at h
  simp only [pair,both,map_sum,map_mul,Finset.mul_sum,sq]
  simp only [Finset.mul_sum] at h
  refine le_trans (le_of_eq ?_) h
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
    sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

/-- Complete the square against the inverse-metric double contraction. -/
theorem metric_lower (z : Q) (B : Tensor R) (x : Point) {K : ℝ}
    (hr : ∀ i, ∑ j, |eval x ((g z).b i j)| ≤ K) :
    eval x (pair B B) ≤ K^2 * eval x (pair B (both (g z).q B)) := by
  have h0 : 0 < eval x ((g z).b 0 0) :=
    ((sylvester_three _).mpr (inverse_positive z x)).2.1
  have hK : 0 < K := h0.trans_le ((le_abs_self _).trans
    ((single_le_sum (f := fun j => |eval x ((g z).b 0 j)|)
      (fun _ _ => abs_nonneg _) (mem_univ 0)).trans (hr 0)))
  let D := both (g z).b B
  let c := (K^2) • (1:R)
  let P := c • B - D
  have hD : both (g z).q D = B := both_cancel _ _ (g z).reverse B
  have e : pair P (both (g z).q P) =
      c^2 * pair B (both (g z).q B) - 2*c * pair B B + pair B D := by
    dsimp only [P]
    rw [both_sub,both_mul,hD,sub_pair,scale_pair,pair_sub,pair_sub,pair_mul,pair_mul,
      pair_both _ D B (g z).sq,hD,pair_comm D B]
    ring
  have hn := Chern.metric_norm_nonneg z P x
  have hu := both_upper (g z).sb B x hr
  have hc : eval x c = K^2 := by
    dsimp only [c]
    rw [map_smul,map_one,smul_eq_mul,mul_one]
  rw [e] at hn
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hK)
  simp only [map_add,map_sub,map_mul,map_pow,map_ofNat,D,hc] at hn
  linarith only [hn,hu]

theorem trace_free_coercive (z : Q) (B : Tensor R) (ht : pair (g z).q B = 0)
    {K : ℝ} (hr : ∀ x i, ∑ j, |eval x ((g z).b i j)| ≤ K) :
    avg (pair B B) ≤ K^2 * avg (kin (g z).q B B) := by
  rw [kin,ht,zero_mul,mul_zero,sub_zero,← smul_eq_mul,← map_smul]
  apply LatticeGauge.compare
  intro x
  rw [map_smul,smul_eq_mul]
  exact metric_lower z B x (hr x)

/-- The maximum absolute row sum at the origin suffices for a constant metric. -/
def rowNorm (J : Tensor R) : ℝ := univ.sup' univ_nonempty fun i => ∑ j, |eval 0 (J i j)|

theorem trace_free_static (z : Q) (hq : ∀ i j k, chart.d k ((g z).q i j) = 0)
    (B : Tensor R) (ht : pair (g z).q B = 0) :
    avg (pair B B) ≤ (rowNorm (g z).b)^2 * avg (kin (g z).q B B) := by
  apply trace_free_coercive z B ht
  intro x i
  have e (j : I) := constant_eval (inverse_constant z hq i j) x
  simp only [e]
  exact le_sup' (fun a => ∑ j, |eval 0 ((g z).b a j)|) (mem_univ i)

theorem trace_free_near (z : Q) (B : Tensor R) (ht : pair (g z).q B = 0)
    {n : ℝ} (hb : ∀ x, Cap x ((g z).b - delta) n) :
    avg (pair B B) ≤ (1 + 3*n)^2 * avg (kin (g z).q B B) := by
  apply trace_free_coercive z B ht
  intro x i
  calc
    _ ≤ ∑ j, (|eval x ((delta : Tensor R) i j)| + n) := by
      refine sum_le_sum fun j _ => ?_
      have e := hb x i j
      simp only [Pi.sub_apply,map_sub] at e
      have h := (abs_sub_abs_le_abs_sub _ _).trans e
      linarith only [h]
    _ = _ := by simp [delta,apply_ite,Finset.sum_add_distrib,I]

#print axioms both_upper
#print axioms metric_lower
#print axioms trace_free_coercive
#print axioms trace_free_static
#print axioms trace_free_near
end ADM.Quantum.TorusStaticKin
