import GowdyUVRadii
import HJSupport

/-!
# Stability and support of the infinite observation

A full-measure set works for all square-summable additive errors.
The errors can depend on the realization. In contrast, the observed
sequences themselves almost surely have infinite square sum.
-/

noncomputable section
namespace ADM.Gowdy.UV
open Real MeasureTheory Filter Finset ADM.Quantum.HJ
open scoped Topology
set_option maxHeartbeats 850000

def cross (x e : Tower) (N : ℕ) :=
  (∑ n ∈ range N, freq n * x n * e n) / (N : ℝ)

theorem cross_bound (x e : Tower) (N : ℕ) :
    cross x e N ^ 2 ≤ Sample.statistic x N * Sample.statistic e N := by
  unfold cross Sample.statistic
  rw [div_pow,div_mul_div_comm,← sq]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  exact sum_sq_le_sum_mul_sum_of_sq_eq_mul _ (fun i _ => by positivity) (fun i _ => by positivity)
    (fun i _ => by unfold freq; ring)

theorem statistic_add (x e : Tower) (N : ℕ) :
    Sample.statistic (x + e) N =
      Sample.statistic x N + Sample.statistic e N + 2 * cross x e N := by
  have h (i : ℕ) : ((i:ℝ)+1) * ((x + e) i) ^ 2 =
      ((i:ℝ)+1)*x i ^ 2 + ((i:ℝ)+1)*e i ^ 2 + 2*(freq i*x i*e i) := by
    rw [Pi.add_apply, freq]
    ring
  simp only [Sample.statistic,h,cross,sum_add_distrib,← mul_sum]
  ring

theorem stable_limit {x e : Tower} {L : ℝ} (hx : Tendsto (Sample.statistic x) atTop (𝓝 L))
    (he : Tendsto (Sample.statistic e) atTop (𝓝 0)) :
    Tendsto (Sample.statistic (x+e)) atTop (𝓝 L) := by
  have h := hx.mul he
  rw [mul_zero] at h
  have d := (squeeze_zero (fun n => sq_nonneg (cross x e n)) (cross_bound x e) h).sqrt
  simp only [Real.sqrt_sq_eq_abs, Real.sqrt_zero] at d
  have k := (tendsto_zero_iff_abs_tendsto_zero (cross x e)).mpr d
  have r := (hx.add he).add (k.const_mul 2)
  rw [add_zero,mul_zero,add_zero] at r
  exact r.congr' (Eventually.of_forall fun n => (statistic_add x e n).symm)

private theorem radii_error (z e : Paired) (n : ℕ) :
    (radii (z+e) n - radii z n) ^ 2 ≤ e.1 n ^ 2 + e.2 n ^ 2 := by
  let a : ℂ := ⟨z.1 n,z.2 n⟩
  let b : ℂ := ⟨e.1 n,e.2 n⟩
  have h := abs_norm_sub_norm_le (a+b) a
  rw [add_sub_cancel_left] at h
  have d := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs, Complex.sq_norm, Complex.norm_def, Complex.norm_def] at d
  simpa only [radii,a,b,Complex.normSq_apply,Complex.add_re,Complex.add_im,Prod.fst_add,
    Prod.snd_add, Pi.add_apply, sq] using d

variable {s t : ℝ}

theorem robust_pair_reading (hs : 0 < s) (ht : 0 < t) :
    ∀ᵐ z ∂bothQ s t, ∀ (θ : Tower) (e : Paired), Summable (fun n => e.1 n ^ 2 + e.2 n ^ 2) →
      pairReading (turn θ z + e) = t := by
  filter_upwards [radial_limit hs ht] with z hz
  intro θ e he
  have h : Summable (fun n => ((radii (turn θ z + e) - radii (turn θ z)) n) ^ 2) :=
    Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (radii_error (turn θ z) e) he
  rw [radii_invariant] at h
  have d := stable_limit hz (Sample.square_limit h)
  rw [add_sub_cancel] at d
  rw [pairReading,readRadii,Sample.estimate_eq (L := 1/t) d,one_div_one_div]

theorem rough_q (hs : 0 < s) (ht : 0 < t) :
    ∀ᵐ x ∂qLaw s t, ¬ Summable (fun n => x n ^ 2) := by
  filter_upwards [Sample.recover (q_power_limit hs ht)] with x hx
  intro h
  exact (by positivity : 0 < 1/(2*t)).ne' (tendsto_nhds_unique hx (Sample.square_limit h))

theorem rough_y (hs : 0 < s) (ht : 0 < t) :
    ∀ᵐ x ∂yLaw s t, ¬ Summable (fun n => x n ^ 2) := by
  have he : Tendsto (fun n : ℕ => ((n:ℝ)+1) * sigmaY s t n ^ 2) atTop (𝓝 (1/2)) := by
    refine ((position_limit hs ht).div_const 2).congr' (Eventually.of_forall fun n => ?_)
    change (scaled (freq n) s t).position / 2 = freq n * sigmaY s t n ^ 2
    have hk := freq_pos n
    rw [sigmaY_sq]
    field_simp
  filter_upwards [Sample.recover he] with x hx
  intro h
  exact (by norm_num : (1:ℝ)/2 ≠ 0) (tendsto_nhds_unique hx (Sample.square_limit h))

#print axioms cross_bound
#print axioms statistic_add
#print axioms stable_limit
#print axioms robust_pair_reading
#print axioms rough_q
#print axioms rough_y

end ADM.Gowdy.UV
