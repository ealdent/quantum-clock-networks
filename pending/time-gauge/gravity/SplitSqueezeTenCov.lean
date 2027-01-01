import SplitSqueezeTenFrame

/-! # Exact covariance and norm of the kinetic creation vectors -/
noncomputable section
namespace ADM.Split.Squeeze
open SplitLimit SplitWick TorusSpace Finset Filter SplitADM Repeat FlatPair
open scoped BigOperators Topology InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 950000
set_option maxRecDepth 3000

variable {n : ℕ}
attribute [local irreducible] SplitADM.kinetic SplitADM.potential Moment.cell Moment.A


open Wave.Cube (siteScale)

private theorem symmetric (P : Chart n Slot) (u v : Repeat.State) :
    Grid.gram (P.wick (Fock n) u) v = Grid.gram u (P.wick (Fock n) v) := by
  rw [← Grid.gram_symm, Block.wick, Wave.gram_sum, Wave.gram_sum, map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [map_mul, Complex.conj_ofReal, Grid.gram_symm, Fock, W.system, Wave.Frame.wick_symmetric]

theorem kinetic_exact_gram (x y : Cell n) :
    Grid.gram ((expand n kinetic x).wick (Fock n) 1) ((expand n kinetic y).wick (Fock n) 1) =
      if x = y then (((count n / 2)^10 * Moment.V : ℝ) : ℂ) else 0 := by
  have hk (s : Cell n) : (expand n kinetic s).On (fun l => l.length = 10) :=
    (Peak.kinetic_support n s).mono fun _ h => h.1
  rw [symmetric, ← Module.End.mul_apply, unitFrame_rescale (hk x), unitFrame_rescale (hk y),
    smul_mul_assoc, mul_smul_comm, LinearMap.smul_apply, Grid.gram_smul_right,
    LinearMap.smul_apply, Grid.gram_smul_right, unitFrame_pair,
    Moment.site_covariance Moment.V Moment.V_spec]
  split
  · have ht : (siteScale (n+1) : ℂ)^2 = ((count n / 2 : ℝ) : ℂ) := by
      rw [← Complex.ofReal_pow, Wave.Cube.siteScale_sq, count]
    rw [← mul_assoc, ← pow_two, ← pow_mul, Nat.mul_comm, pow_mul, ht, Complex.ofReal_mul,
      Complex.ofReal_pow]
  rw [mul_zero, mul_zero]

theorem kinetic_sum_norm_sq (n : ℕ) :
    ‖Finite.embed (∑ x : Cell n, (expand n kinetic x).wick (Fock n) 1)‖^2 =
      count n * ((count n / 2)^10 * Moment.V) := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), map_sum, sum_inner]
  simp only [inner_sum, Finite.realizes.inner, kinetic_exact_gram, sum_ite_eq, mem_univ, ↓reduceIte,
    sum_const, card_univ, nsmul_eq_mul]
  rw [← Complex.ofReal_natCast, card_site, ← Complex.ofReal_mul]
  rfl

theorem band_ten_sum (n : ℕ) (r : ℝ) :
    ∑ x, (band n r 10 x).wick (Fock n) 1 =
      ((count n : ℂ)⁻¹ * (r : ℂ)^2) • ∑ x : Cell n, (expand n kinetic x).wick (Fock n) 1 := by
  simp only [band_ten, LinearMap.smul_apply, Finset.smul_sum]

theorem band_ten_norm_sq (n : ℕ) (r : ℝ) :
    ‖Finite.embed (∑ x, (band n r 10 x).wick (Fock n) 1)‖^2 =
      (r^2 * (count n)^4 * Real.sqrt (count n))^2 * (Moment.V / 2^10) := by
  have hc := count_pos n
  rw [band_ten_sum, map_smul, norm_smul, norm_mul, norm_inv, norm_pow,
    Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hc,
    sq_abs, mul_pow, kinetic_sum_norm_sq, mul_pow _ (Real.sqrt _), Real.sq_sqrt hc.le]
  field_simp

#print axioms kinetic_exact_gram
#print axioms kinetic_sum_norm_sq
#print axioms band_ten_sum
#print axioms band_ten_norm_sq

end ADM.Split.Squeeze
