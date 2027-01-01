import KernelTraceEnergy

/-! # Uniform estimate for the point-split kinetic term

The kinetic tensor enters through its full matrix of spatial L² norms.
Translation of that matrix costs nothing, even at arbitrarily large
separation.
-/
noncomputable section
namespace ADM.Quantum.KernelTrace
open TorusSpace TorusSpace.KernelTrace Wheeler
open scoped ContDiff
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 190000

theorem sum_bound {ι : Type} [Fintype ι] (f a b : ι → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (h : ∀ i, f i ^ 2 ≤ a i * b i) :
    (∑ i, f i)^2 ≤ (∑ i, a i) * ∑ i, b i := by
  have hp : 0 ≤ ∑ i, a i := Finset.sum_nonneg (fun i _ => ha i)
  have hq : 0 ≤ ∑ i, b i := Finset.sum_nonneg (fun i _ => hb i)
  have e : |∑ i, f i| ≤ Real.sqrt ((∑ i, a i) * ∑ i, b i) := by
    rw [Real.sqrt_mul hp]
    refine (Finset.abs_sum_le_sum_abs f _).trans
      (le_trans ?_ (Real.sum_sqrt_mul_sqrt_le _ ha hb))
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← Real.sqrt_mul (ha i),← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (h i)
  have k := pow_le_pow_left₀ (abs_nonneg _) e 2
  rwa [sq_abs,Real.sq_sqrt (mul_nonneg hp hq)] at k

variable (N : R) (z : Q) (p : Poly L) (d : Point) (i j : J)

/-- The restriction of a regular kernel to the graph y=x+d. -/
def slice : R :=
  ⟨fun x => region.mixedKernel z p x i (x+d) j,
    (region.kernel_smooth z p i j).comp
      (contDiff_id.prodMk (contDiff_id.add contDiff_const)), by
    intro k x
    dsimp only [Region.mixedKernel]
    have hr : region.mixedRow z p (x + (2 * Real.pi) • axis k) i =
        region.mixedRow z p x i := region.row_periodic z p i k x
    rw [hr, add_right_comm x _ d]
    exact periodic _ k (x+d)⟩

theorem slice_eval (x : Point) :
    eval x (slice z p d i j) = eval (x+d) (region.mixedRow z p x i j) := rfl

theorem slice_bound :
    avg ((slice z p d i j)^2) ≤ traceConstant * avg (rowMass p i j z) := by
  rw [← smul_eq_mul, ← map_smul]
  apply mean_mono
  intro x
  rw [map_pow,slice_eval,map_smul,smul_eq_mul,rowMass_eval]
  exact point_bound _ _

theorem coeff_bound :
    avg (translate d (coeff N z i j) * slice z p d i j)^2 ≤
      avg ((coeff N z i j)^2) * (traceConstant * avg (rowMass p i j z)) := by
  refine (cauchy _ _).trans ?_
  have e : (translate d (coeff N z i j))^2 = translate d ((coeff N z i j)^2) := by
    rw [sq,sq,translate_mul]
  rw [e,avg_translate]
  exact mul_le_mul_of_nonneg_left (slice_bound z p d i j) (avg_sq_nonneg _)

theorem density :
    region.splitField z (kernel N) p d i =
      ∑ j : J, translate d (coeff N z i j) * slice z p d i j := by
  apply eval_ext
  intro x
  rw [split_density,map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul,eval_translate,slice_eval]
  rfl

theorem density_bound :
    avg (region.splitField z (kernel N) p d i)^2 ≤
      (∑ j, avg ((coeff N z i j)^2)) * ∑ j, traceConstant * avg (rowMass p i j z) := by
  rw [density,map_sum]
  exact sum_bound _ _ _ (fun _ => avg_sq_nonneg _)
    (fun j => mul_nonneg traceConstant_pos.le
      (mean_nonneg _ fun x => by rw [rowMass_eval]; exact mass_nonneg _))
    (coeff_bound N z p d i)

theorem kinetic_bound :
    region.splitKinetic z (kernel N) p d ^ 2 ≤ traceConstant * coeffSize N z * size z p := by
  have e := sum_bound
    (fun i => avg (region.splitField z (kernel N) p d i))
    (fun i => ∑ j, avg ((coeff N z i j)^2))
    (fun i => ∑ j, traceConstant * avg (rowMass p i j z))
    (fun _ => Finset.sum_nonneg fun _ _ => avg_sq_nonneg _)
    (fun _ => Finset.sum_nonneg fun _ _ => mul_nonneg traceConstant_pos.le
      (mean_nonneg _ fun x => by rw [rowMass_eval]; exact mass_nonneg _))
    (density_bound N z p d)
  rw [mul_comm traceConstant, mul_assoc]
  simpa only [Region.splitKinetic,coeffSize,size,Finset.mul_sum] using e

#print axioms slice_bound
#print axioms kinetic_bound
end ADM.Quantum.KernelTrace
