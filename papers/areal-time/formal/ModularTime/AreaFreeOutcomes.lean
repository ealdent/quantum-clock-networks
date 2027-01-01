import ModularTime.AreaFreeIntegrated

/-! Integrate the sharp bound directly for real outcome amplitudes.
The velocities are square integrable and tangent to the unit sphere
almost everywhere. -/
noncomputable section
namespace ModularTime.Gowdy.Window
open Real Set MeasureTheory Filter
set_option maxHeartbeats 1900000
variable {ι : Type*} [Fintype ι] {B a T r : ℝ} {F v : ℝ → ι → ℝ}

theorem moment_path (ht : 0 ≤ T) (g : ι → ℝ)
    (hf : ∀ i, Primitive T (fun x => F x i) (fun x => v x i)) :
    Primitive T (fun x => moment g (F x)) (fun x => 2*change g (F x) (v x)) := by
  have h (i : ι) := (hf i).square ht
  have he : (fun x => 2*change g (F x) (v x)) =
      (fun x => ∑ i, g i*(2*F x i*v x i)) := by
    ext x
    unfold change
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [he]
  refine ⟨integrable_finset_sum Finset.univ (f:=fun i x => g i*(2*F x i*v x i))
    (fun i _ => (h i).1.const_mul _),?_⟩
  intro x hx
  rw [integral_finset_sum Finset.univ (f:=fun i y => g i*(2*F y i*v y i))
    (fun i _ => ((h i).sub hx).1.const_mul _)]
  unfold moment
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_const_mul,(h i).2 x hx,mul_sub]

theorem outcome_limit (ht : 0 ≤ T) (hr : 0 < r)
    (hb : 0 ≤ B) (ha : a ∈ Icc (0:ℝ) 1) {z : ι → ℝ} (hz : ∀ i, z i ∈ Icc (0:ℝ) 1)
    (hf : ∀ i, Primitive T (fun x => F x i) (fun x => v x i))
    (hv : ∀ i, IntegrableOn (fun x => v x i^2) (Ioc 0 T))
    (hn : ∀ x ∈ Icc 0 T, ∑ i, F x i^2 = 1)
    (hd : ∀ᵐ x ∂volume.restrict (Ioc 0 T), ∑ i, F x i*v x i = 0)
    (hm : ∀ x ∈ Icc 0 T, moment (fun i => reading B a (z i)) (F x) ≤ 1/2) :
    let m := fun x => moment (fun i => reading B a (z i)) (F x)
    2*|action (1/(1+B)^a) (m T)-action (1/(1+B)^a) (m 0)| ≤
      r*(∫ x in Ioc 0 T, moment (fun i => z i^2) (F x))+
      (1/r)*(∫ x in Ioc 0 T, moment (fun i => meterWeight B a (z i)) (v x)) := by
  intro m
  have h0 (x : ℝ) : 0 ≤ m x :=
    Finset.sum_nonneg (fun i _ => mul_nonneg
      ((sq_nonneg _).trans (reading_range hb ha (hz i)).1) (sq_nonneg _))
  have hi (i : ι) : IntegrableOn (fun x => F x i^2) (Ioc 0 T) :=
    (((hf i).continuous ht).pow 2).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  apply integrated (Real.one_le_rpow (by linarith only [hb]) ha.1) ht hr
    (moment_path ht (fun i => reading B a (z i)) hf) (fun x hx => ⟨h0 x,hm x hx⟩)
  · exact integrable_finset_sum Finset.univ (f:=fun i x => z i^2*F x i^2)
      (fun i _ => (hi i).const_mul _)
  · exact integrable_finset_sum Finset.univ (f:=fun i x => meterWeight B a (z i)*v x i^2)
      (fun i _ => (hv i).const_mul _)
  filter_upwards [hd,ae_restrict_mem (μ:=volume) measurableSet_Ioc] with x h1 h2
  have hx := Ioc_subset_Icc_self h2
  refine ⟨?_,?_,speed_limit hb ha hz (hn x hx) h1 (hm x hx)⟩
  · exact Finset.sum_nonneg (fun _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))
  exact Finset.sum_nonneg (fun i _ => mul_nonneg (meter_bounds hb ha (hz i)).1.le (sq_nonneg _))

end ModularTime.Gowdy.Window
