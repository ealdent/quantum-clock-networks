import ModularTime.AreaFreeAttain
import ModularTime.AreaClockChainRule

/-! Use the sharp free endpoint bound on a single path, at any point.
Reflection is proved for Lebesgue primitives. -/
noncomputable section
namespace ModularTime.Gowdy.Window
open Real Set MeasureTheory
set_option maxHeartbeats 1200000
variable {x k : ℝ} {F f : ℝ → ℝ}

theorem reverse_int (hi : IntegrableOn f (Ioc 0 1)) :
    IntegrableOn (fun t => f (1-t)) (Ioc (0:ℝ) 1) := by
  have h := ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr hi).comp_sub_left 1
  simp only [sub_zero,sub_self] at h
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp h.symm

theorem Primitive.reverse (h : Primitive 1 F f) :
    Primitive 1 (fun t => F (1-t)) (fun t => -f (1-t)) := by
  refine ⟨(reverse_int h.1).neg, fun t ht => ?_⟩
  rw [← intervalIntegral.integral_of_le ht.1,intervalIntegral.integral_neg,
    intervalIntegral.integral_comp_sub_left,sub_zero,intervalIntegral.integral_of_le
      (show 1-t ≤ 1 by linarith only [ht.1])]
  rw [h.difference (sub_nonneg.mpr ht.2) le_rfl (by linarith only [ht.1])]
  simp only [neg_sub, sub_zero]

theorem split_mass (hx : x ∈ Icc (0:ℝ) 1) (hi : IntegrableOn (fun t => f t^2) (Ioc 0 1)) :
    mass x f + mass (1-x) (fun t => f (1-t)) = mass 1 f := by
  have h1 := hi.mono_set (Ioc_subset_Ioc le_rfl hx.2)
  have h2 := hi.mono_set (Ioc_subset_Ioc hx.1 le_rfl)
  unfold mass
  rw [← intervalIntegral.integral_of_le hx.1,← intervalIntegral.integral_of_le
    (sub_nonneg.mpr hx.2),← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_comp_sub_left (fun t => f t^2),sub_sub_cancel,sub_zero]
  exact intervalIntegral.integral_add_adjacent_intervals
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hx.1).mpr h1)
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hx.2).mpr h2)

theorem free_single (hk : 0 ≤ k) (hx : x ∈ Icc (0:ℝ) 1) (h : Primitive 1 F f)
    (hi : IntegrableOn (fun t => f t^2) (Ioc 0 1)) :
    freeSlope k 1*F x^2 ≤ mass 1 f + k^2*mass 1 F := by
  have hh : 1-x ∈ Icc (0:ℝ) 1 := ⟨by linarith only [hx.2],by linarith only [hx.1]⟩
  have hy : IntegrableOn (fun t => (-f (1-t))^2) (Ioc 0 1) := by
    simp_rw [neg_sq]
    exact reverse_int (f:=fun u => f u ^ 2) hi
  have hg : IntegrableOn (fun t => F t^2) (Ioc 0 1) :=
    ((h.continuous zero_le_one).pow 2).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hl := free_window hk hx (h.sub hx) (h.reverse.sub hh)
    (by simp only [sub_sub_cancel]) (hi.mono_set (Ioc_subset_Ioc le_rfl hx.2))
    (hy.mono_set (Ioc_subset_Ioc le_rfl hh.2))
  have he : mass (1-x) (fun t => -f (1-t)) = mass (1-x) (fun t => f (1-t)) := by
    simp only [mass,neg_sq]
  rw [he,split_mass hx hi,split_mass hx hg] at hl
  exact hl

end ModularTime.Gowdy.Window
