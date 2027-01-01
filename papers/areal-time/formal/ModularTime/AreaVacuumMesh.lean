import ModularTime.AreaVacuumInformation

/-! Quantized frequencies extend over an increasing number of modes.
The limit keeps the full dependence on frequency times area. -/
noncomputable section
namespace ModularTime.Gowdy.VacuumReadout
open Real Set MeasureTheory Filter Topology
set_option maxHeartbeats 1100000

theorem major {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    ‖info y‖ ≤ 1/(1+x^2) := by
  unfold info
  rw [norm_eq_abs,abs_of_nonneg (by positivity)]
  have hi : 1/(2+(2*y)^2) ≤ 1/(1+x^2) :=
    one_div_le_one_div_of_le (by positivity)
      (by nlinarith [pow_le_pow_left₀ hx.le hxy 2])
  apply le_trans _ hi
  field_simp
  nlinarith [sq_nonneg (2*y)]

theorem info_continuous : Continuous info := by
  unfold info
  exact Continuous.div (by fun_prop) (by fun_prop) (fun _ => by positivity)

theorem envelope : Early.Envelope info (fun x => 1/(1+x^2)) where
  meas := info_continuous.measurable
  cont := fun x _ => info_continuous.continuousAt
  int := integrableOn_Ioi_deriv_of_nonneg' (a:=(0:ℝ)) (fun x _ => hasDerivAt_arctan x)
    (fun _ _ => by positivity) (tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds)
  bound := fun _ _ hx hxy => major hx hxy

theorem vacuum_mesh {t : ℕ → ℝ} {N : ℕ → ℕ}
    (hp : ∀ k, 0 < t k) (ht : Tendsto t atTop (𝓝 0))
    (hn : Tendsto (fun k => (N k:ℝ)*t k) atTop atTop) :
    Tendsto (fun k => t k * ∑ j ∈ Finset.range (N k),
      info ((↑j+1)*t k)) atTop (𝓝 rate) := by
  rw [← integral.2]
  exact Early.mesh_full envelope hp ht hn

end ModularTime.Gowdy.VacuumReadout
