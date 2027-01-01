import TorusFluctShearDirection

/-! # An actual finite shear increment with a uniform nonlinear remainder -/
noncomputable section
namespace ADM.Quantum.Osgood.Noise
open Filter Set MeasureTheory
open scoped Topology Uniformity ContDiff
open Real (exp)
open AntiWick.Infinite (AllMode)
open AntiWick.Infinite.Packet (Labels)
open TorusAtlas (Atlas Ball Coord shearUnit weaken weakCoord)
open TorusAtlas.Clip (Slots slots Window domain domain_iff data rawQ rawP single)
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1100000
variable {a s c r t m B C E : ℝ} {u : Atlas s c} {w : Window u a}
  {d d₀ : ChartState} {j : Fin 5} {z : Labels}
  {β : ScaleTT.Frame} {ρ : TorusQuantum.Width}

theorem increment (w : Window u a) :
    ∃ B ≥ (0:ℝ), ∀ j : Fin 5, ∀ d ∈ domain s a,
      |(-4/c) * u.H d - (-4/c) * u.H (freeze j d) -
          speedFactor c d.1 / 2 * (d.2.2.1 j)^2| ≤
        B * sizeTT d ^ ((5:ℝ)/4) * amplitude j d := by
  obtain ⟨B,hB,h⟩ := rapid_remainder w 0
  refine ⟨B,hB,fun j d hd => ?_⟩
  obtain ⟨t,ht,hv⟩ := exists_hasDerivAt_eq_slope
    (difference u j d) (fun t => vacuumRemainder u (line j d t) (direction j d))
    zero_lt_one (fun t ht => (difference_deriv w j hd ht).continuousAt.continuousWithinAt)
    (fun t ht => difference_deriv w j hd (Ioo_subset_Icc_self ht))
  have ht' := Ioo_subset_Icc_self ht
  simp only [difference,line_one,line_zero,one_pow,zero_pow (by decide : 2 ≠ 0),
    mul_one,mul_zero,sub_zero,div_one] at hv
  rw [sub_right_comm,hv.symm]
  refine (direction_bound _ _ _).trans (mul_le_mul_of_nonneg_right ?_ (amplitude_nonneg _ _))
  have he := h _ (line_mem j hd ht') (.inl j)
  rw [Nat.mul_zero,pow_zero,div_one] at he
  exact he.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (sizeTT_nonneg _) (line_size j d ht') (by norm_num)) hB)

#print axioms increment

end ADM.Quantum.Osgood.Noise
