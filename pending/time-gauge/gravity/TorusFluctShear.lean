import TorusFluctShearSharp

/-! # Uniform oscillator expansion of a single shear of the exact clock generator -/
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

theorem power_four {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h4 : y ≤ 4) :
    x^y ≤ 1+x^4 := by
  rcases le_total x 1 with h|h
  · exact (Real.rpow_le_one hx h hy).trans (le_add_of_nonneg_right (by positivity))
  apply le_trans _ (le_add_of_nonneg_left zero_le_one)
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le h (by simpa using h4)

theorem price_four {x : ℝ} (hx : 0 ≤ x) (hm : 0 ≤ m) (hE : 0 ≤ E) (hC : 0 ≤ C) :
    C * ((m*x)^((9:ℝ)/4) + m*x * E^((5:ℝ)/8)) ≤
       (1+x^4) * (C * (m ^ ((9:ℝ)/4) + m * E ^ ((5:ℝ)/8))) := by
  have h := power_four hx (by norm_num : (0:ℝ) ≤ 9/4) (by norm_num)
  have h₁ : x ≤ 1+x^4 := by simpa using power_four hx zero_le_one (by norm_num)
  rw [Real.mul_rpow hm hx,mul_left_comm (1+x^4),mul_add (1+x^4),mul_comm (1+x^4),
    mul_assoc m x,mul_left_comm m x]
  gcongr

theorem shear_expansion (w : Window u a) (ρ : TorusQuantum.Width) (j : Fin 5) :
    ∃ C ≥ (0:ℝ), ∀ β : ScaleTT.Frame, β.unit ≤ 1 → ∀ t : ℝ, |t| ≤ a → ∀ z : Labels,
      let m := β.unit
      let i : AllMode := .inl j
      let K := (clockK β ρ w t).value
      |K z - K (erase j z) -
        (m^2 * ((-4/c) * exp (-(3*(s+t))) * ρ.val^2)) * (2*(z i).im^2)| ≤
          (1+‖z i‖^4) * (C * (m ^ ((9:ℝ)/4) + m * spectator β ρ w j t z ^ ((5:ℝ)/8))) := by
  obtain ⟨C,hC,h⟩ := shear_precise w ρ
  exact ⟨C,hC,fun β _ t ht z => (h β j t ht z).trans
    (price_four (norm_nonneg _) β.positive.le (spectator_nonnegative β ρ w j t z) hC)⟩

#print axioms power_four
#print axioms price_four
#print axioms shear_expansion

end ADM.Quantum.Osgood.Noise
