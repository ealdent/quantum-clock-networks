import TorusFluctTrial

/-! # From canonical gradients to Wirtinger derivatives with the Planck factor explicit -/
noncomputable section
namespace ADM.Quantum.Osgood.Noise
open Filter Set
open LatticeCharge (Site idx)
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open AntiWick (Fock)
open AntiWick.Infinite (AllMode neutral embed law vacuum)
open AntiWick.Infinite.Packet (Labels)
open TorusAtlas (Atlas Coord cutoff weaken)
open TorusAtlas.Clip (Window data data_mem domain compactSet mem_compactSet cutoff_mem rawQ rawP)
open TorusQuantum (Mode)
open Real (exp)
variable {s c a r t J B m : ℝ} {u : Atlas s c} {w : Window u a}
  {β : ScaleTT.Frame} {ρ : TorusQuantum.Width} {S : Finset Site} {e : ChartState → ℝ}

variable {F : Probe (Mode S)}

theorem wirtinger (hq : BddTwo F) (i : Mode S) (v : Mode S → ℂ) {x y : ℝ}
    (hx : quadrature 1 F i 1 v = x / Real.sqrt 2)
    (hy : quadrature 1 F i Complex.I v = y / Real.sqrt 2) :
    (hq.symbol.grad i).val v = ((x:ℂ) - Complex.I * y) / 2 := by
  have hh := canonical_first (show (0:ℝ) < 1 by norm_num) hq.symbol i v
  change _ = _ * ((quadrature 1 F i 1 v : ℂ) - Complex.I * quadrature 1 F i Complex.I v) at hh
  rw [hh,hx,hy,mul_one,Complex.ofReal_div,Complex.ofReal_div]
  have hp : (Real.sqrt 2:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  field_simp

theorem abs_gradient {x y : ℝ} (hx : |x| ≤ B) (hy : |y| ≤ B) :
    ‖((x:ℂ) - Complex.I * y) / 2‖ ≤ B := by
  rw [norm_div,Complex.norm_ofNat]
  have h := norm_sub_le (x:ℂ) (Complex.I * y)
  rw [norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs] at h
  linarith

theorem Realizes.bound (h : Realizes β ρ w S t e F) (ht : |t| ≤ a) (he : SmoothOn s a e)
    (hw : ∀ i, β.width i = 1) (hj : ClipBound a J) (z : Labels) (i : Mode S) :
    ‖(h.bdd.symbol.grad i).val (z ∘ embed S)‖ ≤ (axisFactor ρ * J) *
      magBand (energyJet e (weaken (slicePoint β ρ w S t z))) (band (embed S i)) := by
  rw [wirtinger h.bdd i _ (h.quad ht he z i 1) (h.quad ht he z i Complex.I)]
  exact abs_gradient (raw hw hj ρ z (embed S i) _).1 (raw hw hj ρ z (embed S i) _).2

theorem Realizes.squared (h : Realizes β ρ w S t e F) (ht : |t| ≤ a) (he : SmoothOn s a e)
    (hw : ∀ i, β.width i = 1) (hj : ClipBound a J) (z : Labels) (i : Mode S) :
    ‖((h.bdd.dilate β.positive.le).symbol.grad i).val (z ∘ embed S)‖^2 ≤
      (β.hbar * (axisFactor ρ * J)^2) *
        magBand (energyJet e (weaken (slicePoint β ρ w S t (β.unit • z)))) (band (embed S i)) ^ 2 := by
  rw [grad_units h.bdd β.positive.le,norm_mul,Complex.norm_real,Real.norm_of_nonneg β.positive.le,
    mul_pow,mul_assoc,ScaleTT.Frame.hbar,← mul_pow (axisFactor ρ * J)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
    (h.bound ht he hw hj (β.unit • z) i) 2) (sq_nonneg _)

#print axioms wirtinger
#print axioms abs_gradient
#print axioms Realizes.bound
#print axioms Realizes.squared

end ADM.Quantum.Osgood.Noise
