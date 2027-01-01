import WeightHalfSymbol
import HJModes

/-! # The principal contraction of a single volume-gradient test -/
noncomputable section
namespace ADM.Quantum.NormalField
open TorusSpace Wheeler HJ Weight
open scoped InnerProductSpace
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048

def Γ (a b : L) : L := (normal (Interaction.const 0) 0 1).N a b

theorem gamma_at (z : Q) (a b : L) :
    region.calculus.value z (Γ a b) =
      avg (region.velocity z a ((kernel 1).A z (region.mom z b))) := by
  rw [Γ,((normal (Interaction.const 0) 0 1).sym z).on_atom,region.euler]
  rfl

/-- The half-density has a constant kinetic coefficient without freezing the metric. -/
theorem half_speed (z : Q) (f : R) :
    region.velocity z halfDensity ((kernel 1).A z (region.mom z (smearedHalf f))) =
      (-3/32:ℝ) • f := by
  let u := region.velocity z halfDensity ((kernel 1).A z (region.mom z (smearedHalf f)))
  have e (h : R) : avg (h * u) = avg (h * ((-3/32:ℝ) • f)) := by
    have a : region.calculus.value z (Γ (smearedHalf h) (smearedHalf f)) =
        (-3/32:ℝ) * avg (1*h*f) := smearedHalf_gamma 1 h f z
    rw [gamma_at] at a
    rw [show smearedHalf h = region.constant h * halfDensity from rfl,Region.velocity_mul,
      Region.velocity_const,zero_mul,zero_add,Region.read_const,one_mul] at a
    rw [mul_smul_comm,map_smul,smul_eq_mul]
    exact a
  apply sub_eq_zero.mp
  change u - _ = 0
  apply avg_square
  rw [mul_sub,map_sub,e,sub_self]

/-- A coordinate test, not a proposed additional term in the Hamiltonian. -/
def gradientTest (a : L) : L := ∑ i, region.space.d i a * region.space.d i a

theorem gradient_speed (a : L) (z : Q) (v : Fields J) (f : R) (c : ℝ)
    (h : region.velocity z a v = c • f) :
    region.velocity z (gradientTest a) v =
      (2*c) • dot (grad chart (region.read z a)) (grad chart f) := by
  simp only [gradientTest,velocity_sum,Region.velocity_mul,Region.velocity_space,h,
    Region.read_space,Derivation.map_smul,dot,grad,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [smul_mul_assoc,mul_smul_comm,mul_comm (chart.d i f),two_mul,add_smul]

theorem half_gradient (n : ℕ) (z : Q) :
    region.calculus.value z (Γ (gradientTest halfDensity) (smearedHalf (mode n))) =
      (-3/16 * (n:ℝ)^2) * region.calculus.value z (smearedHalf (mode n)) := by
  rw [gamma_at,gradient_speed _ _ _ _ _ (half_speed z _),map_smul,smul_eq_mul,mode_energy]
  change _ = _ * avg (region.read z (region.constant (mode n) * halfDensity))
  rw [map_mul (region.read z),Region.read_const]
  ring

theorem half_flat (f h : R) (z : Q) :
    region.calculus.value z (Γ (smearedHalf f) (smearedHalf h)) =
      (-3/32:ℝ) * avg (f*h) := by
  simpa only [one_mul] using smearedHalf_gamma 1 f h z

#print axioms gamma_at
#print axioms half_speed
#print axioms gradient_speed
#print axioms half_gradient
#print axioms half_flat
end ADM.Quantum.NormalField
