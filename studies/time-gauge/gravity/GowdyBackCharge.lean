import GowdyBackMode

/-! # Reconstruction on the circle and the integrated quantum energy -/
noncomputable section
namespace ADM.Gowdy.Back
open MeasureTheory Set Filter
open scoped Interval Topology ContDiff
set_option maxHeartbeats 1000000
variable {ι A : Type*} [Fintype ι] [Ring A] [Algebra ℝ A]

namespace Frame
variable (B : Frame ι) (q p : ι → A)

def translation : A :=
  ((1:ℝ)/2) • ((∑ i, p i * B.rotate q i) + ∑ i, B.rotate q i * p i)

def energyAt (t : ℝ) : A :=
  (t/2) • ((∑ i, B.velocity q p t i * B.velocity q p t i) +
    ∑ i, B.rotate (B.position q p t) i * B.rotate (B.position q p t) i)

theorem jump_eq : (B.packet q p).gamma (1,period) = B.translation q p := by
  apply separate
  intro L
  rw [← (B.packet q p).jump_integral L zero_lt_one]
  simp only [Packet.spatial,packet_vel _ _ _ zero_lt_one,packet_grad,velocity_one,position_one]
  exact B.sum_integral L _ _ _ _ _

theorem jump {t : ℝ} (ht : 0 < t) (x : ℝ) :
    (B.packet q p).gamma (t,x+period) - (B.packet q p).gamma (t,x) = B.translation q p :=
  ((B.packet q p).gamma_jump ht x).trans (B.jump_eq q p)

theorem momentum_integral (L : A →ₗ[ℝ] ℝ) {t : ℝ} (ht : 0 < t) :
    (∫ x in (0:ℝ)..period, L ((B.packet q p).spatial (t,x))) = L (B.translation q p) :=
  ((B.packet q p).jump_integral L ht).trans (congrArg L (B.jump_eq q p))

theorem energy_integral (L : A →ₗ[ℝ] ℝ) {t : ℝ} (ht : 0 < t) :
    (∫ x in (0:ℝ)..period, L ((B.packet q p).rate (t,x))) = L (B.energyAt q p t) := by
  simp only [Packet.rate,packet_vel _ _ _ ht,packet_grad]
  exact B.sum_integral L _ _ _ _ _

theorem mean_energy (L : A →ₗ[ℝ] ℝ) {t : ℝ} (ht : 0 < t) :
    L ((B.packet q p).meanChange t) =
      period⁻¹ * ∫ u in (1:ℝ)..t, L (B.energyAt q p u) := by
  rw [(B.packet q p).mean_rate L ht]
  congr 1
  exact intervalIntegral.integral_congr fun u hu => B.energy_integral q p L (time_pos zero_lt_one ht hu)

section Vector
variable {V : Type*} [AddCommGroup V] [Module ℂ V]
  (Q P : ι → Module.End ℂ V)

theorem periodic_iff {t : ℝ} (ht : 0 < t) (ψ : V) :
    Function.Periodic (fun x => (B.packet Q P).gamma (t,x) ψ) period ↔
      B.translation Q P ψ = 0 := by
  have e (x : ℝ) := congrArg (fun a : Module.End ℂ V => a ψ) (B.jump Q P ht x)
  simp only [LinearMap.sub_apply] at e
  constructor
  · intro h
    rw [← e 0,sub_eq_zero]
    exact h 0
  · intro h x
    exact sub_eq_zero.mp ((e x).trans h)

end Vector
#print axioms jump
#print axioms momentum_integral
#print axioms energy_integral
#print axioms mean_energy
#print axioms periodic_iff
end Frame
end ADM.Gowdy.Back
