import GowdyBackFourier
import Mathlib.Tactic.Module

/-! # Arbitrary operator data on each canonical mode

We evolve the initial q and p by the real fundamental matrix.
The ordered products in the primitive are formed after this evolution.
-/
noncomputable section
namespace ADM.Gowdy.Back
open MeasureTheory Set Filter
open scoped Interval Topology ContDiff
set_option maxHeartbeats 1000000
variable {ι A : Type*} [Fintype ι] [Ring A] [Algebra ℝ A]

def component {n : ℕ} (m : Mode (n:ℝ)) (θ : ℝ) : Wave where
  field := m.phi 0 0 θ
  smooth := fun z hz =>
    ((m.phi_smooth 0 0 θ z hz).of_le (WithTop.coe_le_coe.mpr le_top)).contDiffWithinAt
  solves := fun p hp => m.phi_wave 0 0 θ hp p.2
  periodic := fun t _ x => m.phi_periodic 0 0 θ t x

namespace Frame
variable (B : Frame ι) (q p : ι → A)

def packet : Packet (ι × Bool) A where
  u j := component (n := B.freq j.1)
    (if j.2 then mode (B.freq j.1) 0 1 else mode (B.freq j.1) 1 0) (B.phase j.1)
  a j := B.scale j.1 • (if j.2 then p j.1 else q j.1)

def evolve (u v : ℕ → ℝ) (i : ι) :=
  u (B.freq i) • q i + v (B.freq i) • p i

def position (t : ℝ) :=
  B.evolve q p (fun n => (mode n 1 0).q t) (fun n => (mode n 0 1).q t)

def momentum (t : ℝ) :=
  B.evolve q p (fun n => (mode n 1 0).p t) (fun n => (mode n 0 1).p t)

def velocity (t : ℝ) :=
  B.evolve q p (fun n => (mode n 1 0).p t / t) (fun n => (mode n 0 1).p t / t)

omit [Fintype ι] in
theorem position_one : B.position q p 1 = q := by
  ext i
  simp [position,evolve]

omit [Fintype ι] in
theorem velocity_one : B.velocity q p 1 = p := by
  ext i
  simp [velocity,evolve]

omit [Fintype ι] in
theorem canonical_velocity {t : ℝ} (ht : 0 < t) (i : ι) :
    t • B.velocity q p t i = B.momentum q p t i := by
  simp only [velocity,momentum,evolve,smul_add,smul_smul,mul_div_cancel₀ _ ht.ne']

theorem packet_phi (t x : ℝ) : (B.packet q p).phi (t,x) = B.series (B.position q p t) x := by
  rw [Packet.phi,Packet.lin,Fintype.sum_prod_type,series]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Fintype.sum_bool,packet,component,Mode.phi,position,evolve,basis,harmonic,
    Bool.false_eq_true,ite_false,ite_true,zero_mul,add_zero,zero_add]
  module

theorem packet_vel {t : ℝ} (ht : 0 < t) (x : ℝ) :
    (B.packet q p).vel (t,x) = B.series (B.velocity q p t) x := by
  rw [Packet.vel,Packet.lin,Fintype.sum_prod_type,series]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Fintype.sum_bool,packet,component,velocity,evolve,basis,harmonic,
    Bool.false_eq_true,ite_false,ite_true,Mode.phi_dt _ _ _ _ ht,zero_add]
  module

theorem packet_grad (t x : ℝ) :
    (B.packet q p).grad (t,x) = B.series (B.rotate (B.position q p t)) x := by
  rw [Packet.grad,Packet.lin,Fintype.sum_prod_type,rotate_eq]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Fintype.sum_bool,packet,component,position,evolve,basis,
    Bool.false_eq_true,ite_false,ite_true,Mode.phi_dx,← B.gradient]
  module

#print axioms packet_phi
#print axioms packet_vel
#print axioms packet_grad
#print axioms canonical_velocity
end Frame
end ADM.Gowdy.Back
