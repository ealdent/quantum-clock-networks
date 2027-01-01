import GowdyVolumeSharpPacket
import GowdyVolumeTravel

/-! # A common set of constraints on laws at different resolutions -/
noncomputable section
namespace ADM.Gowdy.VolumeSharp
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open History MeasureTheory Set VolumeFlow VolumeProp VolumeTrace VolumeEscape
open VolumePack VolumeTravel VolumeGraph
open scoped InnerProductSpace ENNReal
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {v : E} {x z : Kin E} {s h t D H : ℝ}

open ArealFourier (fourier)
open VolumeCrossing
abbrev Plane := ℝ × ℝ

def modulus (D : ℝ) (p q : Plane) : ℝ :=
  (|p.1-q.1| *(3/4+ceiling D (|p.1|+|q.1|)) + |p.2-q.2|)/(2*Real.pi)

theorem modulus_cont (D : ℝ) (p : Plane) : Continuous (modulus D p) := by
  unfold modulus ceiling
  fun_prop

theorem modulus_self (D : ℝ) (p : Plane) : modulus D p p = 0 := by simp [modulus]

def seed (c : ℝ) : ℝ := ‖left c (fourier reference)‖^2

/-- All bounds are independent of the regulated Hilbert space. -/
structure Profile (D : ℝ) (f : Plane → ℝ) : Prop where
  prob : ∀ p, f p ∈ Icc 0 1
  initial : ∀ c, f (0,c) = seed c
  cone : ∀ {a b c d : ℝ}, a ≤ b → d ≤ c + 3/4*(b-a) → f (b,d) ≤ f (a,c)
  control : ∀ p q, |f p - f q| ≤ modulus D p q
  travel : ∀ {h w : ℝ}, 0 ≤ h → 0 < w → ∀ L : ℝ,
    f (-h,-(L+w)) + (1 - f (h,L+w)) ≤
      seed (-L) + (1 - seed L) + 2*h*(3/4+ceiling D h)/w

def law (A : Model E) (x : Kin E) (p : Plane) := below A x p.1 p.2

theorem reverse_law (A : Model E) (hx : ‖x‖ = 1) (t c : ℝ) :
    ((crossing A c).μ x).real (Iic t) = 1-law A x (t,c) := by
  rw [real_crossed,law]
  have hh := below_add A x t c
  rw [hx,one_pow] at hh
  exact eq_sub_of_add_eq' hh

#print axioms Plane
#print axioms modulus
#print axioms modulus_cont
#print axioms modulus_self
#print axioms seed
#print axioms Profile
#print axioms law
#print axioms reverse_law

end ADM.Gowdy.VolumeSharp
