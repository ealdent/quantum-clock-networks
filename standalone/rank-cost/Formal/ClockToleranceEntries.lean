import Formal.ClockToleranceLines

/-!
Write the weighted differences at each kind of cell.
The output only mixes the stripe with its complement.
The two scalar switches may turn off either direction.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Tolerance
open Readout Resonance Register Offset Universal

variable {d : ℕ} [NeZero d]

variable (S : Scheme (n d)) (p : Choice d)
variable (a b : ℂ) (u : Choice d → ℂ)
theorem corner :
    output S p a b u p = -(S.x:ℂ)*(a*sideA p u+b*sideB p u) := by
  have f : along S p true u p = -(S.x:ℂ)*sideA p u :=
    at_special (fun i => answerOf S p (i,p.2)) p.1 _ _ (hit_case S p) (a_case S p)
      (fun i => u (i,p.2))
  have g : along S p false u p = -(S.x:ℂ)*sideB p u :=
    at_special (fun j => answerOf S p (p.1,j)) p.2 _ _ (hit_case S p) (b_case S p)
      (fun j => u (p.1,j))
  rw [output,f,g]
  ring

theorem outside (i j : ZMod d) (h : i ∈ rest p.1) (k : j ∈ rest p.2) :
    output S p a b u (i,j) = (S.y:ℂ)*(a*u (p.1,j)+b*u (i,p.2)) := by
  have f : along S p true u (i,j) = (S.y:ℂ)*u (p.1,j) :=
    at_other (fun z => answerOf S p (z,j)) p.1 i _ _ (b_case S p j k)
      (fun z m => far_case S p z j m k) (fun z => u (z,j)) h
  have g : along S p false u (i,j) = (S.y:ℂ)*u (i,p.2) :=
    at_other (fun z => answerOf S p (i,z)) p.2 j _ _ (a_case S p i h)
      (fun z m => far_case S p i z h m) (fun z => u (i,z)) k
  rw [output,f,g]
  ring

theorem first_side (i : ZMod d) (h : i ∈ rest p.1) :
    output S p a b u (i,p.2) =
      (S.x:ℂ)*(a*u p) - (S.y:ℂ)*(b*∑ j ∈ rest p.2, u (i,j)) := by
  have f : along S p true u (i,p.2) = (S.x:ℂ)*u p :=
    at_other (fun z => answerOf S p (z,p.2)) p.1 i _ _ (hit_case S p)
      (a_case S p) (fun z => u (z,p.2)) h
  have g : along S p false u (i,p.2) = -(S.y:ℂ)*∑ j ∈ rest p.2, u (i,j) :=
    at_special (fun z => answerOf S p (i,z)) p.2 _ _ (a_case S p i h)
      (fun z m => far_case S p i z h m) (fun z => u (i,z))
  rw [output,f,g]
  ring

theorem second_side (j : ZMod d) (k : j ∈ rest p.2) :
    output S p a b u (p.1,j) =
      (S.x:ℂ)*(b*u p) - (S.y:ℂ)*(a*∑ i ∈ rest p.1, u (i,j)) := by
  have f : along S p true u (p.1,j) = -(S.y:ℂ)*∑ i ∈ rest p.1, u (i,j) :=
    at_special (fun z => answerOf S p (z,j)) p.1 _ _ (b_case S p j k)
      (fun z m => far_case S p z j m k) (fun z => u (z,j))
  have g : along S p false u (p.1,j) = (S.x:ℂ)*u p :=
    at_other (fun z => answerOf S p (p.1,z)) p.2 j _ _ (hit_case S p)
      (b_case S p) (fun z => u (p.1,z)) k
  rw [output,f,g]
  ring

end ClockNetwork.Tolerance
