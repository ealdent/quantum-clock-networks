import Formal.ClockRepeatDateImage

/-!
For a list A, A, B, C every imaginary permutation moment is the same triangle with a sign, or zero.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.RepeatDate
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open UnitaryAverage (BasisChange)
open PortAverage (input)
open scoped ComplexConjugate Matrix
variable {X Y : Type} [Fintype X] [Fintype Y] {U : Mat X} {x : X → ℂ}
variable {F G : Fin 4 → X → ℂ} {p q σ : Equiv.Perm (Fin 4)}
variable {f g : ℕ → X → ℂ} {d t n i j k l s : ℕ}
local instance (priority := 2000) : DecidableEq (Fin 4) :=
  fun i j => Classical.propDecidable (i=j)

def oriented (F : Fin 4 → X → ℂ) :=
  dot (F 0) (F 2) * dot (F 2) (F 3) * dot (F 3) (F 0)

set_option maxHeartbeats 1600000 in
theorem overlap (k : Mirror F G) (u : Normal F) (e : F 0=F 1) :
    Pattern F G arrows (oriented F).im := by
  intro p
  have y := lists (p 0) (p 1) (p 2) (p 3) (p.injective.ne (by omega))
    (p.injective.ne (by omega)) (p.injective.ne (by omega)) (p.injective.ne (by omega))
    (p.injective.ne (by omega)) (p.injective.ne (by omega))
  rw [PortAverage.loops,reflected k,difference,arrows,reduced,loopValue,Fin.prod_univ_four,
    duplicate e (p 0),duplicate e (p 1),duplicate e (p 2),duplicate e (p 3),← e]
  rcases y with ⟨a,b,c,d⟩|⟨a,b,c,d⟩|⟨a,b,c,d⟩|⟨a,b,c,d⟩|
    ⟨a,b,c,d⟩|⟨a,b,c,d⟩|⟨a,b,c,d⟩|⟨a,b,c,d⟩|
    ⟨a,b,c,d⟩|⟨a,b,c,d⟩|⟨a,b,c,d⟩|⟨a,b,c,d⟩
  all_goals
    rw [a,b,c,d]
    simp only [oriented,map_mul,dual,u _]
    norm_num [edge,hit]
    <;> ring

theorem relabel (k : Mirror F G) (u : Normal F) (v : Normal G) (e : F (σ 0)=F (σ 1)) :
    SparseCycle.Best F G (price (oriented (F ∘ σ)).im) := by
  have m : Mirror (F ∘ σ) (G ∘ σ) := fun i j => k _ _
  exact optimum (certificate.relabel (MulAut.conj σ).symm)
    (overlap m (fun _ => u _) e).relabel u v

end ClockNetwork.RepeatDate
