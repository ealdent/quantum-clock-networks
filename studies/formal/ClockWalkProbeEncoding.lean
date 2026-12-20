import Formal.ClockWalkProbeReflection

/-!
Consecutive distinct events leave a nonempty reduced string between successive separators, so cancellation can never reach them. This gives a length bound for every reduced route.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.WalkProbe
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection
open UnitaryAverage (BasisChange)
open scoped Matrix ComplexConjugate
variable {x y : ℂ} {a b : ZMod 5} {i j : Fin 4} {l : List (Fin 4)}
variable {E : Type} {M : E → Mat Bit} {u v : List E} {n : ℕ}
variable {r s : List Letter} {k : ℕ}
variable {a₀ b₀ : E} {w : List E}

structure Names (E : Type) (k : ℕ) where
  name : E → List Letter
  inj : Function.Injective name
  size : ∀ i, (name i).length = k
  admissible : ∀ i, Reduced (name i)
  avoid : ∀ i, dataOnly (name i)

def Names.gateFor (q : Names E k) (i : E) := reflect (q.name i)

theorem assign [Fintype E] (b : Fintype.card E ≤ 2^k) : Nonempty (Names E k) := by
  obtain ⟨j⟩ := Function.Embedding.nonempty_of_card_le (α:=E) (β:=Fin k → Bool)
    (by simpa [Fintype.card_fun] using b)
  refine ⟨fun i => pack (List.ofFn (j i)),?_,?_,fun _ => clean _,fun _ => data _⟩
  · exact fun _ _ h => j.injective (List.ofFn_injective (unique h))
  exact fun i => by rw [length,List.length_ofFn]

theorem headed (a : dataOnly r) (h : Reduced r) : Reduced (3 :: r.reverse) := by
  have z : dataOnly r.reverse := fun i u => a i (List.mem_reverse.mp u)
  have w := reverse h
  cases e : r.reverse with
  | nil => exact .singleton _
  | cons i l =>
    rw [e] at z w
    exact List.isChain_cons_cons.mpr ⟨Ne.symm (z i (by simp)),w⟩

theorem expand (q : Names E k) (h : Reduced (a₀ :: w)) :
    ∃ l, Reduced (3 :: l) ∧ (q.name a₀ ++ 3::l).length ≤ (2*k+1)*(a₀::w).length ∧
      ∀ z, act q.gateFor (a₀::w) z = act gate (q.name a₀ ++ 3::l) z := by
  induction w generalizing a₀ with
  | nil =>
    refine ⟨(q.name a₀).reverse,headed (q.avoid _) (q.admissible _),?_,fun z => ?_⟩
    · simp [q.size];omega
    rw [act,act,Names.gateFor,action,append,act]
  | cons b w ih =>
    obtain ⟨d,u⟩ := List.isChain_cons_cons.mp h
    obtain ⟨l,g,f,z⟩ := ih u
    obtain ⟨m,r,j,s,v,a⟩ := splice four (q.admissible a₀) (q.admissible b) (q.inj.ne d)
    have y : dataOnly m := fun i e => (v i e).elim (q.avoid a₀ i) (q.avoid b i)
    refine ⟨m ++ 3::l,before y r j g,?_,fun x => ?_⟩
    · rw [List.length_cons (a:=a₀),Nat.mul_add,Nat.mul_one]
      simp only [List.length_append,List.length_cons,q.size] at s f ⊢
      omega
    rw [act,z,Names.gateFor,action,append,append,act,act,a,append,act]

end ClockNetwork.WalkProbe
