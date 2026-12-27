import Formal.ClockPerturb

/-!
The input-to-record map is a permutation if unrecorded settings are
carried along as hidden coordinates. Comparing paired changes on the
same diagram yields precisely the path probability.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Records
open Token Program Reuse Relation

variable {V : Type} {G : SimpleGraph V} [DecidableEq V]

variable [Fintype V] (a : Track G) (z : Pattern G)
variable (p : V → Bool)

def history := (answer a (run (parity G) p) z).val.2

def full (i : V) := if z.val.2 i = none then p i else bit (history a z p) i

theorem legal : Valid (run (parity G) p) z.val.1 (history a z p) :=
  (answer a (run (parity G) p) z).property

theorem shape : Same (history a z p) z.val.2 :=
  decode_shape (run (parity G) p) (diagram a z)

theorem reads (i : V) : saved (history a z p) i = if z.val.2 i = none then none else some (p i) := by
  have k := not_iff_not.mp ((shape a z p).1 i)
  simp only [recover (legal a z p),k]

theorem ordered : Ranked (history a z p) := ((legal a z p).built a).ranked

theorem prediction {i j : V} (e : i ≠ j) :
    bit (history a z p) j ≠ bit (history a z (toggle p i)) j ↔
      TransGen (wires G z) i j := by
  have s : Same (history a z p) (history a z (toggle p i)) := response_same a _ _ z
  rw [effect (legal a z p) (legal a z _) s (ordered ..) (changed p i) e]
  exact ⟨TransGen.mono (fun x y => ((shape a z p).2 y x).mp),
    TransGen.mono (fun x y => ((shape a z p).2 y x).mpr)⟩

theorem one_to_one : Function.Injective (full a z) := by
  intro p q e
  funext i
  have eq (k) := congrFun e k
  have u (k : V) (h : z.val.2 k ≠ none) :
      bit (history a z p) k = bit (history a z q) k := by
    simpa only [full,if_neg h] using eq k
  by_cases on : z.val.2 i ≠ none
  · have m := ((shape a z p).1 i).mpr on
    have g := ((shape a z q).1 i).mpr on
    have d := u i on
    by_cases b : i = z.val.1
    · subst i; rwa [untouched (legal ..) m,untouched (legal ..) g] at d
    obtain ⟨j,r,_⟩ := z.property.parent b on
    have s := ((shape a z p).2 i j).mpr r
    have t := ((shape a z q).2 i j).mpr r
    rwa [previous (legal ..) s,previous (legal ..) t,u j (z.property.honest.cites r),
      Bool.xor_left_inj] at d
  simpa only [full,if_pos (not_not.mp on)] using eq i

def coding : (V → Bool) ≃ (V → Bool) := Equiv.ofBijective (full a z)
  ⟨one_to_one a z,Finite.surjective_of_injective (one_to_one a z)⟩

omit [DecidableEq V] [Fintype V] in
theorem paired {n : ℕ} [NeZero n] [Fact (2 < n)] {i j : ZMod n} (e : i ≠ j)
    (p : ZMod n → Bool) :
    probability (uniform (Pattern (Circle.graph n))) (fun z =>
      bit (history (Circle.track n) z p) j ≠
        bit (history (Circle.track n) z (toggle p i)) j) = Circle.fraction n (Circle.pos i j) := by
  rw [← Circle.signal_formula e,Circle.signal]
  unfold Circle.outputs
  rw [← frequency (Circle.track n) e,route]
  simp only [prediction _ _ p e]

end ClockNetwork.Records
