import Formal.ClockUniversalControlled

/-!
The possible responses are exactly arbitrary reference
effects commuting with its energy, one for each pair. Read
this together with the full matrix formula on cells.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Universal
open Readout Resonance Register Offset

variable {X Y : Type} [Fintype X] [Fintype Y] {d : ℕ} [NeZero d]

open Witness Apparatus
variable (L : Model d X Y) (Q : Choice d → Operator Y)
variable (T : Operator (Space d X × Y))
omit [Fintype X] [Fintype Y] [NeZero d] in
theorem at_control (u : Space d X → ℂ) (s : Y → ℂ) (t : Space d X × Y) :
    controlled Q X (product u s) t = u t.1 * Q t.1.1 s t.2 := by
  change Q t.1.1 (u t.1 • s) t.2 = _
  rw [map_smul,Pi.smul_apply,smul_eq_mul]

theorem control_initial (p : Choice d) :
    response L (controlled Q X) p = Q p := by
  apply LinearMap.ext
  intro s
  apply Apparatus.equal
  intro r
  have w : controlled Q X (col L p start s) = col L p start (Q p s) := by
    funext t
    rw [col,at_control,col]
    by_cases h : t.1.1=p
    · simp [product,h]
    simp [product,cell,h]
  rw [reads,entry,w,col,col,dot_product,pair_cell,if_pos ⟨rfl,rfl,Or.inl rfl⟩,one_mul]

theorem sharp_iff (d2 : 2 ≤ d) :
    (∃ S, Effect S ∧ Sharp L S ∧ response L S = Q) ↔
      ∀ p, Effect (Q p) ∧ Commute L.ref (Q p) := by
  constructor
  · rintro ⟨S,e,t,rfl⟩ p
    exact ⟨responds L S p e,reference_only d2 L S t p⟩
  intro h
  exact ⟨controlled Q X,control_effect Q (fun p => (h p).1),
    sharp_control L Q (fun p => (h p).2),funext (control_initial L Q)⟩

theorem classification (d2 : 2 ≤ d) (t : Sharp L T) (p q : Choice d)
    (l m : Flags) (r s : Y → ℂ) :
    entry L T p q l m r s =
    dot (cell L.A L.B p l) (cell L.A L.B q m) * dot r (response L T p s) := by
  rw [reads,structure_sharp d2 L T t,pair_cell]
  split <;> simp

end ClockNetwork.Universal
