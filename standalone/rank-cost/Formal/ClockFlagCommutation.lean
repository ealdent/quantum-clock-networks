import Formal.ClockFlagWiring

/-!
At nonzero coupling the only obstruction to invariance
is the common constraint operator. In particular commutation
for one set of private terms suffices for all replacements.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Flag
open Readout Resonance Register Offset

variable {X : Type} [Fintype X] {d : ℕ} [NeZero d]

variable (A B : Family (ZMod d) X)
variable (M : Operator (Window d))
variable (φ ψ : Source d) (G : Operator (X × X))

theorem remove_free {a : ℝ} (ha : a ≠ 0)
    (e : Commute (joint A B φ ψ (Witness.joined G 0) a) (lift M X)) :
    Commute (Offset.law A B φ ψ) (lift M X) := by
  apply LinearMap.ext
  intro u
  have eq := commute_apply _ _ e u
  rw [Offset.joint,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.add_apply,
    LinearMap.smul_apply,map_add,map_smul,commute_apply _ _ (free M G) u] at eq
  exact smul_right_injective _ (by exact_mod_cast ha : (a:ℂ) ≠ 0) (add_left_cancel eq)

variable (s : SymmetricOp M)
include s
theorem shared (e : Commute (Offset.law A B φ ψ) (lift M X)) :
    Commute (Offset.gram (tests A B)) (lift M X) := by
  have k := (separate_sources (X:=X) M s true φ).add_left (separate_sources M s false ψ)
  rw [Offset.law,add_assoc] at e
  simpa only [add_sub_cancel_right] using e.sub_left k

theorem change_sources (e : Commute (Offset.gram (tests A B)) (lift M X))
    (α β : Source d) : Commute (Offset.law A B α β) (lift M X) :=
  (e.add_left (separate_sources M s true α)).add_left (separate_sources M s false β)

theorem scalar_on_history (e : Commute (Offset.gram (tests A B)) (lift M X))
    (h : weight φ = 1) (k : weight ψ = 1) :
    ∃ c : ℂ, lift M X (prepare A B φ ψ) = c • prepare A B φ ψ := by
  obtain ⟨_,_,_,g,v⟩ := Offset.selection A B φ ψ h k
  apply (v _).mp
  rw [Eigen,commute_apply _ _ (change_sources A B M s e φ ψ),show Offset.law A B φ ψ _ = _ from g,
    map_smul]

end ClockNetwork.Flag
