import SplitFlatEnergy

/-! # Powers of a real probe before Wick ordering -/
noncomputable section
namespace ADM.Split.FlatPair.Coherent
open SplitLimit SplitWick TorusSpace Finset Filter SplitADM Repeat
open scoped BigOperators Topology InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 950000
set_option maxRecDepth 3000

variable {n : ℕ}

/-- The grid forms the whole finite alphabet. The probe selects the
nonzero coefficients, without any choice of a support enumeration. -/
def linear (z : Raw n) : Chart n Slot :=
  ⟨Addr n Slot, univ, z, fun a => [a]⟩

/-- Polynomial product, followed only afterwards by Wick ordering. -/
def power (z : Raw n) : ℕ → Chart n Slot
  | 0 => Block.atom 1 []
  | k+1 => (linear z).prod (power z k)

theorem power_eval (z : Raw n) (k : ℕ) (v : Raw n) :
    (power z k).eval v = (∑ a, z a * v a)^k := by
  induction k with
  | zero => simp [power, mono]
  | succ k ih =>
    rw [power, Block.eval_prod, ih, pow_succ']
    simp [Block.eval, linear, mono]

theorem power_mass_eq (z : Raw n) (k : ℕ) :
    Cost.mass (power z k) = (∑ a, |z a|)^k := by
  induction k with
  | zero => simp [power]
  | succ k ih =>
    rw [power, Cost.mass_prod, ih, pow_succ']
    rfl

theorem power_mass (z : Raw n) (k : ℕ) :
    Cost.mass (power z k) ≤ (∑ a, |z a|)^k :=
  (power_mass_eq z k).le

theorem power_length (z : Raw n) (k : ℕ) :
    (power z k).On (fun l => l.length = k) := by
  induction k with
  | zero => exact Block.on_atom _ rfl
  | succ k ih =>
    have hl : (linear z).On (fun l => l.length = 1) := fun _ _ _ => rfl
    rw [power]
    exact hl.prod ih fun _ _ h₁ h₂ => by rw [List.length_append, h₁, h₂, Nat.add_comm]

theorem power_on (z : Raw n) {p : Addr n Slot → Prop} (hz : ∀ a, z a ≠ 0 → p a) (k : ℕ) :
    (power z k).On (fun l => ∀ a ∈ l, p a) := by
  induction k with
  | zero => exact Block.on_atom _ (by simp)
  | succ k ih =>
    have hl : (linear z).On (fun l => ∀ a ∈ l, p a) := by
      intro a _ ha
      exact List.forall_mem_singleton.mpr (hz a ha)
    rw [power]
    exact hl.prod ih fun _ _ h₁ h₂ a ha => (List.mem_append.mp ha).elim (h₁ a) (h₂ a)

theorem power_local (z : Raw n) {r : ℕ} {x : Cell n}
    (hz : ∀ a, z a ≠ 0 → Cost.Within r x a.1) (k : ℕ) :
    (power z k).On (fun l => ∀ a ∈ l, Cost.Within r x a.1) :=
  power_on z hz k

theorem power_cold (z : Raw n) (hz : ∀ a, z a ≠ 0 → a.2.2 = false) (k : ℕ) :
    (power z k).On cold := power_on z hz k

#print axioms linear
#print axioms power
#print axioms power_eval
#print axioms power_mass_eq
#print axioms power_mass
#print axioms power_length
#print axioms power_on
#print axioms power_local
#print axioms power_cold

end ADM.Split.FlatPair.Coherent
