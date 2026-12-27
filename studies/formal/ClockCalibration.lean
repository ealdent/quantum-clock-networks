import Formal.ClockAxes

/-!
With the counter protocol a register-local change of axes maps the
entire coherent state to one with idle spins. This is an equivalence
of states under a specified control, not of all energy levels.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Hands
open Token Circle

variable {n : ℕ} [NeZero n] [Fact (2 < n)]

variable {q : ℕ} [NeZero q] {A D : Type} [Fintype A] [Fintype D]
variable (l : Gate A) (r : Gate D)

def dress (u : Base n (ZMod q) → Spin A D) (z : Base n (ZMod q)) :=
  evolve l r (display z true) (display z false) (u z)

def correct (u : Base n (ZMod q) → Spin A D) (z : Base n (ZMod q)) :=
  undo l r (display z true) (display z false) (u z)

omit [NeZero q] in
theorem respects_readings (u : Base n (ZMod q) → Spin A D) (z : Base n (ZMod q)) :
    weight (dress l r u z) = weight (u z) := evolve_norm ..

omit [NeZero q] in
theorem reversible (u : Base n (ZMod q) → Spin A D) :
    correct l r (dress l r u) = u := funext fun _ => undo_evolve ..

theorem control (w : Spin A D)
    (p : ∀ a b, a < n → b < n → evolve l r (a%q) (b%q) w = evolve l r a b w) :
    dress l r (state (idle A) (idle D) (counter n q) w) =
      state l r (counter n q) w := by
  funext z
  by_cases h : ValidAt (counter n q) z
  · have k (d) : reading z d < n := by unfold reading ticks; split <;> exact pos_lt ..
    rw [dress,display_eq h,display_eq h,funext (at_valid _ _ _ _ z h),
      funext (at_valid l r _ _ z h),still,evolve_scale,p _ _ (k _) (k _)]
  rw [dress,invalid _ _ _ _ _ h,invalid l r _ _ _ h]
  exact (trivial_iff _).mp (by rw [evolve_norm,trivial_iff])

theorem reset (w : Spin A D) (e : n ≤ q) :
    correct l r (state l r (counter n q) w) =
      state (idle A) (idle D) (counter n q) w := by
  have p (a b) (i : a < n) (j : b < n) :
      evolve l r (a%q) (b%q) w = evolve l r a b w := by
    rw [Nat.mod_eq_of_lt (i.trans_le e),Nat.mod_eq_of_lt (j.trans_le e)]
  rw [← control l r w p,reversible]

omit [Fintype A] [Fintype D] [NeZero n] [Fact (2 < n)] [NeZero q] in
theorem periodic {z : ℂ} (h : z^q = 1) (k : ℕ) : z^(k%q) = z^k := by
  calc
    _ = z^(k%q) * (z^q)^(k/q) := by rw [h,one_pow,mul_one]
    _ = _ := by rw [← pow_mul,← pow_add,Nat.mod_add_div]

theorem cyclic_reset {z : ℂ} (h : Complex.normSq z = 1) (p : z^q = 1)
    (w : Spin Bool Bool) :
    correct (phase z h) (phase z h) (state (phase z h) (phase z h) (counter n q) w) =
      state (idle Bool) (idle Bool) (counter n q) w := by
  have k (a b : ℕ) (_ : a < n) (_ : b < n) :
      evolve (phase z h) (phase z h) (a%q) (b%q) w = evolve (phase z h) (phase z h) a b w := by
    funext i
    rw [phase_reading,phase_reading]
    split_ifs <;> simp only [periodic p,one_pow]
  rw [← control _ _ w k,reversible]

end ClockNetwork.Hands
