import Manyclocks

/- **An example for `Manyclocks`: four places in a row, and when the news arrives.**

There are four places `0, 1, 2, 3` with one bit and one clock each. Three events happen. The place `1` adds the bit of its neighbour `0` to its own. The place `2` adds the bit of its neighbour `3`. Then the place `2` adds the bit of its neighbour `1`.

**What is proved.**
1. `settings`: five settings of the clocks occur. In one of them the clock at `0` is ahead of the clock at `3`, and in one it is behind. So nothing in the state says which of them is later.
2. `news`: take any state that obeys the equations of all places. In every setting in which the clock at `2` shows `0`, the bit there is the one of the start. When it shows `1`, the bit of `3` has been added. When it shows `2`, the bits of `1` and of `0` have been added. So the place `2` learns the bit of `0`, which is not its neighbour, between the marks `1` and `2` of its own clock. This is how the neighbours act on each other here.
3. `not_commuting`: the energies of the places `1` and `2` do not commute, and still there is a state for each start that obeys all equations (`Manyclocks.there_is`). This comes from the settings of the clocks. It would also be so if the steps did nothing.

**What this does not show.** The starts in `news` have definite bits. Sums of them follow from `Manyclocks.one_history`, because the steps are linear. -/
namespace Instanceclocks
open scoped InnerProductSpace
open Finset Manyclocks

/-- Four places with one bit each. -/
abbrev Bits := Fin 4 → Bool

/-- The matter. -/
abbrev Matter := EuclideanSpace ℂ Bits

/-- The place `b` adds the bit of its neighbour `a` to its own. -/
def adds (a b : Fin 4) (h : a ≠ b) : Bits ≃ Bits where
  toFun c := Function.update c b (xor (c b) (c a))
  invFun c := Function.update c b (xor (c b) (c a))
  left_inv c := by funext i; by_cases hi : i = b <;> simp [Function.update, hi, h]
  right_inv c := by funext i; by_cases hi : i = b <;> simp [Function.update, hi, h]

/-- The same for the matter. -/
noncomputable def step (a b : Fin 4) (h : a ≠ b) : Matter ≃ₗᵢ[ℂ] Matter := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (adds a b h)

/-- The bits are `c`. -/
noncomputable def are (c : Bits) : Matter := EuclideanSpace.single c 1

theorem step_are (a b : Fin 4) (h : a ≠ b) (c : Bits) : step a b h (are c) = are (adds a b h c) := EuclideanSpace.piLpCongrLeft_single (adds a b h) c 1

theorem step_at (a b : Fin 4) (h : a ≠ b) (y : Matter) (c : Bits) : step a b h y c = y (adds a b h c) := rfl

/-- From neighbour to neighbour. First the place `1` adds the bit of `0`, and the place `2` adds the bit of `3`. Then the place `2` adds the bit of `1`. -/
noncomputable def web : Web (Fin 4) Matter 3 where
  spot := ![{0, 1}, {2, 3}, {1, 2}]
  act := ![step 0 1 (by decide), step 3 2 (by decide), step 1 2 (by decide)]
  apart := by
    have swap : ∀ c : Bits, adds 3 2 (by decide) (adds 0 1 (by decide) c) = adds 0 1 (by decide) (adds 3 2 (by decide) c) := by decide
    intro e f d y
    fin_cases e <;> fin_cases f <;> first
      | rfl
      | (exact absurd d (by decide))
      | (ext c; exact congrArg (fun b : Bits => y b) (swap c))
      | (ext c; exact congrArg (fun b : Bits => y b) (swap c).symm)

noncomputable instance (s : Finset (Fin 3)) : Decidable (Fits web s) := by unfold Fits; infer_instance
noncomputable instance (g : Fin 3) (s : Finset (Fin 3)) : Decidable (Next web g s) := by unfold Next; infer_instance

/-- The bits after the events of `s`. -/
def after (s : Finset (Fin 3)) (c : Bits) : Bits :=
  let c := if 0 ∈ s then adds 0 1 (by decide) c else c
  let c := if 1 ∈ s then adds 3 2 (by decide) c else c
  if 2 ∈ s then adds 1 2 (by decide) c else c

theorem run_are (s : Finset (Fin 3)) (c : Bits) : run web s (are c) = are (after s c) := by
  have a0 : ∀ c, web.act 0 (are c) = are (adds 0 1 (by decide) c) := step_are _ _ _
  have a1 : ∀ c, web.act 1 (are c) = are (adds 3 2 (by decide) c) := step_are _ _ _
  have a2 : ∀ c, web.act 2 (are c) = are (adds 1 2 (by decide) c) := step_are _ _ _
  have e : run web s (are c) = (if 2 ∈ s then web.act 2 (if 1 ∈ s then web.act 1 (if 0 ∈ s then web.act 0 (are c) else are c) else if 0 ∈ s then web.act 0 (are c) else are c) else if 1 ∈ s then web.act 1 (if 0 ∈ s then web.act 0 (are c) else are c) else if 0 ∈ s then web.act 0 (are c) else are c) := rfl
  rw [e, after]
  split_ifs <;> simp only [a0, a1, a2]

/-- **When the news arrives.** A state obeys the equations of all four places, and in its start the bits are `c`. Whatever the other clocks show: if the clock at the place `2` shows `0`, the bit there is the one of the start. If it shows `1`, the bit of the neighbour `3` has been added. If it shows `2`, the bits of `1` and `0` have been added too. The place `0` is not a neighbour of `2`. -/
theorem news {Ψ : Clocks Matter 3} (h : ∀ x, energy web x Ψ = 0) {c : Bits} (start : Ψ ∅ = are c) {s : Finset (Fin 3)} (hs : Fits web s) :
    ∃ b, Ψ s = are b ∧ (shows web 2 s = 0 → b 2 = c 2) ∧ (shows web 2 s = 1 → b 2 = xor (c 2) (c 3)) ∧ (shows web 2 s = 2 → b 2 = xor (xor (c 2) (c 3)) (xor (c 1) (c 0))) := by
  have f := (all_equations web (by decide) Ψ).mp h
  refine ⟨after s c, by rw [one_history f hs, start, run_are], ?_⟩
  clear f h start Ψ
  revert s c
  decide

/-- Five settings of the clocks occur. The clocks at `0` and `3` can each be ahead of the other. -/
theorem settings : (univ.filter (Fits web)) = {∅, {0}, {1}, {0, 1}, {0, 1, 2}} ∧ (shows web 0 {0} = 1 ∧ shows web 3 {0} = 0) ∧ shows web 0 {1} = 0 ∧ shows web 3 {1} = 1 := by decide

theorem energy_one (Φ : Clocks Matter 3) (s : Finset (Fin 3)) : energy web 1 Φ s = event web 0 Φ s + event web 2 Φ s := by
  have e : (univ.filter fun g => (1 : Fin 4) ∈ web.spot g) = {0, 2} := by decide
  rw [energy, e, sum_pair (by decide)]
  rfl

theorem energy_two (Φ : Clocks Matter 3) (s : Finset (Fin 3)) : energy web 2 Φ s = event web 1 Φ s + event web 2 Φ s := by
  have e : (univ.filter fun g => (2 : Fin 4) ∈ web.spot g) = {1, 2} := by decide
  rw [energy, e, sum_pair (by decide)]
  rfl

/-- The event `g` can not be taken away from `s`, and can not be added. -/
theorem nothing (Φ : Clocks Matter 3) {g : Fin 3} {s : Finset (Fin 3)} (h : ¬ (g ∈ s ∧ Next web g (s.erase g)) ∧ ¬ Next web g s) : event web g Φ s = 0 := by
  rw [event_at, if_neg h.1, if_neg h.2, add_zero, smul_zero]

theorem taken (Φ : Clocks Matter 3) {g : Fin 3} {s : Finset (Fin 3)} (h : g ∈ s ∧ Next web g (s.erase g)) : event web g Φ s = (2⁻¹ : ℂ) • (Φ s - web.act g (Φ (s.erase g))) := by
  rw [event_at, if_pos h, if_neg fun n => n.1 h.1, add_zero]

theorem added (Φ : Clocks Matter 3) {g : Fin 3} {s : Finset (Fin 3)} (h : Next web g s) : event web g Φ s = (2⁻¹ : ℂ) • (Φ s - (web.act g).symm (Φ (insert g s))) := by
  rw [event_at, if_neg fun n => h.1 n.1, if_pos h, zero_add]

/-- The energies of the places `1` and `2` do not commute. Still there is a state for each start that obeys the equations of all places (`there_is`). -/
theorem not_commuting : ∃ Φ : Clocks Matter 3, energy web 1 (energy web 2 Φ) ≠ energy web 2 (energy web 1 Φ) := by
  obtain ⟨y, hy⟩ : ∃ y : Matter, y = are fun _ => false := ⟨_, rfl⟩
  have y0 : y ≠ 0 := fun h => by
    have := congrArg (fun v : Matter => v fun _ => false) (hy.symm.trans h)
    simp [are] at this
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : Clocks Matter 3, ∀ s, Φ s = if s = {0, 1} then y else 0 := ⟨(PiLp.continuousLinearEquiv 2 ℂ fun _ : Finset (Fin 3) => Matter).symm fun s => if s = {0, 1} then y else 0, fun _ => rfl⟩
  have p0 : Φ ∅ = 0 := by rw [hΦ, if_neg (by decide)]
  have p1 : Φ {0} = 0 := by rw [hΦ, if_neg (by decide)]
  have p2 : Φ {1} = 0 := by rw [hΦ, if_neg (by decide)]
  have p3 : Φ {0, 1} = y := by rw [hΦ, if_pos rfl]
  have p4 : Φ {2, 0, 1} = 0 := by rw [hΦ, if_neg (by decide)]
  have a1 : energy web 2 Φ {1} = 0 := by
    rw [energy_two, taken Φ (by decide), nothing Φ (g := 2) (by decide), show ({1} : Finset (Fin 3)).erase 1 = ∅ by decide, p2, p0]; simp
  have a2 : energy web 2 Φ {0, 1} = y := by
    rw [energy_two, taken Φ (by decide), added Φ (g := 2) (by decide), show ({0, 1} : Finset (Fin 3)).erase 1 = {0} by decide, p3, p1, p4, map_zero, map_zero, sub_zero, ← add_smul]; norm_num
  have b1 : energy web 1 Φ {1} = -(2⁻¹ : ℂ) • (web.act 0).symm y := by
    rw [energy_one, added Φ (g := 0) (by decide), nothing Φ (g := 2) (by decide), show insert 0 ({1} : Finset (Fin 3)) = {0, 1} by decide, p2, p3, zero_sub, smul_neg, add_zero, neg_smul]
  have b2 : energy web 1 Φ ∅ = 0 := by
    rw [energy_one, added Φ (g := 0) (by decide), nothing Φ (g := 2) (by decide), show insert 0 (∅ : Finset (Fin 3)) = {0} by decide, p0, p1]; simp
  refine ⟨Φ, fun h => y0 ?_⟩
  have e := congrArg (fun v : Clocks Matter 3 => v {1}) h
  simp only at e
  rw [energy_one, added _ (g := 0) (by decide), nothing _ (g := 2) (by decide), show insert 0 ({1} : Finset (Fin 3)) = {0, 1} by decide, a1, a2, energy_two, taken _ (g := 1) (by decide), nothing _ (g := 2) (by decide), show ({1} : Finset (Fin 3)).erase 1 = ∅ by decide, b1, b2, map_zero, sub_zero, zero_sub, add_zero, add_zero, smul_neg, ← neg_smul, smul_smul, ← sub_eq_zero, ← sub_smul] at e
  exact (LinearIsometryEquiv.map_eq_zero_iff _).mp ((smul_eq_zero.mp e).resolve_left (by norm_num))

#print axioms step_are
#print axioms step_at
#print axioms run_are
#print axioms news
#print axioms settings
#print axioms energy_one
#print axioms energy_two
#print axioms nothing
#print axioms taken
#print axioms added
#print axioms not_commuting
end Instanceclocks
