import Ends
import Mathlib.Data.Matrix.Mul

/- **A wave passes several instants.** The metric at `n` instants has `n` pairs of directions. When a wave moves through it, each instant changes the direction of the wave and its own directions by one simple rule. Turn all points to the other side of the plane. Then the rule becomes the one for the instants in the opposite order. -/
namespace Trains
open scoped ComplexConjugate

variable {n : ℕ}

/-- The pairs of directions at `n` instants. -/
abbrev Row (n : ℕ) := Fin n → Bool × Bool

/-- One number for every choice of directions. -/
abbrev Sheet (n : ℕ) := Row n → ℂ

/-- The direction `d` at the instant `j` is exchanged for `c`. -/
noncomputable def swap (j : Fin n) (c d : Bool) : Module.End ℂ (Sheet n) where
  toFun V B := (if (B j).1 = d then V (Function.update B j (c, (B j).2)) else 0) + if (B j).2 = d then V (Function.update B j ((B j).1, c)) else 0
  map_add' V W := by
    funext B
    simp only [Pi.add_apply]
    split_ifs <;> ring
  map_smul' k V := by
    funext B
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> ring

theorem swap_apply (j : Fin n) (c d : Bool) (V : Sheet n) (B : Row n) : swap j c d V B = (if (B j).1 = d then V (Function.update B j (c, (B j).2)) else 0) + if (B j).2 = d then V (Function.update B j ((B j).1, c)) else 0 := rfl

/-- **The rule of one instant.** A wave with the direction `c` meets the instant `j` and goes on with the direction `d`. With `s` for the point of the wave as seen from the instant, the rule is
`M^{ab} T^c = s / (s² - 1) [(s - 1) T^c M^{ab} + T^a M^{cb} + T^b M^{ac}]`. -/
noncomputable def site (s : ℂ) (j : Fin n) : Matrix Bool Bool (Module.End ℂ (Sheet n)) := fun c d => (s * (s - 1) / (s ^ 2 - 1) * if c = d then 1 else 0) • 1 + (s / (s ^ 2 - 1)) • swap j c d

theorem site_apply (s : ℂ) (j : Fin n) (c d : Bool) (V : Sheet n) (B : Row n) : site s j c d V B = (s * (s - 1) / (s ^ 2 - 1) * if c = d then 1 else 0) * V B + s / (s ^ 2 - 1) * swap j c d V B := rfl

/-- A sign for the second direction. -/
def sign (c : Bool) : ℂ := if c then -1 else 1

theorem sign_sign (c : Bool) : sign c * sign c = 1 := by cases c <;> norm_num [sign]

theorem swap_turn (j : Fin n) (c d : Bool) (V : Sheet n) (B : Row n) : 2 * (if c = d then 1 else 0) * V B - swap j c d V B = sign c * sign d * swap j (!d) (!c) V B := by
  have same : ∀ {x : Bool × Bool}, B j = x → Function.update B j x = B := fun h => by rw [← h, Function.update_eq_self]
  rcases h : B j with ⟨a, b⟩
  simp only [swap_apply, h, sign]
  cases a <;> cases b <;> cases c <;> cases d <;> simp [same h] <;> ring

/-- **The rule turned over.** -/
theorem site_turn (s : ℂ) (j : Fin n) (c d : Bool) : site (-s) j c d = (sign c * sign d) • site s j (!d) (!c) := by
  refine LinearMap.ext fun V => funext fun B => ?_
  have t := swap_turn j c d V B
  have e : (if (!d) = (!c) then (1 : ℂ) else 0) = if c = d then 1 else 0 := by cases c <;> cases d <;> rfl
  have k : sign c * sign d * (if c = d then (1 : ℂ) else 0) = if c = d then 1 else 0 := by
    split_ifs with h
    · rw [h, sign_sign, one_mul]
    · rw [mul_zero]
  rw [LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul, site_apply, site_apply, e, neg_sq]
  linear_combination (-s / (s ^ 2 - 1)) * (-t) - (s * (s - 1) / (s ^ 2 - 1) * V B) * k

/-- Different instants do not disturb each other. -/
theorem site_commute (s r : ℂ) {i j : Fin n} (ne : i ≠ j) (a b c d : Bool) : site s i a b * site r j c d = site r j c d * site s i a b := by
  have w : swap i a b * swap j c d = (swap j c d * swap i a b : Module.End ℂ (Sheet n)) := by
    refine LinearMap.ext fun V => funext fun B => ?_
    simp only [Module.End.mul_apply, swap_apply, Function.update_of_ne ne, Function.update_of_ne ne.symm, Function.update_comm ne]
    split_ifs <;> ring
  simp only [site, add_mul, mul_add, smul_mul_smul_comm, one_mul, mul_one, w]
  module

/-- **The rule of several instants**, in the order of the list. -/
noncomputable def chain (s : Fin n → ℂ) : List (Fin n) → Matrix Bool Bool (Module.End ℂ (Sheet n))
  | [] => 1
  | j :: l => site (s j) j * chain s l

theorem chain_cons (s : Fin n → ℂ) (j : Fin n) (l : List (Fin n)) (c d : Bool) : chain s (j :: l) c d = ∑ m, site (s j) j c m * chain s l m d := Matrix.mul_apply

theorem chain_last (s : Fin n → ℂ) (j : Fin n) (l : List (Fin n)) (c d : Bool) : chain s (l ++ [j]) c d = ∑ m, chain s l c m * site (s j) j m d := by
  have : chain s (l ++ [j]) = chain s l * site (s j) j := by
    induction l with
    | nil =>
      show site (s j) j * 1 = 1 * site (s j) j
      rw [mul_one, one_mul]
    | cons i l ih => rw [List.cons_append, chain, ih, chain, Matrix.mul_assoc]
  rw [this, Matrix.mul_apply]

theorem chain_commute (s : Fin n → ℂ) (r : ℂ) {j : Fin n} (l : List (Fin n)) (h : j ∉ l) (a b : Bool) : ∀ c d, site r j a b * chain s l c d = chain s l c d * site r j a b := by
  induction l with
  | nil =>
    intro c d
    rw [chain, Matrix.one_apply]
    split_ifs <;> simp
  | cons i l ih =>
    intro c d
    obtain ⟨h1, h2⟩ : j ≠ i ∧ j ∉ l := not_or.mp fun e => h (List.mem_cons.mpr e)
    rw [chain_cons, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← mul_assoc, site_commute r (s i) h1, mul_assoc, ih h2, mul_assoc]

/-- **All instants turned over**: the same rule for the opposite order. -/
theorem chain_turn (s : Fin n → ℂ) (l : List (Fin n)) (nd : l.Nodup) : ∀ c d, chain (fun j => -s j) l c d = (sign c * sign d) • chain s l.reverse (!d) (!c) := by
  induction l with
  | nil =>
    intro c d
    rw [List.reverse_nil, chain, chain, Matrix.one_apply, Matrix.one_apply]
    cases c <;> cases d <;> simp [sign]
  | cons j l ih =>
    intro c d
    obtain ⟨h1, h2⟩ := List.nodup_cons.mp nd
    have flip : ∀ f : Bool → Module.End ℂ (Sheet n), ∑ m, f m = ∑ m, f (!m) := fun f => by rw [Fintype.sum_bool, Fintype.sum_bool]; exact add_comm _ _
    rw [chain_cons, List.reverse_cons, chain_last, flip fun m => chain s l.reverse (!d) m * site (s j) j m (!c), Finset.smul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [site_turn, ih h2, smul_mul_smul_comm, chain_commute s (s j) l.reverse (fun h => h1 (List.mem_reverse.mp h))]
    congr 1
    linear_combination (sign c * sign d) * sign_sign m

/-- Conjugate numbers. -/
noncomputable def flip (V : Sheet n) : Sheet n := fun B => conj (V B)

theorem flip_flip (V : Sheet n) : flip (flip V) = V := funext fun _ => Complex.conj_conj _

theorem site_flip (s : ℂ) (j : Fin n) (c d : Bool) (V : Sheet n) : flip (site s j c d V) = site (conj s) j c d (flip V) := by
  funext B
  simp only [flip, site_apply, swap_apply, map_add, map_mul, map_div₀, map_sub, map_pow, map_one, apply_ite conj, map_zero]

theorem chain_flip (s : Fin n → ℂ) (l : List (Fin n)) : ∀ c d (V : Sheet n), flip (chain s l c d V) = chain (fun j => conj (s j)) l c d (flip V) := by
  have add : ∀ V W : Sheet n, flip (V + W) = flip V + flip W := fun V W => funext fun B => map_add _ _ _
  induction l with
  | nil =>
    intro c d V
    rw [chain, chain, Matrix.one_apply]
    split_ifs
    · rfl
    · funext B; simp [flip]
  | cons j l ih =>
    intro c d V
    simp only [chain_cons, Fintype.sum_bool, LinearMap.add_apply, Module.End.mul_apply, add, site_flip, ih]

/-- Letters at any complex points, with two directions each. -/
abbrev Script := List ((ℂ × Bool) × Bool)

/-- **What several instants see of the waves of a script.** They are met in the order `l`. The instant `t` is the number `i t`, and other complex numbers are allowed. The numbers `V` are what the instants see of empty space. -/
noncomputable def look (l : List (Fin n)) (θ : Fin n → ℂ) (V : Sheet n) : Script → Sheet n
  | [] => V
  | ((z, c), d) :: r => chain (fun j => z + θ j) l c d (look l θ V r)

/-- Real instants as complex numbers. -/
noncomputable def times (t : Fin n → ℝ) (j : Fin n) : ℂ := t j * Complex.I

/-- The script on the other side of the plane. -/
def over (w : Script) : Script := w.map fun p => ((-conj p.1.1, !p.2), !p.1.2)

/-- The sign that belongs to it. -/
def signs (w : Script) : ℂ := (w.map fun p => sign p.1.2 * sign p.2).prod

theorem signs_real (w : Script) : conj (signs w) = signs w := by
  induction w with
  | nil => simp [signs]
  | cons p w ih =>
    have : signs (p :: w) = sign p.1.2 * sign p.2 * signs w := by simp [signs]
    have r : ∀ c, conj (sign c) = sign c := fun c => by cases c <;> simp [sign]
    rw [this, map_mul, map_mul, r, r, ih]

/-- **The mirror.** What the instants see of a script is, up to a sign and conjugation, what they see in the opposite order of the script on the other side. -/
theorem look_over (l : List (Fin n)) (nd : l.Nodup) (t : Fin n → ℝ) (V : Sheet n) (w : Script) : look l (times t) V w = signs w • flip (look l.reverse (times t) (flip V) (over w)) := by
  induction w with
  | nil => simp [look, over, signs, flip_flip]
  | cons p w ih =>
    obtain ⟨⟨z, c⟩, d⟩ := p
    have o : over (((z, c), d) :: w) = ((-conj z, !d), !c) :: over w := rfl
    have g : signs (((z, c), d) :: w) = sign c * sign d * signs w := by simp [signs]
    have m : (fun j => z + times t j) = fun j => -conj (-conj z + times t j) := funext fun j => by simp [times]; ring
    rw [look, ih, o, look, chain_flip, g, map_smul, m, chain_turn (fun j => conj (-conj z + times t j)) l nd c d, LinearMap.smul_apply, smul_smul, mul_comm]

#print axioms swap_apply
#print axioms site_apply
#print axioms sign_sign
#print axioms swap_turn
#print axioms site_turn
#print axioms site_commute
#print axioms chain_cons
#print axioms chain_last
#print axioms chain_commute
#print axioms chain_turn
#print axioms flip_flip
#print axioms site_flip
#print axioms chain_flip
#print axioms signs_real
#print axioms look_over
end Trains
