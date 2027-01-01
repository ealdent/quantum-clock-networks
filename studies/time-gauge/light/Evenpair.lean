import Inquanta
import Swings

/- **An atom that is tied to two waves only through a very sharp position.** An atom with two levels is in tune with the wave `l` and exchanges quanta with it, with the strength of real light. A second wave `k` does nothing to the atom. Atom and wave `l` can share one quantum in two ways, and above the cap these have the interaction energies `a` and `-a`. The state `joined` is the sum of both ways, and the second way has `M` quanta more in the wave `k`. If the energies fit, this state never changes (`rests`).

Take any quantity `B` of the atom. Take quanta out of the state on one side and out of `B` times the state on the other side, fewer than `M` of the wave `k` on each side. If no wave is used on both sides, the result is zero, unless nothing is taken out at all (`untied`, `untied_hands`). So no quantity of the atom is tied to a position of the two hands. If both parts of the state have enough quanta of both waves, the same holds when a wave is used on both sides (`untied_all`, `untied_powers`). If the wave `k` is empty in the first part, it does not hold then (`not_all`). With exactly `M` quanta of the wave `k` the level of the atom is tied to the hands, with the size one quarter (`hidden`). All of this is collected in `Hides`. There is such a state for every bound on the number of quanta that are taken out (`there_is`, `there_is_fixed`).

The first half of the file is about matter of any kind with two states `up` and `low`. The second half is about the atom. -/
namespace Evenpair
open scoped InnerProductSpace ComplexConjugate
open ContinuousLinearMap
open OneTime (turn turn_add)
open Inlight (Evolves)
open Stored (only only_inner only_at same at_add at_smul lower_only lower_none)
open Waveclocks (Field energy energy_add energy_one hand take take_at take_add beside beside_at law Alien)
open Truecounts (root)
open Truelight (glow)
open Atomlight (shared shared_one beside_only)
open Travels (hand_pow)
open Swings (half)
open Lawstands (Two level level_inner level_one climb climb_at climb_back beats beats_level beats_cont shared_glow shared_turns sharp_rests true_law)
open Movedatom (upper)

section any
variable {κ : Type*} [Countable κ] {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W] {k l : κ}

omit [Countable κ] in
/-- The wave `l` and the wave `k` are different, so a quantum of the wave `l` is none of the wave `k`. -/
theorem other (kl : k ≠ l) : (Finsupp.single l 1 : κ →₀ ℕ) k = 0 := Finsupp.single_eq_of_ne kl

omit [CompleteSpace W] in
/-- Nothing taken out changes nothing. -/
theorem take_none (v : Field κ W) : take 0 v = v := same fun n => by rw [take_at, add_zero]

omit [Countable κ] [CompleteSpace W] in
/-- The quantity one of the matter changes nothing. -/
theorem beside_one (v : Field κ W) : beside (κ := κ) (1 : W →L[ℂ] W) v = v := same fun n => by rw [beside_at]; rfl

open Classical in
/-- Two states with one pattern each, after quanta are taken out of both. They have something in common only if the patterns that are left are the same. -/
theorem only_pair (c' c u v : κ →₀ ℕ) (x y : W) : ⟪take c' (only u x), take c (only v y)⟫_ℂ = if u + c = v + c' ∧ c' ≤ u ∧ c ≤ v then ⟪x, y⟫_ℂ else 0 := by
  have got : ∀ (c n : κ →₀ ℕ) (w : W), take c (only (n + c) w) = only n w := fun c n w => lower_only (σ := (· + c)) (hσ := add_left_injective c) n w
  have gone : ∀ (c n : κ →₀ ℕ) (w : W), ¬ c ≤ n → take c (only n w) = 0 := fun c n w h => lower_none (σ := (· + c)) (add_left_injective c) (fun m hm => h (by rw [← hm]; exact le_add_self)) w
  by_cases h1 : c' ≤ u
  · by_cases h2 : c ≤ v
    · obtain ⟨a, rfl⟩ : ∃ a, u = a + c' := ⟨u - c', (tsub_add_cancel_of_le h1).symm⟩
      obtain ⟨b, rfl⟩ : ∃ b, v = b + c := ⟨v - c, (tsub_add_cancel_of_le h2).symm⟩
      rw [got, got, only_inner, only_at]
      have e : (a + c' + c = b + c + c' ∧ c' ≤ a + c' ∧ c ≤ b + c) ↔ a = b := ⟨fun h => add_right_cancel (b := c' + c) (by rw [← add_assoc, h.1]; abel), fun h => ⟨by rw [h]; abel, h1, h2⟩⟩
      by_cases ab : a = b
      · rw [if_pos ab, if_pos (e.mpr ab)]
      · rw [if_neg ab, if_neg fun h => ab (e.mp h), inner_zero_right]
    · rw [gone c v y h2, inner_zero_right, if_neg fun h => h2 h.2.2]
  · rw [gone c' u x h1, inner_zero_left, if_neg fun h => h1 h.2.1]

open Classical in
/-- **Two shared states, after quanta are taken out of both.** Each of them has two patterns, so there are four terms. -/
theorem shared_pair (B : W →L[ℂ] W) (x y x' y' : W) (l : κ) (n m c' c : κ →₀ ℕ) : ⟪take c' (shared x y l n), take c (beside B (shared x' y' l m))⟫_ℂ =
    (1 / 2 : ℂ) * ((if n + c = m + c' ∧ c' ≤ n ∧ c ≤ m then ⟪x, B x'⟫_ℂ else 0) + (if n + c = m + Finsupp.single l 1 + c' ∧ c' ≤ n ∧ c ≤ m + Finsupp.single l 1 then ⟪x, B y'⟫_ℂ else 0)
      + ((if n + Finsupp.single l 1 + c = m + c' ∧ c' ≤ n + Finsupp.single l 1 ∧ c ≤ m then ⟪y, B x'⟫_ℂ else 0) + (if n + Finsupp.single l 1 + c = m + Finsupp.single l 1 + c' ∧ c' ≤ n + Finsupp.single l 1 ∧ c ≤ m + Finsupp.single l 1 then ⟪y, B y'⟫_ℂ else 0))) := by
  have r : conj (((√2 : ℝ) : ℂ)⁻¹) = ((√2 : ℝ) : ℂ)⁻¹ := by rw [map_inv₀, Complex.conj_ofReal]
  rw [shared, shared]
  simp only [map_smul, map_add, beside_only, inner_smul_left, inner_smul_right, inner_add_left, inner_add_right, only_pair, r]
  rw [← mul_add, ← mul_assoc, half]
  ring

open Classical in
/-- If the numbers of quanta of the wave `k` that are left do not agree, two shared states of the wave `l` have nothing in common. -/
theorem apart (kl : k ≠ l) (B : W →L[ℂ] W) (x y x' y' : W) {n m c' c : κ →₀ ℕ} (ne : n k + c k ≠ m k + c' k) : ⟪take c' (shared x y l n), take c (beside B (shared x' y' l m))⟫_ℂ = 0 := by
  have o := other kl
  rw [shared_pair, if_neg, if_neg, if_neg, if_neg]
  · ring
  all_goals
    intro h
    have e := DFunLike.congr_fun h.1 k
    simp only [Finsupp.add_apply, o] at e
    omega

open Classical in
/-- One shared state on both sides. Either the same quanta are taken out on both sides, or one quantum more of the wave `l` on one side. -/
theorem alike (B : W →L[ℂ] W) (x y x' y' : W) (l : κ) (n c' c : κ →₀ ℕ) : ⟪take c' (shared x y l n), take c (beside B (shared x' y' l n))⟫_ℂ =
    (1 / 2 : ℂ) * ((if c = c' ∧ c ≤ n then ⟪x, B x'⟫_ℂ else 0) + (if c = c' + Finsupp.single l 1 ∧ c' ≤ n then ⟪x, B y'⟫_ℂ else 0) + ((if c' = c + Finsupp.single l 1 ∧ c ≤ n then ⟪y, B x'⟫_ℂ else 0) + (if c = c' ∧ c ≤ n + Finsupp.single l 1 then ⟪y, B y'⟫_ℂ else 0))) := by
  have a1 : (n + c = n + c' ∧ c' ≤ n ∧ c ≤ n) ↔ (c = c' ∧ c ≤ n) := ⟨fun h => ⟨add_left_cancel h.1, h.2.2⟩, fun h => ⟨by rw [h.1], h.1 ▸ h.2, h.2⟩⟩
  have a2 : (n + c = n + Finsupp.single l 1 + c' ∧ c' ≤ n ∧ c ≤ n + Finsupp.single l 1) ↔ (c = c' + Finsupp.single l 1 ∧ c' ≤ n) :=
    ⟨fun h => ⟨add_left_cancel (a := n) (by rw [h.1]; abel), h.2.1⟩, fun h => ⟨by rw [h.1]; abel, h.2, by rw [h.1]; exact add_le_add_right h.2 _⟩⟩
  have a3 : (n + Finsupp.single l 1 + c = n + c' ∧ c' ≤ n + Finsupp.single l 1 ∧ c ≤ n) ↔ (c' = c + Finsupp.single l 1 ∧ c ≤ n) :=
    ⟨fun h => ⟨add_left_cancel (a := n) (by rw [← h.1]; abel), h.2.2⟩, fun h => ⟨by rw [h.1]; abel, by rw [h.1]; exact add_le_add_right h.2 _, h.2⟩⟩
  have a4 : (n + Finsupp.single l 1 + c = n + Finsupp.single l 1 + c' ∧ c' ≤ n + Finsupp.single l 1 ∧ c ≤ n + Finsupp.single l 1) ↔ (c = c' ∧ c ≤ n + Finsupp.single l 1) := ⟨fun h => ⟨add_left_cancel h.1, h.2.2⟩, fun h => ⟨by rw [h.1], h.1 ▸ h.2, h.2⟩⟩
  rw [shared_pair]
  simp only [a1, a2, a3, a4]

/-- Two shared states with different patterns, and what is taken out makes up for the difference. -/
theorem meet (B : W →L[ℂ] W) (x y x' y' : W) (l : κ) {n m c' c : κ →₀ ℕ} (h : n + c = m + c') (h1 : c' ≤ n) (h2 : c ≤ m) : ⟪take c' (shared x y l n), take c (beside B (shared x' y' l m))⟫_ℂ = (1 / 2 : ℂ) * (⟪x, B x'⟫_ℂ + ⟪y, B y'⟫_ℂ) := by
  classical
  have el : (Finsupp.single l 1 : κ →₀ ℕ) l = 1 := Finsupp.single_eq_same
  have n2 : ¬ (n + c = m + Finsupp.single l 1 + c' ∧ c' ≤ n ∧ c ≤ m + Finsupp.single l 1) := fun g => by
    have e := DFunLike.congr_fun (h.symm.trans g.1) l
    simp only [Finsupp.add_apply, el] at e
    omega
  have n3 : ¬ (n + Finsupp.single l 1 + c = m + c' ∧ c' ≤ n + Finsupp.single l 1 ∧ c ≤ m) := fun g => by
    have e := DFunLike.congr_fun g.1 l
    have e' := DFunLike.congr_fun h l
    simp only [Finsupp.add_apply, el] at e e'
    omega
  rw [shared_pair, if_pos ⟨h, h1, h2⟩, if_neg n2, if_neg n3, if_pos ⟨by rw [add_right_comm, h, add_right_comm], h1.trans le_self_add, h2.trans le_self_add⟩]
  ring

/-- **One way of sharing alone is tied to the hand of its wave.** This is the size of the tie. -/
theorem one_part (B : W →L[ℂ] W) (x y : W) (l : κ) (n : κ →₀ ℕ) : ⟪shared x y l n, hand l (beside B (shared x y l n))⟫_ℂ = ⟪x, B y⟫_ℂ / 2 := by
  classical
  have el : (Finsupp.single l 1 : κ →₀ ℕ) l = 1 := Finsupp.single_eq_same
  have n1 : ¬ ((Finsupp.single l 1 : κ →₀ ℕ) = 0 ∧ Finsupp.single l 1 ≤ n) := fun g => by simpa [el] using DFunLike.congr_fun g.1 l
  have n3 : ¬ ((0 : κ →₀ ℕ) = Finsupp.single l 1 + Finsupp.single l 1 ∧ Finsupp.single l 1 ≤ n) := fun g => by simpa [el] using DFunLike.congr_fun g.1 l
  have n4 : ¬ ((Finsupp.single l 1 : κ →₀ ℕ) = 0 ∧ Finsupp.single l 1 ≤ n + Finsupp.single l 1) := fun g => n1 ⟨g.1, by rw [g.1]; exact zero_le _⟩
  have h := alike B x y x y l n 0 (Finsupp.single l 1)
  rw [take_none, if_neg n1, if_pos ⟨(zero_add _).symm, zero_le _⟩, if_neg n3, if_neg n4] at h
  rw [Travels.hand_take, h]
  ring

variable {up low : W} {p q : κ →₀ ℕ}

/-- **The state.** The matter has the two states `up` and `low`. In the first part of the state the matter and the wave `l` share one quantum beside the quanta `p`. In the second part they share it in the other way beside the quanta `q`. -/
noncomputable def joined (up low : W) (l : κ) (p q : κ →₀ ℕ) : Field κ W := ((√2 : ℝ) : ℂ)⁻¹ • (shared up low l p + shared up (-low) l q)

omit [CompleteSpace W] in
/-- The state has four terms, one for each pair of its two parts. -/
theorem split (B : W →L[ℂ] W) (l : κ) (p q c' c : κ →₀ ℕ) : ⟪take c' (joined up low l p q), take c (beside B (joined up low l p q))⟫_ℂ =
    (1 / 2 : ℂ) * (⟪take c' (shared up low l p), take c (beside B (shared up low l p))⟫_ℂ + ⟪take c' (shared up low l p), take c (beside B (shared up (-low) l q))⟫_ℂ
      + (⟪take c' (shared up (-low) l q), take c (beside B (shared up low l p))⟫_ℂ + ⟪take c' (shared up (-low) l q), take c (beside B (shared up (-low) l q))⟫_ℂ)) := by
  have r : conj (((√2 : ℝ) : ℂ)⁻¹) = ((√2 : ℝ) : ℂ)⁻¹ := by rw [map_inv₀, Complex.conj_ofReal]
  rw [joined]
  simp only [map_smul, map_add, inner_smul_left, inner_smul_right, inner_add_left, inner_add_right, r]
  rw [← mul_add, ← mul_assoc, half]
  ring

open Classical in
/-- **No quantity of the matter is tied to the two waves, short of `M` quanta.** The second part of the state has at least `M` quanta more in the wave `k` than the first one. Take the quanta `c'` out of the state and the quanta `c` out of `B` times the state, with no wave in both, and fewer than `M` quanta of the wave `k`. What the two have in common is zero, unless nothing is taken out. Then it is the mean of `B` over the two states of the matter. The patterns `c` and `c'` can contain any waves. -/
theorem untied (kl : k ≠ l) {M : ℕ} (far : p k + M ≤ q k) (B : W →L[ℂ] W) {c c' : κ →₀ ℕ} (alien : Alien c c') (hc : c k < M) (hc' : c' k < M) :
    ⟪take c' (joined up low l p q), take c (beside B (joined up low l p q))⟫_ℂ = if c = 0 ∧ c' = 0 then (⟪up, B up⟫_ℂ + ⟪low, B low⟫_ℂ) / 2 else 0 := by
  classical
  have el : (Finsupp.single l 1 : κ →₀ ℕ) l = 1 := Finsupp.single_eq_same
  have z1 : c = c' → c = 0 ∧ c' = 0 := fun h => by
    have c0 : c = 0 := Finsupp.ext fun j => by
      rcases alien j with h' | h'
      · exact h'
      · rw [h]; exact h'
    exact ⟨c0, h.symm.trans c0⟩
  have z2 : c = c' + Finsupp.single l 1 → c' = 0 := fun h => Finsupp.ext fun j => by
    rcases alien j with h' | h'
    · have e := DFunLike.congr_fun h j
      rw [Finsupp.add_apply, h'] at e
      show c' j = 0
      omega
    · exact h'
  have z3 : c' = c + Finsupp.single l 1 → c = 0 := fun h => Finsupp.ext fun j => by
    rcases alien j with h' | h'
    · exact h'
    · have e := DFunLike.congr_fun h j
      rw [Finsupp.add_apply, h'] at e
      show c j = 0
      omega
  have A : ∀ n : κ →₀ ℕ, (c = c' ∧ c ≤ n) ↔ (c = 0 ∧ c' = 0) := fun n => ⟨fun h => z1 h.1, fun h => ⟨h.1.trans h.2.symm, by rw [h.1]; exact zero_le _⟩⟩
  have B1 : ∀ n : κ →₀ ℕ, (c = c' + Finsupp.single l 1 ∧ c' ≤ n) ↔ c = c' + Finsupp.single l 1 := fun n => ⟨fun h => h.1, fun h => ⟨h, by rw [z2 h]; exact zero_le _⟩⟩
  have C1 : ∀ n : κ →₀ ℕ, (c' = c + Finsupp.single l 1 ∧ c ≤ n) ↔ c' = c + Finsupp.single l 1 := fun n => ⟨fun h => h.1, fun h => ⟨h, by rw [z3 h]; exact zero_le _⟩⟩
  have ne1 : p k + c k ≠ q k + c' k := by omega
  have ne2 : q k + c k ≠ p k + c' k := by omega
  rw [split, apart kl B _ _ _ _ ne1, apart kl B _ _ _ _ ne2, alike, alike]
  simp only [A, B1, C1, map_neg, inner_neg_left, inner_neg_right, neg_neg]
  split_ifs <;> ring

/-- **The same, written with the hands of the two waves.** Take `r` quanta of the wave `l` and `s < M` quanta of the wave `k`, both on one side or one on each side. -/
theorem untied_hands (kl : k ≠ l) {M : ℕ} (far : p k + M ≤ q k) (B : W →L[ℂ] W) (r : ℕ) {s : ℕ} (hs : s < M) :
    (⟪joined up low l p q, (hand l ^ r) ((hand k ^ s) (beside B (joined up low l p q)))⟫_ℂ = if r = 0 ∧ s = 0 then (⟪up, B up⟫_ℂ + ⟪low, B low⟫_ℂ) / 2 else 0) ∧
    (⟪(hand l ^ r) ((hand k ^ s) (joined up low l p q)), beside B (joined up low l p q)⟫_ℂ = if r = 0 ∧ s = 0 then (⟪up, B up⟫_ℂ + ⟪low, B low⟫_ℂ) / 2 else 0) ∧
    (⟪(hand k ^ s) (joined up low l p q), (hand l ^ r) (beside B (joined up low l p q))⟫_ℂ = if r = 0 ∧ s = 0 then (⟪up, B up⟫_ℂ + ⟪low, B low⟫_ℂ) / 2 else 0) ∧
    (⟪(hand l ^ r) (joined up low l p q), (hand k ^ s) (beside B (joined up low l p q))⟫_ℂ = if r = 0 ∧ s = 0 then (⟪up, B up⟫_ℂ + ⟪low, B low⟫_ℂ) / 2 else 0) := by
  classical
  have M0 : 0 < M := Nat.zero_lt_of_lt hs
  have o := other kl
  have lk : (Finsupp.single k s : κ →₀ ℕ) k = s := Finsupp.single_eq_same
  have ll : (Finsupp.single l r : κ →₀ ℕ) k = 0 := Finsupp.single_eq_of_ne kl
  have both : ∀ v : Field κ W, (hand l ^ r) ((hand k ^ s) v) = take (Finsupp.single l r + Finsupp.single k s) v := fun v => by rw [hand_pow, hand_pow, ← take_add]; rfl
  have zl : (Finsupp.single l r : κ →₀ ℕ) = 0 ↔ r = 0 := Finsupp.single_eq_zero
  have zk : (Finsupp.single k s : κ →₀ ℕ) = 0 ↔ s = 0 := Finsupp.single_eq_zero
  have zb : (Finsupp.single l r + Finsupp.single k s : κ →₀ ℕ) = 0 ↔ r = 0 ∧ s = 0 := by rw [add_eq_zero, zl, zk]
  have none : ∀ c : κ →₀ ℕ, Alien c 0 := fun c j => Or.inr rfl
  have lk' : Alien (Finsupp.single l r : κ →₀ ℕ) (Finsupp.single k s) := fun j => by
    by_cases e : j = l
    · right; rw [e]; exact Finsupp.single_eq_of_ne kl.symm
    · left; exact Finsupp.single_eq_of_ne e
  have bk : (Finsupp.single l r + Finsupp.single k s : κ →₀ ℕ) k < M := by rw [Finsupp.add_apply, ll, lk, zero_add]; exact hs
  have a1 := untied (up := up) (low := low) (l := l) kl far B (none (Finsupp.single l r + Finsupp.single k s)) bk M0
  have a2 := untied (up := up) (low := low) (l := l) kl far B (none (Finsupp.single l r + Finsupp.single k s)).symm M0 bk
  have a3 := untied (up := up) (low := low) (l := l) kl far B lk' (by rw [ll]; exact M0) (by rw [lk]; exact hs)
  have a4 := untied (up := up) (low := low) (l := l) kl far B lk'.symm (by rw [lk]; exact hs) (by rw [ll]; exact M0)
  rw [take_none] at a1 a2
  rw [both, both, hand_pow, hand_pow, a1, a2, a3, a4]
  exact ⟨if_congr (by rw [zb]; simp) rfl rfl, if_congr (by rw [zb]; simp) rfl rfl, if_congr (by rw [zl, zk]) rfl rfl, if_congr (by rw [zl, zk, and_comm]) rfl rfl⟩

open Classical in
/-- **With enough quanta in both parts, a wave can be used on both sides.** Both parts of the state contain the quanta `c` and `c'`. Then what is in common is zero unless the same quanta are taken out on both sides, and then it is the mean of `B` over the two states of the matter. -/
theorem untied_all (kl : k ≠ l) {M : ℕ} (far : p k + M ≤ q k) (B : W →L[ℂ] W) {c c' : κ →₀ ℕ} (hc : c k < M) (hc' : c' k < M) (cp : c ≤ p) (cq : c ≤ q) (cp' : c' ≤ p) (cq' : c' ≤ q) :
    ⟪take c' (joined up low l p q), take c (beside B (joined up low l p q))⟫_ℂ = if c = c' then (⟪up, B up⟫_ℂ + ⟪low, B low⟫_ℂ) / 2 else 0 := by
  have ne1 : p k + c k ≠ q k + c' k := by omega
  have ne2 : q k + c k ≠ p k + c' k := by omega
  rw [split, apart kl B _ _ _ _ ne1, apart kl B _ _ _ _ ne2, alike, alike]
  simp only [cp, cq, cp', cq', cp.trans le_self_add, cq.trans le_self_add, and_true, map_neg, inner_neg_left, inner_neg_right, neg_neg]
  split_ifs <;> ring

omit [Countable κ] in
/-- Quanta of the two waves are in a pattern if the pattern has that many of each. -/
theorem fits (kl : k ≠ l) {r s : ℕ} {n : κ →₀ ℕ} (hr : r ≤ n l) (hs : s ≤ n k) : Finsupp.single l r + Finsupp.single k s ≤ n := fun j => by
  rw [Finsupp.add_apply]
  by_cases e : j = l
  · rw [e, Finsupp.single_eq_same, Finsupp.single_eq_of_ne kl.symm, add_zero]; exact hr
  · by_cases e' : j = k
    · rw [e', Finsupp.single_eq_same, Finsupp.single_eq_of_ne kl, zero_add]; exact hs
    · rw [Finsupp.single_eq_of_ne e, Finsupp.single_eq_of_ne e', add_zero]; exact Nat.zero_le _

/-- **The same, written with the hands.** Any powers of the two hands on both sides, as long as both parts of the state have that many quanta and fewer than `M` of the wave `k` are taken out. -/
theorem untied_powers (kl : k ≠ l) {M : ℕ} (far : p k + M ≤ q k) (B : W →L[ℂ] W) {r s r' s' : ℕ} (hs : s < M) (hs' : s' < M) (rp : r ≤ p l) (rq : r ≤ q l) (sp : s ≤ p k) (rp' : r' ≤ p l) (rq' : r' ≤ q l) (sp' : s' ≤ p k) :
    ⟪(hand l ^ r') ((hand k ^ s') (joined up low l p q)), (hand l ^ r) ((hand k ^ s) (beside B (joined up low l p q)))⟫_ℂ = if r = r' ∧ s = s' then (⟪up, B up⟫_ℂ + ⟪low, B low⟫_ℂ) / 2 else 0 := by
  classical
  have both : ∀ (r s : ℕ) (v : Field κ W), (hand l ^ r) ((hand k ^ s) v) = take (Finsupp.single l r + Finsupp.single k s) v := fun r s v => by rw [hand_pow, hand_pow, ← take_add]; rfl
  have at_k : ∀ r s : ℕ, (Finsupp.single l r + Finsupp.single k s : κ →₀ ℕ) k = s := fun r s => by rw [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.single_eq_of_ne kl, zero_add]
  have at_l : ∀ r s : ℕ, (Finsupp.single l r + Finsupp.single k s : κ →₀ ℕ) l = r := fun r s => by rw [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.single_eq_of_ne kl.symm, add_zero]
  have e : (Finsupp.single l r + Finsupp.single k s : κ →₀ ℕ) = Finsupp.single l r' + Finsupp.single k s' ↔ r = r' ∧ s = s' :=
    ⟨fun h => ⟨by have := DFunLike.congr_fun h l; rwa [at_l, at_l] at this, by have := DFunLike.congr_fun h k; rwa [at_k, at_k] at this⟩, fun h => by rw [h.1, h.2]⟩
  rw [both, both, untied_all kl far B (by rw [at_k]; exact hs) (by rw [at_k]; exact hs') (fits kl rp sp) (fits kl rq (by omega)) (fits kl rp' sp') (fits kl rq' (by omega))]
  exact if_congr e rfl rfl

/-- **Without enough quanta this is false.** Let the wave `k` be empty in the first part of the state and not in the second. Take one quantum of the wave `k` out on both sides, and one of the wave `l` on one side. Then only the second part is left, and one part alone is tied to the hand of the wave `l` (`one_part`). For an atom and the step up, `B = climb 1`, this is minus one quarter. -/
theorem not_all (kl : k ≠ l) (empty : p k = 0) (some : q k ≠ 0) (B : W →L[ℂ] W) : ⟪hand k (joined up low l p q), hand l (hand k (beside B (joined up low l p q)))⟫_ℂ = -⟪up, B low⟫_ℂ / 4 := by
  classical
  have o := other kl
  have el : (Finsupp.single l 1 : κ →₀ ℕ) l = 1 := Finsupp.single_eq_same
  have ek : (Finsupp.single k 1 : κ →₀ ℕ) k = 1 := Finsupp.single_eq_same
  have kl' : (Finsupp.single k 1 : κ →₀ ℕ) l = 0 := Finsupp.single_eq_of_ne kl.symm
  have ne : (Finsupp.single k 1 + Finsupp.single l 1 : κ →₀ ℕ) ≠ Finsupp.single k 1 := fun h => by simpa [el, kl'] using DFunLike.congr_fun h l
  have ne' : (Finsupp.single k 1 : κ →₀ ℕ) ≠ Finsupp.single k 1 + Finsupp.single l 1 + Finsupp.single l 1 := fun h => by simpa [el, kl'] using DFunLike.congr_fun h l
  have np : ¬ (Finsupp.single k 1 : κ →₀ ℕ) ≤ p := fun h => by have := h k; rw [ek, empty] at this; omega
  have yq : (Finsupp.single k 1 : κ →₀ ℕ) ≤ q := fun j => by
    by_cases e : j = k
    · rw [e, ek]; exact Nat.one_le_iff_ne_zero.mpr some
    · rw [Finsupp.single_eq_of_ne e]; exact Nat.zero_le _
  have both : ∀ v : Field κ W, hand l (hand k v) = take (Finsupp.single k 1 + Finsupp.single l 1) v := fun v => by rw [Travels.hand_take, Travels.hand_take, add_comm, ← take_add]; rfl
  have q1 : 1 ≤ q k := Nat.one_le_iff_ne_zero.mpr some
  have ne1 : p k + (Finsupp.single k 1 + Finsupp.single l 1 : κ →₀ ℕ) k ≠ q k + (Finsupp.single k 1 : κ →₀ ℕ) k := by rw [Finsupp.add_apply, ek, o, empty]; omega
  have ne2 : q k + (Finsupp.single k 1 + Finsupp.single l 1 : κ →₀ ℕ) k ≠ p k + (Finsupp.single k 1 : κ →₀ ℕ) k := by rw [Finsupp.add_apply, ek, o, empty]; omega
  rw [both, Travels.hand_take, split, apart kl B _ _ _ _ ne1, apart kl B _ _ _ _ ne2, alike, alike]
  simp only [ne, ne', np, yq, false_and, and_false, and_true, if_false, if_true, map_neg, inner_neg_right]
  ring

/-- **With exactly the missing quanta the tie shows.** What is taken out on the two sides makes up for the difference of the two parts of the state. Then what is in common is a quarter of the difference of `B` in the two states of the matter. -/
theorem hidden_any (kl : k ≠ l) (B : W →L[ℂ] W) {c c' : κ →₀ ℕ} (h : p + c = q + c') (h1 : c' ≤ p) (h2 : c ≤ q) (hk : c k ≠ c' k) : ⟪take c' (joined up low l p q), take c (beside B (joined up low l p q))⟫_ℂ = (⟪up, B up⟫_ℂ - ⟪low, B low⟫_ℂ) / 4 := by
  classical
  have o := other kl
  have e := DFunLike.congr_fun h k
  simp only [Finsupp.add_apply] at e
  have n1 : c ≠ c' := fun g => hk (by rw [g])
  have n2 : c ≠ c' + Finsupp.single l 1 := fun g => hk (by rw [g, Finsupp.add_apply, o, add_zero])
  have n3 : c' ≠ c + Finsupp.single l 1 := fun g => hk (by rw [g, Finsupp.add_apply, o, add_zero])
  have ne : q k + c k ≠ p k + c' k := by omega
  rw [split, alike, alike, meet B _ _ _ _ l h h1 h2, apart kl B _ _ _ _ ne]
  simp only [n1, n2, n3, false_and, if_false, map_neg, inner_neg_left, inner_neg_right, neg_neg]
  ring

/-- **The state has the length one**, if its second part has more quanta of the wave `k` than the first one. -/
theorem joined_one (hu : ‖up‖ = 1) (hl : ‖low‖ = 1) (kl : k ≠ l) (far : p k < q k) : ‖joined up low l p q‖ = 1 := by
  have h := untied (up := up) (low := low) (l := l) (M := 1) kl far 1 (c := 0) (c' := 0) (fun _ => Or.inl rfl) zero_lt_one zero_lt_one
  have uu : ⟪up, up⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hu]; norm_num
  have ll : ⟪low, low⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hl]; norm_num
  rw [take_none, take_none, beside_one, if_pos ⟨rfl, rfl⟩, ContinuousLinearMap.one_apply, ContinuousLinearMap.one_apply, uu, ll] at h
  have h' : ((‖joined up low l p q‖ ^ 2 : ℝ) : ℂ) = ((1 : ℝ) : ℂ) := by
    rw [Complex.ofReal_one, ← show ⟪joined up low l p q, joined up low l p q⟫_ℂ = 1 by rw [h]; norm_num, inner_self_eq_norm_sq_to_K]
    norm_cast
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp (Complex.ofReal_injective h')

omit [Countable κ] [CompleteSpace W] in
/-- The state has only four patterns of quanta. -/
theorem joined_at (n : κ →₀ ℕ) (h : joined up low l p q n ≠ 0) : n = p ∨ n = p + Finsupp.single l 1 ∨ n = q ∨ n = q + Finsupp.single l 1 := by
  classical
  by_contra g
  push_neg at g
  refine h ?_
  rw [joined, at_smul, at_add, shared, shared, at_smul, at_smul, at_add, at_add, only_at, only_at, only_at, only_at, if_neg g.1, if_neg g.2.1, if_neg g.2.2.1, if_neg g.2.2.2, add_zero, smul_zero, add_zero, smul_zero]

/-- **The same, written with the hands.** The first part of the state has `d` quanta more in the wave `l`, and the second part has `M` quanta more in the wave `k`. Take `d` quanta of the wave `l` out on one side and `M` quanta of the wave `k` on the other. -/
theorem hidden_hands (kl : k ≠ l) (B : W →L[ℂ] W) (x : κ →₀ ℕ) (d : ℕ) {M : ℕ} (M0 : M ≠ 0) :
    ⟪(hand l ^ d) (joined up low l (x + Finsupp.single l d) (x + Finsupp.single k M)), (hand k ^ M) (beside B (joined up low l (x + Finsupp.single l d) (x + Finsupp.single k M)))⟫_ℂ = (⟪up, B up⟫_ℂ - ⟪low, B low⟫_ℂ) / 4 := by
  have hk : (Finsupp.single k M : κ →₀ ℕ) k ≠ (Finsupp.single l d : κ →₀ ℕ) k := by rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne kl]; exact M0
  rw [hand_pow, hand_pow, hidden_any kl B (add_right_comm _ _ _) le_add_self le_add_self hk]

open Classical in
/-- **A state that hides its tie.** The matter has the states `up` and `low`, and `B` is any quantity of it. In the state `Φ` no such quantity is tied to the hands of the waves `k` and `l`, as long as at most `S` quanta of the wave `k` are taken out. At the power `d` of the hand of the wave `l` and the power `M` of the hand of the wave `k` there is a tie. -/
structure Hides (k l : κ) (up low : W) (Φ : Field κ W) (S M d : ℕ) : Prop where
  /-- The state has the length one. -/
  one : ‖Φ‖ = 1
  /-- Quanta are taken out on both sides, with no wave on both. The patterns `c` and `c'` can contain any waves and any number of quanta of the wave `l`. -/
  untied : ∀ (B : W →L[ℂ] W) (c c' : κ →₀ ℕ), Alien c c' → c k ≤ S → c' k ≤ S → ⟪take c' Φ, take c (beside B Φ)⟫_ℂ = if c = 0 ∧ c' = 0 then (⟪up, B up⟫_ℂ + ⟪low, B low⟫_ℂ) / 2 else 0
  /-- Any powers up to `S` of the two hands on both sides. -/
  powers : ∀ (B : W →L[ℂ] W) (r s r' s' : ℕ), r ≤ S → s ≤ S → r' ≤ S → s' ≤ S → ⟪(hand l ^ r') ((hand k ^ s') Φ), (hand l ^ r) ((hand k ^ s) (beside B Φ))⟫_ℂ = if r = r' ∧ s = s' then (⟪up, B up⟫_ℂ + ⟪low, B low⟫_ℂ) / 2 else 0
  /-- The tie: a quarter of the difference of `B` in the two states of the matter. -/
  tied : ∀ B : W →L[ℂ] W, ⟪(hand l ^ d) Φ, (hand k ^ M) (beside B Φ)⟫_ℂ = (⟪up, B up⟫_ℂ - ⟪low, B low⟫_ℂ) / 4

/-- **The state hides its tie up to `S` quanta**, if both of its parts have at least `S` quanta of each of the two waves and the second part has `M > S` quanta more of the wave `k`. -/
theorem hides (hu : ‖up‖ = 1) (hl : ‖low‖ = 1) (kl : k ≠ l) {x : κ →₀ ℕ} {S M : ℕ} (Sk : S ≤ x k) (Sl : S ≤ x l) (SM : S < M) (d : ℕ) : Hides k l up low (joined up low l (x + Finsupp.single l d) (x + Finsupp.single k M)) S M d := by
  have pk : (x + Finsupp.single l d) k = x k := by rw [Finsupp.add_apply, Finsupp.single_eq_of_ne kl, add_zero]
  have pl : (x + Finsupp.single l d) l = x l + d := by rw [Finsupp.add_apply, Finsupp.single_eq_same]
  have qk : (x + Finsupp.single k M) k = x k + M := by rw [Finsupp.add_apply, Finsupp.single_eq_same]
  have ql : (x + Finsupp.single k M) l = x l := by rw [Finsupp.add_apply, Finsupp.single_eq_of_ne kl.symm, add_zero]
  have far : (x + Finsupp.single l d) k + M ≤ (x + Finsupp.single k M) k := by rw [pk, qk]
  exact ⟨joined_one hu hl kl (by rw [pk, qk]; omega), fun B c c' alien hc hc' => untied kl far B alien (by omega) (by omega),
    fun B r s r' s' hr hs hr' hs' => untied_powers kl far B (by omega) (by omega) (by rw [pl]; omega) (by rw [ql]; omega) (by rw [pk]; omega) (by rw [pl]; omega) (by rw [ql]; omega) (by rw [pk]; omega), fun B => hidden_hands kl B x d (by omega)⟩

variable {f : κ → ℝ} {a e : ℝ} {N : κ → ℕ} {g : κ → W →L[ℂ] W} {does : W →L[ℂ] W} {s : Finset κ} {R : ℝ → W ≃ₗᵢ[ℂ] W} {U : ℝ → Field κ W ≃ₗᵢ[ℂ] Field κ W}

/-- Waves that do nothing to the matter can be left out of the interaction. -/
theorem glow_only (hl : l ∈ s) (gl : g l = does) (others : ∀ j ∈ s, j ≠ l → g j = 0) : glow g N s = glow (fun _ => does) N {l} := by
  have z : beside (κ := κ) (0 : W →L[ℂ] W) = 0 := ContinuousLinearMap.ext fun x => same fun n => by
    have o := at_smul (0 : ℂ) (0 : Field κ W) n
    rw [zero_smul, zero_smul] at o
    rw [beside_at, ContinuousLinearMap.zero_apply, ContinuousLinearMap.zero_apply, o]
  rw [glow, glow, Finset.sum_singleton, ← gl]
  exact Finset.sum_eq_single_of_mem l hl fun j hj jl => by rw [others j hj jl, z, zero_mul, map_zero, add_zero]

/-- **The state never changes, for matter of any kind and any numbers of quanta.** The matter is in tune with the wave `l`: its state `up` has the energy of one quantum more than its state `low`. It goes up when it takes a quantum of the wave `l` and down when it gives one back, with the strength `a`, and the other waves of the interaction do nothing to it. The two parts of the state have the interaction energies `a` and `-a`, times the strength of the wave. If the energies of the quanta make up for the difference, the law only turns the state. -/
theorem rests_any (g1 : does low = (a : ℂ) • up) (g2 : does up = 0) (g3 : adjoint does up = (a : ℂ) • low) (g4 : adjoint does low = 0) (r1 : ∀ t, R t up = turn (-(e + f l) * t) • up) (r2 : ∀ t, R t low = turn (-e * t) • low)
    (hU : Evolves (law f R) U fun _ => glow g N s) (hl : l ∈ s) (gl : g l = does) (others : ∀ j ∈ s, j ≠ l → g j = 0) (fit : energy f p + a * root (N l) (p l + 1) = energy f q - a * root (N l) (q l + 1)) (t : ℝ) :
    U t (joined up low l p q) = turn (-(energy f p + e + f l + a * root (N l) (p l + 1)) * t) • joined up low l p q := by
  rw [glow_only hl gl others] at hU
  have r2' : ∀ t, R t (-low) = turn (-e * t) • -low := fun t => by rw [map_neg, r2, smul_neg]
  have s1 := shared_glow (κ := κ) (k := l) g1 g2 g3 g4 N p
  have s2 := shared_glow (κ := κ) (k := l) (up := up) (low := -low) (a := -a) (g := does) (by rw [map_neg, g1, Complex.ofReal_neg, neg_smul]) g2 (by rw [g3, Complex.ofReal_neg, neg_smul, smul_neg, neg_neg]) (by rw [map_neg, g4, neg_zero]) N q
  have t1 := sharp_rests hU s1 (p := fun t => turn (-(energy f p + e + f l) * t)) (fun t => shared_turns r1 r2 p t) t
  have t2 := sharp_rests hU s2 (p := fun t => turn (-(energy f q + e + f l) * t)) (fun t => shared_turns r1 r2' q t) t
  have e1 : -(energy f p + e + f l) * t + -(a * root (N l) (p l + 1)) * t = -(energy f p + e + f l + a * root (N l) (p l + 1)) * t := by ring
  have e2 : -(energy f q + e + f l) * t + -(-a * root (N l) (q l + 1)) * t = -(energy f p + e + f l + a * root (N l) (p l + 1)) * t := by
    rw [show energy f q = energy f p + a * root (N l) (p l + 1) + a * root (N l) (q l + 1) by linarith]
    ring
  rw [joined, map_smul, map_add, t1, t2, ← turn_add, ← turn_add, e1, e2, ← smul_add, smul_comm]

end any

section atom
variable {κ : Type*} [Countable κ] {f : κ → ℝ} {k l : κ} {p q : κ →₀ ℕ}

/-- The level `true` is up and the level `false` is not. -/
theorem upper_level : upper (level true) = level true ∧ upper (level false) = 0 := by
  rw [upper, Friedmann.step_at, Friedmann.step_at, level_inner, level_inner, if_pos rfl, if_neg (by decide), one_smul, zero_smul]
  exact ⟨rfl, rfl⟩

/-- **The level of the atom is tied to the two hands at the power `M`.** The first part of the state has `d` quanta more in the wave `l`, and the second part has `M` quanta more in the wave `k`. Take `d` quanta of the wave `l` out on one side and `M` quanta of the wave `k` on the other. For the question whether the atom is up the result is one quarter. -/
theorem hidden (kl : k ≠ l) (x : κ →₀ ℕ) (d : ℕ) {M : ℕ} (M0 : M ≠ 0) : ⟪(hand l ^ d) (joined (level true) (level false) l (x + Finsupp.single l d) (x + Finsupp.single k M)), (hand k ^ M) (beside upper (joined (level true) (level false) l (x + Finsupp.single l d) (x + Finsupp.single k M)))⟫_ℂ = 1 / 4 := by
  rw [hidden_hands kl upper x d M0, upper_level.1, upper_level.2, level_inner, if_pos rfl, inner_zero_right]
  norm_num

/-- **The chance to find the atom up is one half.** -/
theorem even_chance (kl : k ≠ l) (far : p k < q k) : ⟪joined (level true) (level false) l p q, beside upper (joined (level true) (level false) l p q)⟫_ℂ = 1 / 2 := by
  have h := untied (up := level true) (low := level false) (l := l) (M := 1) kl far upper (c := 0) (c' := 0) (fun _ => Or.inl rfl) zero_lt_one zero_lt_one
  rw [take_none, take_none, if_pos ⟨rfl, rfl⟩, upper_level.1, upper_level.2, level_inner, if_pos rfl, inner_zero_right] at h
  rw [h]
  norm_num

/-- Above the cap the strength of a wave is one. -/
theorem root_full {N m : ℕ} (N0 : N ≠ 0) (h : N ≤ m) : root N m = 1 := by
  have N1 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr N0
  rw [root, min_eq_right h, div_self N1, Real.sqrt_one]

variable {ω a : ℝ} {N : κ → ℕ} {g : κ → Two →L[ℂ] Two} {s : Finset κ} {U : ℝ → Field κ Two ≃ₗᵢ[ℂ] Field κ Two}

/-- **The state never changes.** The atom is in tune with the wave `l` and exchanges quanta with it, with the strength `a` of real light, and the other waves of the interaction do nothing to it. Both parts of the state have enough quanta of the wave `l` to be above the cap, so the interaction energies are `a` and `-a`. The energies of the quanta differ by `2 a`. -/
theorem rests (hU : Evolves (law f (beats ω)) U fun _ => glow g N s) (hl : l ∈ s) (gl : g l = climb a) (others : ∀ j ∈ s, j ≠ l → g j = 0) (tuned : f l = ω) (N0 : N l ≠ 0) (hp : N l ≤ p l + 1) (hq : N l ≤ q l + 1) (fit : energy f p + a = energy f q - a) (t : ℝ) :
    U t (joined (level true) (level false) l p q) = turn (-(energy f p + f l + a) * t) • joined (level true) (level false) l p q := by
  have fit' : energy f p + a * root (N l) (p l + 1) = energy f q - a * root (N l) (q l + 1) := by rw [root_full N0 hp, root_full N0 hq, mul_one]; exact fit
  have h := rests_any (e := 0) (by rw [climb_at, level_inner, if_pos rfl, one_smul]) (by rw [climb_at, level_inner, if_neg (by decide), zero_smul]) (by rw [climb_back, level_inner, if_pos rfl, one_smul]) (by rw [climb_back, level_inner, if_neg (by decide), zero_smul])
    (fun t => by rw [beats_level, if_pos rfl, zero_add, tuned]) (fun t => by rw [beats_level, if_neg (by decide), neg_zero]) hU hl gl others fit' t
  rwa [root_full N0 hp, mul_one, add_zero] at h

/-- **In a state that hides its tie, the level of the atom is tied with the size one quarter.** -/
theorem hidden_level {Φ : Field κ Two} {S M d : ℕ} (h : Hides k l (level true) (level false) Φ S M d) : ⟪(hand l ^ d) Φ, (hand k ^ M) (beside upper Φ)⟫_ℂ = 1 / 4 := by
  rw [h.tied upper, upper_level.1, upper_level.2, level_inner, if_pos rfl, inner_zero_right]
  norm_num

/-- **In a state that hides its tie, the chance to find the atom up is one half.** -/
theorem even_level {Φ : Field κ Two} {S M d : ℕ} (h : Hides k l (level true) (level false) Φ S M d) : ⟪Φ, beside upper Φ⟫_ℂ = 1 / 2 := by
  have e := h.untied upper 0 0 (fun _ => Or.inl rfl) (Nat.zero_le _) (Nat.zero_le _)
  rw [take_none, take_none, if_pos ⟨rfl, rfl⟩, upper_level.1, upper_level.2, level_inner, if_pos rfl, inner_zero_right] at e
  rw [e]
  norm_num

/-- There is a law for the atom and the field, with the interaction of this file. -/
theorem a_law (f : κ → ℝ) (ω a : ℝ) (N : κ → ℕ) (l : κ) : ∃ U : ℝ → Field κ Two ≃ₗᵢ[ℂ] Field κ Two, Evolves (law f (beats ω)) U fun _ => glow (fun _ => climb a) N {l} :=
  (true_law (f := f) (beats_cont ω) (fun _ => climb a) N {l}).imp fun _ h => h.1

/-- **There is such a state for every bound `S`.** The frequencies and the strength fit in this way: `m₀` quanta of the wave `k` have the energy of `d₀` quanta of the wave `l` and `2 a` more, and `m₁` quanta of the wave `k` have the energy of `d₁` quanta of the wave `l`. Then there is a state `Φ` with more than `N l` quanta in the wave `l`, and there are numbers `M > S` and `d`, such that:

* `Φ` has the length one, and no quantity of the atom is tied to the two waves as long as at most `S` quanta of the wave `k` are taken out (`Hides`);
* at the power `d` of the hand of the wave `l` and the power `M` of the hand of the wave `k` there is a tie, and for the level of the atom it has the size one quarter (`hidden_level`);
* the chance to find the atom up is one half (`even_level`);
* every law of the atom and the field only turns `Φ`. -/
theorem there_is (kl : k ≠ l) {ω a : ℝ} (tuned : f l = ω) {m₀ d₀ m₁ d₁ : ℕ} (h0 : f k * m₀ = f l * d₀ + 2 * a) (h1 : f k * m₁ = f l * d₁) (m1 : m₁ ≠ 0) {N : κ → ℕ} (N0 : N l ≠ 0) (S : ℕ) :
    ∃ (Φ : Field κ Two) (E : ℝ) (M d : ℕ), S < M ∧ Hides k l (level true) (level false) Φ S M d ∧ (∀ n, Φ n ≠ 0 → N l < n l) ∧
      (∀ (U : ℝ → Field κ Two ≃ₗᵢ[ℂ] Field κ Two) (g : κ → Two →L[ℂ] Two) (s : Finset κ), Evolves (law f (beats ω)) U (fun _ => glow g N s) → l ∈ s → g l = climb a → (∀ j ∈ s, j ≠ l → g j = 0) → ∀ t, U t Φ = turn (-E * t) • Φ) := by
  obtain ⟨M, hM⟩ : ∃ M, M = m₀ + (S + 1) * m₁ := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d, d = d₀ + (S + 1) * d₁ := ⟨_, rfl⟩
  obtain ⟨x, hx⟩ : ∃ x : κ →₀ ℕ, x = Finsupp.single l (N l + S + 1) + Finsupp.single k S := ⟨_, rfl⟩
  have m1' : 1 ≤ m₁ := Nat.one_le_iff_ne_zero.mpr m1
  have SM : S < M := by nlinarith
  have xk : x k = S := by rw [hx, Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.single_eq_of_ne kl, zero_add]
  have xl : x l = N l + S + 1 := by rw [hx, Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.single_eq_of_ne kl.symm, add_zero]
  have pk : (x + Finsupp.single l d) k = S := by rw [Finsupp.add_apply, xk, Finsupp.single_eq_of_ne kl, add_zero]
  have pl : (x + Finsupp.single l d) l = N l + S + 1 + d := by rw [Finsupp.add_apply, xl, Finsupp.single_eq_same]
  have qk : (x + Finsupp.single k M) k = S + M := by rw [Finsupp.add_apply, xk, Finsupp.single_eq_same]
  have ql : (x + Finsupp.single k M) l = N l + S + 1 := by rw [Finsupp.add_apply, xl, Finsupp.single_eq_of_ne kl.symm, add_zero]
  have el : (Finsupp.single l 1 : κ →₀ ℕ) l = 1 := Finsupp.single_eq_same
  refine ⟨joined (level true) (level false) l (x + Finsupp.single l d) (x + Finsupp.single k M), energy f (x + Finsupp.single l d) + f l + a, M, d, SM, hides (level_one true) (level_one false) kl xk.ge (by rw [xl]; omega) SM d, fun n hn => ?_, fun U g s hU hl gl others t => ?_⟩
  · rcases joined_at n hn with e | e | e | e <;> rw [e]
    · rw [pl]; omega
    · rw [Finsupp.add_apply, pl, el]; omega
    · rw [ql]; omega
    · rw [Finsupp.add_apply, ql, el]; omega
  · refine rests hU hl gl others tuned N0 (by rw [pl]; omega) (by rw [ql]; omega) ?_ t
    rw [energy_add, energy_add, energy_one, energy_one, hM, hd]
    push_cast
    linear_combination (-1 : ℝ) * h0 - ((S : ℝ) + 1) * h1

/-- **The same with numbers.** The wave `l` has the frequency `1`, the wave `k` has the frequency `3 / 2`, and the strength is `1`. -/
theorem there_is_fixed (kl : k ≠ l) (fl : f l = 1) (fk : f k = 3 / 2) {N : κ → ℕ} (N0 : N l ≠ 0) (S : ℕ) :
    ∃ (Φ : Field κ Two) (E : ℝ) (M d : ℕ), S < M ∧ Hides k l (level true) (level false) Φ S M d ∧ (∀ n, Φ n ≠ 0 → N l < n l) ∧
      (∀ (U : ℝ → Field κ Two ≃ₗᵢ[ℂ] Field κ Two) (g : κ → Two →L[ℂ] Two) (s : Finset κ), Evolves (law f (beats 1)) U (fun _ => glow g N s) → l ∈ s → g l = climb 1 → (∀ j ∈ s, j ≠ l → g j = 0) → ∀ t, U t Φ = turn (-E * t) • Φ) :=
  there_is (f := f) (a := 1) (m₀ := 2) (d₀ := 1) (m₁ := 2) (d₁ := 3) kl fl (by rw [fl, fk]; norm_num) (by rw [fl, fk]; norm_num) two_ne_zero N0 S

end atom

#print axioms other
#print axioms take_none
#print axioms beside_one
#print axioms only_pair
#print axioms shared_pair
#print axioms apart
#print axioms alike
#print axioms meet
#print axioms one_part
#print axioms split
#print axioms untied
#print axioms untied_hands
#print axioms untied_all
#print axioms fits
#print axioms untied_powers
#print axioms not_all
#print axioms hidden_any
#print axioms joined_one
#print axioms joined_at
#print axioms hidden_hands
#print axioms hides
#print axioms glow_only
#print axioms rests_any
#print axioms upper_level
#print axioms hidden
#print axioms even_chance
#print axioms root_full
#print axioms rests
#print axioms hidden_level
#print axioms even_level
#print axioms a_law
#print axioms there_is
#print axioms there_is_fixed
end Evenpair
