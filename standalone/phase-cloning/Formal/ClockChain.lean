import Formal.ClockRarity

/-!
Chains are written in reverse order, with the newest event at the head.
All other clocks on the chain are cited by a newer receipt. Hence only
the newest one can change, giving a factor at every deletion.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork

variable {V B : Type} {G : SimpleGraph V} [DecidableEq V]

/-- A specified directed path of active records, newest vertex first. -/
def chain : List V → Word G B → Prop
  | [], _ => True
  | i :: t, x => x i ≠ none ∧ (∀ j, t.head? = some j → sees x i j) ∧ chain t x

variable {x y : Word G B} {i j : V} {t : List V} {f : Policy G B}

omit [DecidableEq V] in
theorem chain_lit (a : chain t x) (h : i ∈ t) : x i ≠ none := by
  induction t with
  | nil => simp at h
  | cons k s ih =>
    rw [chain] at a
    rcases List.mem_cons.mp h with h|h
    · rw [h]; exact a.1
    exact ih a.2.2 h

omit [DecidableEq V] in
theorem cited (a : chain (i :: t) x) (h : j ∈ t) : ∃ k, sees x k j := by
  induction t generalizing i with
  | nil => simp at h
  | cons k s ih =>
    rw [chain] at a
    rcases List.mem_cons.mp h with e|b
    · subst j; exact ⟨i,a.2.1 k rfl⟩
    exact ih a.2.2 b

theorem chain_local (t : List V) : Local t.toFinset (chain (G := G) (B := B) t) := by
  induction t with
  | nil => exact fun _ _ _ _ => trivial
  | cons k s ih =>
    intro u v h a
    have e := h k (by simp)
    rw [chain] at a ⊢
    refine ⟨by rw [← e]; exact a.1,fun j z => ?_,ih u v (fun l b => h l (by simp [b])) a.2.2⟩
    unfold sees; rw [← slot_congr e]
    exact a.2.1 _ z

theorem Flip.no_citation (m : Flip f i x y) (j : V) : slot x j i = none := by
  rcases m with m|m
  · exact m.1.2 j
  exact m.unseen j

theorem last_only (a : chain (i :: t) x) (k : j ∈ (i :: t).toFinset) (m : Flip f j x y) :
    j = i := by
  rcases List.mem_cons.mp (List.mem_toFinset.mp k) with e|h
  · exact e
  obtain ⟨l,z⟩ := cited a h
  exact (z (m.no_citation l)).elim

theorem erase_last (a : chain (i :: t) x) (n : i ∉ t) (m : Flip f i x y) :
    chain t y ∧ ¬chain (i :: t) y := by
  rw [chain] at a
  refine ⟨chain_local t x y ?_ a.2.2,fun b => (chain_lit b (List.mem_cons_self ..)) (m.to_blank a.1)⟩
  intro k hk
  exact (m.elsewhere (by rintro rfl; exact n (List.mem_toFinset.mp hk))).symm

variable [Fintype V] [Fintype B]

theorem chain_step (f : Policy G B) (n : i ∉ t) :
    (1 + price G (i :: t).toFinset ^ 2) * chance f (chain (i :: t)) ≤ chance f (chain t) := by
  apply bottleneck f (chain_local _) _ (i := i) (by simp)
  · exact fun j k _ _ a m => last_only a k m
  · exact fun _ _ a m => erase_last a n m
  intro u a; rw [chain] at a; exact a.2.2

def resistance (G : SimpleGraph V) : List V → ℝ
  | [] => 1
  | i :: s => (1 + price G (i :: s).toFinset ^ 2) * resistance G s

omit [Fintype B] in
theorem resistance_pos (G : SimpleGraph V) (t : List V) : 0 < resistance G t := by
  induction t <;> rw [resistance] <;> positivity

theorem chain_bound (f : Policy G B) (n : t.Nodup) :
    resistance G t * chance f (chain t) ≤ 1 := by
  induction t with
  | nil =>
    have e : chain ([] : List V) = (fun _ : Word G B => True) := rfl
    rw [resistance,e,chance_all,mul_one]
  | cons k s ih =>
    rw [resistance,mul_comm _ (resistance G s),mul_assoc]
    obtain ⟨a,b⟩ := List.nodup_cons.mp n
    exact le_trans (mul_le_mul_of_nonneg_left (chain_step f a)
      (resistance_pos G s).le) (ih b)

omit [Fintype B] in
theorem factorial_lower (G : SimpleGraph V) {d : ℕ} (n : t.Nodup)
    (deg : ∀ i ∈ t, (hood G i).card ≤ d) :
    ((t.length.factorial : ℝ) / ((d:ℝ)+1)^t.length)^2 ≤ resistance G t := by
  induction t with
  | nil => simp [resistance]
  | cons i s ih =>
    have h := price_lb G (i :: s).toFinset (t := d)
      (fun j hj => deg j (List.mem_toFinset.mp hj))
    rw [List.toFinset_card_of_nodup n] at h
    have e := pow_le_pow_left₀ (by positivity) h 2
    specialize ih (List.nodup_cons.mp n).2 (fun j hj => deg j (List.mem_cons_of_mem _ hj))
    rw [resistance]
    apply le_trans _ (mul_le_mul (le_add_of_nonneg_of_le zero_le_one e) ih
      (sq_nonneg _) (by positivity))
    rw [List.length_cons,Nat.factorial_succ,Nat.cast_mul,pow_succ ((d:ℝ)+1) s.length,← mul_pow]
    rw [div_mul_div_comm,mul_comm ((d:ℝ)+1)]

theorem factorial_bound (f : Policy G B) {d : ℕ} (n : t.Nodup)
    (deg : ∀ i ∈ t, (hood G i).card ≤ d) :
    chance f (chain t) ≤ (((d:ℝ)+1)^t.length / t.length.factorial)^2 := by
  have a := mul_le_mul_of_nonneg_right (factorial_lower G n deg) (chance_nn f (chain t))
  have b := a.trans (chain_bound f n)
  have pos : 0 < (t.length.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos t.length
  rw [div_pow] at b ⊢
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity),one_mul] at b
  rwa [le_div_iff₀ (by positivity),mul_comm]

end ClockNetwork
