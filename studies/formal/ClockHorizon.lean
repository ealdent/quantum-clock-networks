import Formal.ClockChain
import Mathlib.Analysis.SpecificLimits.Normed

/-!
A long chain ending at a given observer can follow any simple route.
Even their union has a probability tending to zero, uniformly in the
size and shape of the network at fixed maximum degree.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork

variable {V B : Type} {G : SimpleGraph V} [DecidableEq V] [Fintype V]

open Filter Topology

def walks (G : SimpleGraph V) : ℕ → V → Finset (List V)
  | 0, i => {[i]}
  | n+1, i => (hood G i).biUnion fun j => (walks G n j).image (i :: ·)

theorem walk_length {t : List V} {i : V} {n : ℕ} (h : t ∈ walks G n i) :
    t.length = n+1 := by
  induction n generalizing i t with
  | zero => simp [walks] at h; rw [h]; rfl
  | succ n ih =>
    rw [walks] at h
    obtain ⟨j,_,r⟩ := mem_biUnion.mp h
    obtain ⟨s,p,rfl⟩ := mem_image.mp r
    rw [List.length_cons,ih p]

theorem chain_walk {t : List V} {i : V} {x : Word G B} (a : chain (i :: t) x) :
    i :: t ∈ walks G t.length i := by
  induction t generalizing i with
  | nil => simp [walks]
  | cons j s ih =>
    rw [chain] at a
    rw [List.length_cons,walks]
    have edge := sees_adj (a.2.1 j rfl)
    exact mem_biUnion.mpr ⟨j,by simp [hood,edge],mem_image.mpr ⟨_,ih a.2.2,rfl⟩⟩

theorem walk_count {d : ℕ} (deg : ∀ j, (hood G j).card ≤ d) (i : V) (n : ℕ) :
    (walks G n i).card ≤ d^n := by
  induction n generalizing i with
  | zero => simp [walks]
  | succ n ih =>
    rw [walks]
    refine card_biUnion_le.trans ?_
    calc
      _ ≤ ∑ _j ∈ hood G i, d^n := sum_le_sum fun j _ => card_image_le.trans (ih j)
      _ = (hood G i).card * d^n := by simp
      _ ≤ d^(n+1) := by rw [pow_succ',Nat.mul_comm d]; exact
        (Nat.mul_le_mul_right _ (deg i)).trans_eq (Nat.mul_comm ..)

def depth (i : V) (n : ℕ) (x : Word G B) : Prop :=
  ∃ t : List V, t.length = n ∧ (i :: t).Nodup ∧ chain (i :: t) x

omit [DecidableEq V] [Fintype V] in
def tailBound (d n : ℕ) : ℝ := (d : ℝ)^n * (((d:ℝ)+1)^(n+1) / (n+1).factorial)^2

omit [DecidableEq V] [Fintype V] in
theorem tail_zero (d : ℕ) : Tendsto (tailBound d) atTop (𝓝 0) := by
  let a := (d:ℝ)+1
  have p : 1 ≤ a := by dsimp [a]; simp
  have t (r : ℝ) := ((Real.summable_pow_div_factorial r).tendsto_atTop_zero).comp
    (tendsto_add_atTop_nat 1)
  have h := (t (a^2)).mul (t a)
  rw [mul_zero] at h
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
  · intro n; unfold tailBound; positivity
  intro n
  have k : (d:ℝ)^n ≤ a^(n+1) :=
    (pow_le_pow_left₀ (by positivity) (show (d:ℝ) ≤ a by dsimp [a]; linarith) n).trans
      (pow_le_pow_right₀ p (Nat.le_succ n))
  refine (mul_le_mul_of_nonneg_right k (sq_nonneg _)).trans ?_
  apply le_of_eq
  simp only [Function.comp_apply,← pow_mul,mul_comm 2 (n+1),a]
  rw [pow_mul]
  ring

variable [Fintype B]

theorem chance_union (f : Policy G B) {X : Type} (s : Finset X)
    (P : Word G B → Prop) (Q : X → Word G B → Prop)
    (cover : ∀ x, P x → ∃ t ∈ s, Q t x) :
    chance f P ≤ ∑ t ∈ s, chance f (Q t) := by
  simp only [chance_sum]
  rw [sum_comm (s := s)]
  refine sum_le_sum fun x _ => ?_
  have pos (t : X) (_ : t ∈ s) : (0:ℝ) ≤ if Q t x then wave f univ x ^ 2 else 0 := by
    split <;> first | exact sq_nonneg _ | exact le_rfl
  by_cases a : P x
  · obtain ⟨t,ht,k⟩ := cover x a
    simpa only [if_pos a,if_pos k] using single_le_sum pos ht
  simpa only [if_neg a] using sum_nonneg pos

theorem horizon (f : Policy G B) {d : ℕ} (deg : ∀ j, (hood G j).card ≤ d)
    (i : V) (n : ℕ) : chance f (depth i n) ≤ tailBound d n := by
  let routes := (walks G n i).filter List.Nodup
  have exists_path (x : Word G B) (a : depth i n x) : ∃ t ∈ routes, chain t x := by
    obtain ⟨s,rfl,nodup,b⟩ := a
    exact ⟨i::s,mem_filter.mpr ⟨chain_walk b,nodup⟩,b⟩
  apply (chance_union f routes (depth i n) chain exists_path).trans
  let bound := (((d:ℝ)+1)^(n+1) / (n+1).factorial)^2
  calc
    _ ≤ ∑ _t ∈ routes, bound := by
      refine sum_le_sum fun t ht => ?_
      obtain ⟨walk,nodup⟩ := mem_filter.mp ht
      simpa only [walk_length walk] using factorial_bound f nodup (fun j _ => deg j)
    _ = (routes.card : ℝ) * bound := by simp
    _ ≤ tailBound d n := by
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      exact_mod_cast (card_filter_le (walks G n i) List.Nodup).trans (walk_count deg i n)

end ClockNetwork
