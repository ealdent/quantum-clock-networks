import Formal.ClockTokenOrder
import Formal.ClockLaplacian

/-!
One local penalty per failed site plus the Laplacian of all allowed
changes. The stationary state at energy zero is unique up to scale
in the one-particle sector. Illegal basis words are included.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Token

variable {V B : Type} {G : SimpleGraph V} [DecidableEq V]

def Pass (f : Policy G B) (a : State G B) (i : V) : Prop :=
  (∀ m b, a.2 i = some (m,b) → b = f i m) ∧
  (∀ j, sees a.2 i j → slot a.2 i j = sent a.2 j) ∧
  (∀ j, G.Adj i j → a.2 i ≠ none → a.2 j ≠ none → (sees a.2 i j ↔ ¬sees a.2 j i)) ∧
  (a.2 i ≠ none → Rule a.1 a.2 i)

abbrev Good (f : Policy G B) := {a : State G B // Valid f a.1 a.2}

variable [Fintype V] (f : Policy G B)

def penalty (a : State G B) : ℝ := ∑ i, if Pass f a i then 0 else 1

theorem penalty_nn (a : State G B) : 0 ≤ penalty f a :=
  sum_nonneg fun i _ => by split <;> norm_num

omit [Fintype V] in
theorem passes (a : State G B) : (∀ i, Pass f a i) ↔ Valid f a.1 a.2 := by
  constructor
  · intro h
    exact ⟨⟨fun i => (h i).1,fun i => (h i).2.1,fun i => (h i).2.2.1⟩,
      fun i => (h i).2.2.2⟩
  intro v i; exact ⟨v.honest.output i,v.honest.contents i,v.honest.pair i,v.count i⟩

theorem penalty_zero (a : State G B) : penalty f a = 0 ↔ Valid f a.1 a.2 := by
  rw [← passes,penalty,sum_eq_zero_iff_of_nonneg (by intros; split <;> norm_num)]
  simp

variable [Fintype B]

def energy (ψ : State G B → ℂ) := Laplacian.energy (Link f) (penalty f) ψ
def H (ψ : State G B → ℂ) := Laplacian.H (Link f) (penalty f) ψ

theorem expectation (ψ : State G B → ℂ) :
    (∑ x, star (ψ x) * H f ψ x).re = energy f ψ :=
  Laplacian.expectation _ _ (fun _ _ => Link.symm) _

theorem nonneg (ψ : State G B → ℂ) : 0 ≤ energy f ψ := Laplacian.nonneg _ _ (penalty_nn f) _

theorem stationary {ψ : State G B → ℂ} (e : energy f ψ = 0) : H f ψ = 0 :=
  Laplacian.stationary _ _ (penalty_nn f) e

def flat (c : ℂ) (a : State G B) := if Valid f a.1 a.2 then c else 0

theorem flat_zero (c : ℂ) : energy f (flat f c) = 0 := by
  apply (Laplacian.zero _ _ (penalty_nn f) _).mpr
  constructor
  · exact fun a n => if_neg (mt (penalty_zero f a).mpr n)
  intro a b h
  simp only [flat,h.iff_valid]

theorem unique (track : Track G) (j : V) (ψ : State G B → ℂ) :
    energy f ψ = 0 ↔ ∃ c : ℂ, ψ = flat f c := by
  constructor
  · intro e
    obtain ⟨k,r⟩ := (Laplacian.zero _ _ (penalty_nn f) ψ).mp e
    refine ⟨ψ (j,blank G B),?_⟩
    funext a
    by_cases v : Valid f a.1 a.2
    · rw [flat,if_pos v]; exact connected track r v j
    rw [flat,if_neg v]; exact k _ (mt (penalty_zero f a).mp v)
  rintro ⟨c,rfl⟩; exact flat_zero _ _

def count := Fintype.card (Good f)

theorem sum_good {M : Type} [AddCommMonoid M] (w : State G B → M) :
    (∑ a, if Valid f a.1 a.2 then w a else 0) = ∑ a : Good f, w a.val := by
  rw [← sum_filter]
  exact sum_subtype _ (fun a => by simp) _

theorem flat_weight (c : ℂ) : weight (flat f c) = (count f : ℝ) * Complex.normSq c := by
  simp only [weight,flat,apply_ite Complex.normSq,map_zero]
  rw [sum_good f (fun _ => Complex.normSq c)]
  simp [count]

variable [Nonempty V]

theorem count_pos : 0 < count f := by
  obtain ⟨i⟩ := ‹Nonempty V›
  exact Fintype.card_pos_iff.mpr ⟨⟨(i,_),valid_blank f i⟩⟩

def level : ℂ := (Real.sqrt (count f : ℝ))⁻¹

def ground := flat f (level f)

omit [Nonempty V] in
theorem level_sq : Complex.normSq (level f) = 1 / (count f : ℝ) := by
  simp [level,Complex.normSq_ofReal,← sq]

theorem unit : weight (ground f) = 1 := by
  have pos : (count f : ℝ) ≠ 0 := by exact_mod_cast (count_pos f).ne'
  rw [ground,flat_weight,level_sq,one_div,mul_inv_cancel₀ pos]

theorem minimizes : weight (ground f) = 1 ∧ energy f (ground f) = 0 ∧ H f (ground f) = 0 :=
  ⟨unit f,flat_zero f _,stationary f (flat_zero _ _)⟩

def chance (P : State G B → Prop) : ℝ :=
  ∑ a, if P a then Complex.normSq (ground f a) else 0

omit [Nonempty V] in
theorem counting (P : State G B → Prop) :
    chance f P = ((∑ a : Good f, if P a.val then 1 else 0 : ℕ) : ℝ) / count f := by
  have e (a : State G B) : (if P a then Complex.normSq (ground f a) else 0) =
      if Valid f a.1 a.2 then (if P a then 1 else 0 : ℝ) / count f else 0 := by
    by_cases v : Valid f a.1 a.2 <;> by_cases h : P a <;> simp [ground,flat,h,v,level_sq]
  rw [chance]
  simp only [e]
  rw [sum_good f (fun a => (if P a then 1 else 0 : ℝ) / count f),div_eq_mul_inv, Nat.cast_sum]
  simp only [Nat.cast_ite,Nat.cast_zero,Nat.cast_one,div_eq_mul_inv,sum_mul]

end ClockNetwork.Token
