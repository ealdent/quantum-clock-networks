import Formal.ClockTransport

/-!
A single excitation determines a unique data position in every valid
word. Adding the position register does not reweight histories. This
computes the actual marginal probability of delivery.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Carrier
open Token Relation

variable {V B : Type} {G : SimpleGraph V} [DecidableEq V]

variable [Fintype V] {i j : V} (track : Track G) (L : Lane V i j) (f : Policy G B)

def position (track : Track G) (L : Lane V i j) (f : Policy G B) (a : Good f) : V :=
  (end_exists L (a.property.built track)).exists.choose

theorem at_end (a : Good f) : EndAt L a.val.2 (position track L f a) :=
  (end_exists L (a.property.built track)).exists.choose_spec

def stack (track : Track G) (L : Lane V i j) (f : Policy G B) : Good f ↪ Place G B where
  toFun a := (a.val,position track L f a)
  inj' := by
    intro a b h; exact Subtype.ext (congrArg Prod.fst h)

theorem on_stack (a : Good f) : Correct L f (stack track L f a) :=
  ⟨a.property,at_end track L f a⟩

theorem image (z : Place G B) :
    z ∈ Set.range (stack track L f) ↔ Correct L f z := by
  constructor
  · rintro ⟨a,rfl⟩; exact on_stack ..
  intro h
  let a : Good f := ⟨z.1,h.1⟩
  exact ⟨a,Prod.ext (show (stack track L f a).1 = z.1 from rfl) ((at_end track L f a).unique h.2)⟩

variable [Fintype B]

def wave (L : Lane V i j) (f : Policy G B) := flat L f (level f)

theorem on_good (a : Good f) : wave L f (stack track L f a) = level f :=
  if_pos (on_stack ..)

theorem sum_positions (P : Place G B → Prop) [DecidablePred P] :
    (∑ z, if P z then Complex.normSq (wave L f z) else 0) =
      ((∑ a : Good f, if P (stack track L f a) then 1 else 0 : ℕ) : ℝ) / count f := by
  rw [div_eq_mul_inv,Nat.cast_sum,sum_mul]
  symm
  apply Fintype.sum_of_injective (stack track L f) (stack track L f).injective
  · intro z n
    have k := mt (image track L f z).mpr n
    simp [wave,flat,k]
  intro a
  rw [on_good,level_sq]
  split <;> simp

variable [Nonempty V]

include track in
theorem unit : weight (wave L f) = 1 := by
  have h := sum_positions track L f (fun _ => True)
  have n : (count f : ℝ) ≠ 0 := by exact_mod_cast (count_pos f).ne'
  simp only [if_true,sum_const,card_univ,smul_eq_mul,mul_one] at h
  exact h.trans (div_self n)

include track in
theorem selected : weight (wave L f) = 1 ∧ energy L f (wave L f) = 0 ∧ H L f (wave L f) = 0 :=
  ⟨unit track L f,flat_zero track _ _ _,stationary (flat_zero track _ _ _)⟩

def success (L : Lane V i j) (f : Policy G B) : ℝ :=
  ∑ z, if z.2 = j then Complex.normSq (wave L f z) else 0

include track in
omit [Nonempty V] in
theorem arrives : success L f = Token.chance f (fun a => EndAt L a.2 j) := by
  rw [success,sum_positions track L f (fun z => z.2 = j),Token.counting]
  congr 2
  apply sum_congr rfl
  intro a _
  have h : (stack track L f a).2 = j ↔ EndAt L a.val.2 j := by
    have l := at_end track L f a
    exact ⟨fun e => (congrArg (EndAt L a.val.2) e).mp l,fun k => l.unique k⟩
  rw [if_congr h rfl rfl]

include track in
theorem failure :
    (∑ z : Place G B, if z.2 = j then 0 else Complex.normSq (wave L f z)) = 1 - success L f := by
  rw [eq_sub_iff_add_eq,success,← sum_add_distrib,← unit track L f]
  exact sum_congr rfl fun z _ => by split <;> simp

end ClockNetwork.Carrier
