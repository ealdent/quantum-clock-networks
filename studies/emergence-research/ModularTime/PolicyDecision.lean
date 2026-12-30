import ModularTime.MatchedLimit

noncomputable section
namespace ModularTime.Horizon
open Finset Three
open scoped InnerProductSpace
variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K] {J : Type*}
  {A : Lab J H} {B : Lab J K}


variable {n m : ℕ}

/-- Change the decision function on complete transcripts without changing
any of the actual settings. -/
def decideOn : {n : ℕ} → Policy J n → (History n → Bool → Bool) → Policy J n
  | _, .last j _ _, f => .last j (f Fin.elim0 true) (f Fin.elim0 false)
  | _, .split j p q, f => .split j
      (decideOn p (fun h => f (Fin.cons true h)))
      (decideOn q (fun h => f (Fin.cons false h)))

theorem settings (p : Policy J n) (f : History n → Bool → Bool) (h : History n) :
    itinerary (decideOn p f) h = itinerary p h ∧
    leaf (decideOn p f) h = ((leaf p h).1,f h true,f h false) := by
  induction p with
  | last =>
    have e : h = Fin.elim0 := funext fun i => Fin.elim0 i
    rw [e]
    exact ⟨rfl,rfl⟩
  | split j p q hp hq =>
    have hh := Fin.cons_self_tail h
    simp only [decideOn,itinerary,leaf]
    split
    · rename_i eq
      rw [eq] at hh
      simp only [(hp _ (Fin.tail h)).1,(hp _ (Fin.tail h)).2,hh,and_self]
    · rename_i eq
      have e : h 0 = false := by simpa using eq
      rw [e] at hh
      simp only [(hq _ (Fin.tail h)).1,(hq _ (Fin.tail h)).2,hh,and_self]

theorem prob_decide (A : Lab J H) (p : Policy J n) (f : History n → Bool → Bool)
    (h : History n) (b : Bool) : prob A (decideOn p f) h b = prob A p h b := by
  rw [prob,(settings p f h).1,(settings p f h).2]
  rfl

def variation (A : Lab J H) (B : Lab J K) (p : Policy J n) :=
  (∑ h, (|prob A p h true - prob B p h true| + |prob A p h false - prob B p h false|)) / 2

def witness (A : Lab J H) (B : Lab J K) (p : Policy J n) (h : History n) (b : Bool) :=
  decide (prob B p h b ≤ prob A p h b)

theorem sign_opt (x y : ℝ) : |x-y| = sign (decide (y ≤ x)) * (x-y) := by
  by_cases h : y ≤ x
  · simp [sign,h,abs_of_nonneg (sub_nonneg.mpr h)]
  simp [sign,h,abs_of_neg (sub_neg.mpr (not_le.mp h))]

theorem variation_eq (A : Lab J H) (B : Lab J K) (p : Policy J n) :
    variation A B p = total n (delta A B (decideOn p (witness A B p))) := by
  rw [← half_score,score,score,← sum_sub_distrib,variation]
  congr 1
  apply sum_congr rfl
  intro h _
  simp only [prob_decide,(settings p _ h).2,witness,sign_opt]
  ring

/-- Universal transcript bound for n prefix tests and one final test. The
binary queries may depend on every answer so far and may repeat. -/
theorem Moments.adaptive (h : Moments A B m) (a0 : ‖A.g‖ = 1) (b0 : ‖B.g‖ = 1)
    (p : Policy J n) : variation A B p ≤ limit m n := by
  rw [variation_eq]
  exact (h.band a0 b0 _).upper


end ModularTime.Horizon

