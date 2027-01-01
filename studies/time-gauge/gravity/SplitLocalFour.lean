import SplitLocalFourCell

/-! # Fourth vacuum moments of arbitrary normalized local Wick sums -/
noncomputable section
namespace ADM.Split.LocalFour
open SplitLimit SplitWick SplitADM Cost Finset
open Cloud (S Word ordered)
open Grid (gram)
open Wave.Cube (Frequency)
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3400
set_option maxHeartbeats 900000
set_option maxRecDepth 3000

variable {κ : Type} [DecidableEq κ] {j d : ℕ}


/-- Uniform even for site-dependent complex weights and any fixed word-length cap. -/
theorem weighted_fourth (P : Site (W.index j) → Chart (W.index j) κ)
    (a : Site (W.index j) → ℂ) {B M : ℝ}
    (ha : ∀ x, ‖a x‖ ≤ M) (hm : ∀ x, mass (P x) ≤ B)
    (hp : ∀ x, (P x).On (fun l => l ≠ []))
    (hd : ∀ x, (P x).On (fun l => l.length ≤ d))
    (hs : ∀ x, (P x).On (localWords x)) :
    let A := Moment.Four.normalized a (fun x => (P x).wick (S j κ))
    ‖gram 1 ((A * A * A * A) 1)‖ ≤
      (3 * 9^3 * 25^3 + 1) * (M^4 * (Cloud.cost (4*d) 4 * B^4)) := by
  have hc := Cloud.cost_pos (4*d) 4
  exact Moment.Four.fourth (Cloud.test 1 1) a (fun x => (P x).wick (S j κ))
    (show 0 ≤ Cloud.cost (4*d) 4 * B^4 by positivity) ha (controlled P hm hp hd hs)

/-- A single constant works for all cutoffs and every allowed family of blocks. -/
theorem fourth_bound {B : ℝ} (hB : 0 < B) :
    ∃ C : ℝ, 0 < C ∧ ∀ (j : ℕ) (P : Site (W.index j) → Chart (W.index j) Slot),
      (∀ x, Cost.mass (P x) ≤ B) →
      (∀ x, (P x).On (fun l => 2 ≤ l.length ∧ l.length ≤ 10)) →
      (∀ x, (P x).On (fun l => ∀ a ∈ l, Cost.Within 2 x a.1)) →
      let A := Moment.Four.normalized (fun _ => 1) (fun x => (P x).wick (Cloud.S j Slot))
      ‖Grid.gram 1 ((A * A * A * A) 1)‖ ≤ C := by
  have hc := Cloud.cost_pos (4*10) 4
  refine ⟨(3 * 9^3 * 25^3 + 1) * ((1:ℝ)^4 * (Cloud.cost (4*10) 4 * B^4)), by positivity,
    fun j P hm hd hs => ?_⟩
  exact weighted_fourth P (fun _ => 1) (fun _ => (norm_one : ‖(1 : ℂ)‖ = 1).le) hm
    (fun x => (hd x).mono fun _ h => List.ne_nil_of_length_pos
      (lt_of_lt_of_le (by decide : 0 < 2) h.1))
    (fun x => (hd x).mono fun _ h => h.2) hs

#print axioms weighted_fourth
#print axioms fourth_bound

end ADM.Split.LocalFour
