import Formal.ClockInterveneNotebook
import Formal.ClockInterveneBatch

/-! Independent private inputs and a single stationary, energy-preserving
implementation of all four comparisons. The same substitution works
for arbitrary stable joint tests on the two labs after their interventions. -/
noncomputable section
namespace ClockNetwork.Intervene.PairTest
open Sector Complex Finset

def ledgerEnergy (u : Logbook) := finalEnergy u.2
def event (ρ : Table Logbook) (a b r s : Bool) :=
  ∑ i : Pair, ∑ j : Pair, ρ ((a,b),(i,r),(j,s)) ((a,b),(i,r),(j,s))

theorem book_event (ρ : Table Box) (a b r s : Bool) :
    event (logged ρ) a b r s = count ρ a b r s / 4 := by
  rw [← records_born]
  simp only [event,logged,if_true,recorded,div_eq_mul_inv,← sum_mul]

theorem fresh_book {ρ : Table Box} (s : State ρ) (a b : Bool) :
    ∑ u : Output, logged ρ ((a,b),u) ((a,b),u) = (1/2)*(1/2) := by
  simp only [logged,if_true,div_eq_mul_inv,← sum_mul]
  change total (outgoing ρ a b) * _ = _
  rw [contact_trace,s.one]
  norm_num

theorem set_preserves_cut (ρ : Table Box) (a b : Bool) :
    outgoing (cut whole ρ) a b = cut finalEnergy (outgoing ρ a b) := by
  funext u v
  simp only [outgoing,cut]
  have h (i j : Box) :
      (if whole i = whole j then ρ i j else 0) *
        (amplitude a b i u * (starRingEnd ℂ) (amplitude a b j v)) =
      if finalEnergy u = finalEnergy v then
        ρ i j * (amplitude a b i u * (starRingEnd ℂ) (amplitude a b j v)) else 0 := by
    by_cases x : amplitude a b i u = 0
    · simp [x]
    by_cases y : amplitude a b j v = 0
    · simp [y]
    rw [transfer_law _ _ _ _ x,transfer_law _ _ _ _ y]
    split <;> simp
  simp only [h]
  split <;> simp_all

theorem full_cut (ρ : Table Box) :
    logged (cut whole ρ) = cut ledgerEnergy (logged ρ) := by
  funext i j
  simp only [logged,set_preserves_cut,cut,ledgerEnergy]
  split_ifs <;> simp

theorem writing_static {ρ : Table Box} (h : Invariant whole ρ) :
    Invariant ledgerEnergy (logged ρ) := by
  have k := full_cut ρ
  rw [cut_eq h] at k
  rw [k]
  exact fixed _ _

theorem same_stable_read (ρ : Table Box) (F : Table Logbook)
    (h : Invariant ledgerEnergy F) : weight (logged (cut whole ρ)) F = weight (logged ρ) F := by
  rw [full_cut,invariant_read h]

theorem internal_copy (ρ : Table Box) (s : State ρ) :
    ∃ σ, State σ ∧ Invariant whole σ ∧ State (logged σ) ∧
    Invariant ledgerEnergy (logged σ) ∧
    (∀ a b r t, event (logged σ) a b r t = count ρ a b r t/4) ∧
    ∀ F, Invariant ledgerEnergy F → weight (logged σ) F = weight (logged ρ) F := by
  refine ⟨cut whole ρ,cut_state _ s,fixed _ _,log_state (cut_state _ s),
    writing_static (fixed _ _),?_,same_stable_read ρ⟩
  intro a b r t
  rw [book_event,same_counts]

end ClockNetwork.Intervene.PairTest
