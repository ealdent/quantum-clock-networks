import Formal.ClockHidden
import Formal.ClockProbe
import Formal.ClockCorrelations

/-!
Read K parallel input-output bits per occupied site, all on one
pattern. Take the union of the certified arrows. The probability of
missing any arrow falls exponentially, uniformly in the ring length.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Records
open Token Program Circle Hands

variable {n : ℕ} [NeZero n] [Fact (2 < n)]

open Reuse

variable (z : Pattern (graph n))

def report (p : ZMod n → Bool) (i j : ZMod n) :=
  certain p (sent (history (track n) z p)) i j

theorem sound {p : ZMod n → Bool} {i j} (h : report z p i j) :
    sees z.val.2 j i :=
  ((shape ..).2 _ _).mp (((certain_iff (legal (track n) z p)).mp h).1)

theorem obstacle {i j : ZMod n} (s : sees z.val.2 j i) :
    ∃ a, sees z.val.2 a z.val.1 ∧
      ∀ p, ¬report z p i j → p a = p z.val.1 := by
  obtain ⟨r,f⟩ := (z.property.built (track n)).ranked
  induction j using (measure r).wf.induction generalizing i with
  | h j ih =>
    have other (p) (h : ¬report z p i j) :=
      not_not.mp (fun b => h ((certain_iff (legal (track n) z p)).mpr
        ⟨((shape ..).2 j i).mpr s,b⟩))
    by_cases root : i = z.val.1
    · subst i
      refine ⟨j,s,fun p h => ?_⟩
      obtain ⟨_,_,w,m,b⟩ := other p h
      exact matching_edge (legal (track n) z p) w m (((shape ..).2 _ _).mpr s) b
    obtain ⟨k,e,_⟩ := z.property.parent root (z.property.honest.cites s)
    obtain ⟨a,d,g⟩ := ih i (f _ _ s) e
    refine ⟨a,d,fun p h => g p ?_⟩
    obtain ⟨u,y,w,m,b⟩ := other p h
    intro c
    apply ((certain_iff (legal (track n) z p)).mp c).2
    exact ⟨u,y,w,m,reversed_parent (legal (track n) z p) w m (((shape ..).2 _ _).mpr s)
      b (((shape ..).2 _ _).mpr e)⟩

variable {T : Type} [Fintype T] [DecidableEq T]

def missedAny (p : T → ZMod n → Bool) : Prop :=
  ∃ i j, sees z.val.2 j i ∧ ∀ t, ¬report z (p t) i j

def sameInputs (i j : ZMod n) (p : T → ZMod n → Bool) := ∀ t, p t i = p t j

omit [Fact (2 < n)] in
theorem matching_bound {i j : ZMod n} (e : i ≠ j) :
    probability (iid μ) (sameInputs (T:=T) i j) ≤ (1/2:ℝ)^Fintype.card T := by
  let P (p : ZMod n → Bool) := p i = p j
  have h := two_cases P {i,j} (fun p g => ⟨p j,by simp [show p i = p j from g]⟩)
  rw [card_pair e] at h
  have m := missed (T:=T) μ inputs_total (fun p => ¬P p)
  simp only [not_not] at m
  change probability (iid μ) (fun p : T → ZMod n → Bool => ∀ t, P (p t)) ≤ _
  rw [m]
  have r : 1 - probability μ (fun p => ¬P p) = risk P := by
    rw [sub_eq_iff_eq_add,probability,risk,← sum_add_distrib,← inputs_total (n:=n)]
    exact sum_congr rfl fun p _ => by by_cases c : P p <;> simp [c]
  rw [r]
  apply pow_le_pow_left₀ _ (by linarith : risk P ≤ 1/2)
  exact sum_nonneg fun _ _ => by split; exact Complex.normSq_nonneg _; exact le_rfl

theorem shared_bound :
    probability (iid μ) (missedAny (T:=T) z) ≤ 2 * (1/2:ℝ)^Fintype.card T := by
  have h := matching_bound (T:=T) (next_ne z.val.1)
  have u := matching_bound (T:=T) (show z.val.1 ≠ z.val.1-1 from
    fun e => next_ne _ (eq_sub_iff_add_eq.mp e).symm)
  rw [two_mul]
  refine le_trans ?_ (add_le_add h u)
  rw [probability,probability,probability,← sum_add_distrib]
  refine sum_le_sum fun p _ => ?_
  have a : 0 ≤ iid μ p := prod_nonneg fun _ _ => Complex.normSq_nonneg _
  by_cases b : missedAny z p
  · rw [if_pos b]
    obtain ⟨i,j,s,w⟩ := b
    obtain ⟨k,g,d⟩ := obstacle z s
    have c : sameInputs z.val.1 k p := fun t => (d (p t) (w t)).symm
    rcases (sees_adj g).symm with rfl|rfl <;> rw [if_pos c] <;> split <;> linarith
  rw [if_neg b]; split_ifs <;> linarith

theorem repeated (a : ℕ) :
    probability (iid μ) (missedAny (T:=Fin a) z) ≤ 2 * (1/2:ℝ)^a := by
  simpa using shared_bound (T:=Fin a) z

end ClockNetwork.Records
