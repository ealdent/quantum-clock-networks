import Formal.ClockOverlapRealized

/-! Compose the local apparatus, all of its stationary zero-energy
states, the measured orientation and the whole two-bank resident.
At the six-cell witness the ambiguity survives even if one orientation
has been selected with certainty. -/
noncomputable section
namespace ClockNetwork.Overlap.RingPair
open Wire Resident Classical
open Pair (Row LearnedBoth)
open Resident.Ring (turn Mask)
variable {n : ℕ} [NeZero n]

theorem all_ground (h : 2 ≤ n) (f : Row n → ℂ) :
    (instrument n).energy f = 0 ↔ (∀ r, ¬ Admitted r → f r = 0) ∧ Matches f := by
  have e (r : Row n) : (instrument n).cost r ≠ 0 ↔ ¬ Admitted r := (cheapest r).not
  rw [Law.energy_zero,Law.Fit]
  simp only [e]
  refine and_congr_right fun a => ?_
  constructor
  · intro k r s u v t
    rcases t with t|t
    · obtain ⟨p,rfl⟩ := present h u v t
      exact (k p r).symm
    · obtain ⟨p,rfl⟩ := present h v u t
      exact k p s
  · intro k p r
    by_cases b : Admitted r
    · obtain ⟨u,t|t⟩ := inside h b p
      · rw [t]
      · exact (k _ _ b u (Or.inl t)).symm
    · have c : ¬ Admitted ((instrument n).move p r) := by
        intro z
        have t := (inside h z p).1
        rw [(instrument n).twice p r] at t
        exact b t
      rw [a _ b,a _ c]

def oriented (b : Bool) (r : Row n) : ℂ :=
  if Admitted r ∧ side r = b then 1 else 0

theorem achieved (h : 2 ≤ n) (b : Bool) : (instrument n).energy (oriented b) = 0 := by
  rw [all_ground h]
  exact ⟨fun r t => by simp [oriented,t],fun r s u v t => by
    simp [oriented,u,v,invariant h _ _ u v t]⟩

theorem definite (x : Word 6) : oriented false (spread x 2) = 1 := by
  have e := spread_ok (by decide : 2 ≤ 6) x 2 (by decide)
  have u : (spread x 2).1.flags 2 ≠ (spread x 2).2.flags 2 := by
    simp [spread,page,Ring.stripe]
  have p := local_read (by decide) e u
  rw [oriented,if_pos]
  refine ⟨e,p.trans ?_⟩
  change Ring.bad (Ring.stripe true 3 : Mask 6) 2 = false
  decide

theorem no_test {X : Type} (x : Word 6) (f : Row 6 → ℂ) (t : (instrument 6).energy f = 0)
    (test : Law (Row 6) (Fin 6 × Bool) → (Row 6 → ℂ) → Row 6 → X) :
    let r := spread x 2
    LearnedBoth (both turn.symm r) r x.data 2 ∧ ¬ LearnedBoth (both turn r) r x.data 2 ∧
    ¬ LearnedBoth r r x.data 2 ∧
    test (instrument 6) (f ∘ both turn.symm) r = test (instrument 6) (f ∘ both turn) r := by
  have h : 2 ≤ 6 := by decide
  obtain ⟨a,k⟩ := (all_ground h f).mp t
  obtain ⟨_,l,m⟩ := fixed_wave h k a
  obtain ⟨u,v,w⟩ := novel x 1 (by decide)
  exact ⟨u,v,w,by rw [l,m]⟩

end ClockNetwork.Overlap.RingPair
