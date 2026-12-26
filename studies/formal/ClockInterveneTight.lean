import Formal.ClockInterveneLadderRead

/-! Sharpness for guessing a setting when the difference is available at scoring. A stationary finite ladder can return the first setting modulo its length. This is a separate scoring task from the four-comparison likelihood experiment. -/
noncomputable section
namespace ClockNetwork.Intervene.Visibility
open Sector PairTest Carrier Complex Finset
open scoped ComplexConjugate

namespace Decision
namespace Ladder
open scoped Classical
variable {k m : ℕ}
variable [NeZero k] [NeZero m]

/-- A reply codebook known to the scorer. At each fixed difference,
the first k questions use the short codes. Extra codes are available
for all other questions, so a perfect response exists without the constraint. -/
def code (k : ℕ) [NeZero k] (q : Question m) : Reply k m :=
  if rank q < k then .inl (residue k q) else .inr q.1

def ideal (k : ℕ) [NeZero k] (q : Question m) (y : Reply k m) :=
  if y = code k q then (1:ℝ) else 0

omit [NeZero m] in
theorem labels {q w : Question m} (d : difference q = difference w) (z : code k q = code k w) :
    q = w := by
  by_contra e
  have c := first_ne d e
  have h := same_difference.mp d
  unfold code at z
  split_ifs at z with a b b
  · have u : Nat.ModEq k q.1.val w.1.val := congrArg Fin.val (Sum.inl.inj z)
    unfold rank at a b
    exact c (u.eq_of_abs_lt (abs_lt.mpr (by omega)))
  exact c (congrArg Fin.val (Sum.inr.inj z))

omit [NeZero m] in
theorem scored (q : Question m) : wins difference (ideal k) q (code k q) := by
  intro r a d
  have g : code k q ≠ code k r := fun p => a (labels d p.symm)
  simp [ideal,g]

theorem achieved {t : ℝ} (a : t ≠ 0) :
    score difference (ideal (m := m) k) (fun q =>
      (probeAll k m).output (expose (level t) (fun _ => 0) t (outer wavePair) q)) =
      capacity m k := by
  let f (q : Question m) := (probeAll k m).output
    (expose (level t) (fun _ => 0) t (outer wavePair) q)
  have s (q : Question m) : Prob (f q) :=
    (probeAll k m).valid (exposed_state _ _ _ pair_valid _)
  apply le_antisymm
  · have v := hidden_cap (level (k := k) t) (fun _ => 0) (fun x : Fin k => -level t x) t
      pair_valid (by simpa [combined] using total_fixed k t)
      (label := id) (fun _ _ e => by simp only [id_eq] at e; rw [e]) (probeAll k m) (ideal k (m := m))
    rwa [Fintype.card_fin] at v
  change capacity m k ≤ score difference (ideal k) f
  rw [capacity,← counted,score]
  simp only [Question,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul]
  refine div_le_div_of_nonneg_right (sum_le_sum fun q _ => ?_) (by positivity)
  have u (v : Reply k m) (_ : v ∈ univ) :
      0 ≤ if wins difference (ideal k) q v then f q v else 0 := by
    split
    · exact (s q).pos _
    exact le_rfl
  by_cases e : rank q < k
  · have g := single_le_sum u (mem_univ (code k q))
    rw [if_pos (scored q),code,if_pos e] at g
    rw [leading,if_pos e,← observed (k := k) a q]
    exact g
  rw [leading,if_neg e]
  exact sum_nonneg u

omit [NeZero m] in
theorem normalized (q : Question m) : Prob (ideal k q) := by
  constructor
  · intro y
    unfold ideal
    split <;> norm_num
  simp [ideal]

/-- Consider any finite test with a strict likelihood scorer at
fixed difference. The bound holds for all of them. One codebook
attains it, using only a stationary pair and a conserving readout. -/
theorem sharp {t : ℝ} (a : t ≠ 0) :
    (∀ {X Y O : Type} [Fintype X] [Fintype Y] [Fintype O],
    ∀ (H K : X → ℝ) (E : Y → ℝ) (r : Table (X × Y)) (label : Y → Fin k),
    State r → Invariant (sumLaw (fun x => H x + K x) E) r →
    sameWave E t label → ∀ (F : Detector (X × Y) O) (p : Question m → O → ℝ),
    score difference p (fun q => F.output (expose H K t r q)) ≤ capacity m k) ∧
    ∃ (r : Table (Port k)) (F : Detector (Port k) (Reply k m))
      (p : Question m → Reply k m → ℝ),
      State r ∧ Invariant (combined k t) r ∧ (∀ q, Prob (p q)) ∧
      (∀ y, Invariant (combined k t) (F.E y)) ∧
      score difference p (fun q => F.output (expose (level t) (fun _ => 0) t r q)) =
        capacity m k := by
  constructor
  · intro X Y O _ _ _ H K E r label s v b F p
    simpa only [Fintype.card_fin] using hidden_cap H K E t s v b F p
  exact ⟨_,_,ideal k,pair_valid,total_fixed k t,normalized,conserving t,achieved a⟩

end Ladder
end Decision

end ClockNetwork.Intervene.Visibility
