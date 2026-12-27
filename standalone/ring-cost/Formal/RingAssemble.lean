import Formal.RingDivide

/-!
Both incidence tables give actual embeddings. Composing the graph,
column, and score theorems gives the lower bound in the case where
the auxiliary links admit a connected cover.
-/
noncomputable section
namespace RingAssemble
open RingStation RingGraph RingWiring RingLocal RingTensor RingGrid RingRouting
open RingBundle RingRows RingSignal RingCode RingPort RingDivide
open RingGap RingAffine RingObservation

theorem split_pair (x y : Four) : x = y ↔ hi x = hi y ∧ lo x = lo y := by
  constructor
  · rintro rfl
    exact ⟨rfl,rfl⟩
  · rintro ⟨a,b⟩
    rw [← pair_bits x,a,b,pair_bits]

theorem one_label (p : Site) (hp : p ∈ used .single) (x y u v : Four) (a b : Bit) :
    accessOne p x y u v ∧ visible p .endA .endC a b ↔
      single small x y a p = single small u v b p := by
  cases p <;> simp [RingSignal.used] at hp
  all_goals simp [accessOne,visible,touches,single,split_pair]

theorem two_label (p : Site) (x y u v : Four) (a b c d : Bit) :
    accessTwo p x y u v ∧ (visible p .endA .hubB a b ∧ visible p .endC .hubB c d) ↔
      double small x y (a,c) p = double small u v (b,d) p := by
  cases p <;> simp [accessTwo,visible,touches,double,split_pair,and_comm,and_assoc]

variable {E L : Type} [Fintype E] [DecidableEq E] [Fintype L] [DecidableEq L]
    {R : RingHaar.Ring E} {X : Links E L}

theorem bundle_one (a : One R X) : Nonempty (Grouping (basis R X) .single small) := by
  apply assemble (oneGroup a) _ (one_onto a) (divideOne a.link)
  intro p x y f u v h
  simp only [oneGroup,one_sight,one_assist,← and_assoc]
  exact and_congr_left' (one_label _ p.property x y u v (f a.link) (h a.link))

theorem bundle_two (a : Two R X) : Nonempty (Grouping (basis R X) .double small) := by
  apply assemble (twoGroup a) _ (two_onto a) (divideTwo a.left a.right a.ne)
  intro p x y f u v h
  simp only [twoGroup,two_sight,two_assist]
  rw [← and_assoc]
  exact and_congr_left' (two_label _ x y u v (f a.left) (h a.left) (f a.right) (h a.right))

universe u

theorem covered_gap [Nonempty E] {C : Finset E} (many : 4 ≤ Fintype.card E)
    (cov : Covers R C) (conn : Connected X C)
    (low : Fintype.card L < (Fintype.card E + 1)/2) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {V : Type u} {T : History V}
      {H : V → States E (Input L)} {s : V → ℝ} {o : V},
      Trial (basis R X) R T H s o → s o ≤ RingScore.optimum (Fintype.card E) - δ := by
  have claim (m : Mode) (G : Grouping (basis R X) m small) :
      ∃ δ : ℝ, 0 < δ ∧ ∀ {V : Type u} {T : History V}
        {H : V → States E (Input L)} {s : V → ℝ} {o : V},
        Trial (basis R X) R T H s o → s o ≤ RingScore.optimum (Fintype.card E) - δ := by
    obtain ⟨δ,pos,le⟩ := Grouping.transfer.{u} G (by omega)
    exact ⟨δ,pos,fun h => le h⟩
  rcases network many cov conn low with a|a
  · exact claim _ (Classical.choice (bundle_one (Classical.choice a)))
  · exact claim _ (Classical.choice (bundle_two (Classical.choice a)))

end RingAssemble
