import ClockFlow.GoldSum

/-! Integrated squared error at most r^10 in two shifted tests
bounds the clock discrepancy by a constant times r². -/
noncomputable section
namespace ClockFlow.Golden
open Finset
variable {a x y r : ℝ} {n j : ℕ}

variable {f : ℝ → ℝ} {D : ℝ}


namespace Lifts
variable (l : Lifts f a r)
include l

theorem fluctuation (g : Ratio a) (s : Size r) (h : Band a x)
    (w : n*r^2 ≤ 24) (e : ∀ y, Band a y → |error f y| ≤ D) :
    |gain a f n x| ≤ 10678*r^2+D/10 := by
  have p : (Set.Icc (0:ℝ) (a+1)).Nonempty := ⟨x,h⟩
  have cont : Continuous (error f) := l.continuous.sub continuous_id
  obtain ⟨u,k,b⟩ := isCompact_Icc.exists_isMaxOn p cont.continuousOn
  obtain ⟨v,d,c⟩ := isCompact_Icc.exists_isMinOn p cont.continuousOn
  have m : gain a f n u ≤ 0 := sub_nonpos.mpr (b (Band.stay k g n))
  have j : 0 ≤ gain a f n v := sub_nonneg.mpr (c (Band.stay d g n))
  rw [abs_le]
  constructor
  · linarith only [j,(abs_le.mp (l.changes g s h d w e)).1]
  · linarith only [m,(abs_le.mp (l.changes g s h k w e)).2]

theorem improve (g : Ratio a) (s : Size r) (h : Band a x)
    (e : ∀ y, Band a y → |error f y| ≤ D) :
    |error f x| ≤ 10680*r^2+D/10 := by
  have v := s.pos
  have d : 0 ≤ D := (abs_nonneg _).trans (e x h)
  have k : r^2 < 1 := by nlinarith [s.small]
  have p : Band a 1 := ⟨by norm_num,by linarith [g.lower]⟩
  rw [abs_le]
  constructor
  · by_cases z : x ≤ 2*r^2
    · unfold error
      linarith [l.inc h.1,l.zero,sq_nonneg r]
    obtain ⟨j,w,b,c⟩ := g.arrive (sq_pos_of_pos v) k.le p
      (show r^2 < x-r^2 by linarith) (by linarith [h.2,sq_pos_of_pos v])
    have u := (abs_le.mp (l.fluctuation g s p w e)).1
    unfold gain error at u
    unfold error
    linarith [l.inc (show walk a j 1 ≤ x by linarith),l.unit]
  · obtain ⟨j,w,b,c⟩ := g.arrive (sq_pos_of_pos v) k.le h k (by linarith [g.lower])
    have u := (abs_le.mp (l.fluctuation g s h w e)).1
    unfold gain error at u
    unfold error
    linarith [l.inc c,l.unit,sq_nonneg r]

theorem fifth (g : Ratio a) (s : Size r) (h : Band a x) :
    |f x-x| ≤ 12000*r^2 := by
  have p : (Set.Icc (0:ℝ) (a+1)).Nonempty := ⟨x,h⟩
  have cont : Continuous (fun y => |error f y|) := (l.continuous.sub continuous_id).abs
  obtain ⟨u,k,b⟩ := isCompact_Icc.exists_isMaxOn p cont.continuousOn
  have v := l.improve g s k (D := |error f u|) (fun _ d => b d)
  change |error f x| ≤ _
  exact (b h).trans (by linarith [sq_nonneg r])

end Lifts
end ClockFlow.Golden
