import ClockFlow.SnapshotLaw
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Algebra.Monoid

/-! The admissible laws form a compact family. An optimizer for a
symmetric test can always be taken symmetric, even if directed weights are allowed. -/
noncomputable section
namespace ClockFlow.Snapshot
open Finset
variable {I E B : Type*} [Fintype I] {p : I → ℝ} {d : I → E} {b : I → B}
  {w v : I → I → ℝ} {i j k l : I}

def mix (t : ℝ) (w v : I → I → ℝ) (i j : I) :=
  (1-t)*w i j+t*v i j

theorem Law.mix_ok (a : Law d p w) (c : Law d p v)
    {t : ℝ} (h : t ∈ Set.Icc (0:ℝ) 1) : Law d p (mix t w v) := by
  constructor
  · intro i j
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr h.2) (a.pos _ _)) (mul_nonneg h.1 (c.pos _ _))
  · intro i
    simp only [mix,sum_add_distrib,← mul_sum,a.row,c.row]
    ring
  · intro j
    simp only [mix,sum_add_distrib,← mul_sum,a.col,c.col]
    ring
  intro i j h
  simp [mix,a.keep i j h,c.keep i j h]

theorem mix_mean (t : ℝ) (w v f : I → I → ℝ) :
    mean (mix t w v) f = (1-t)*mean w f+t*mean v f := by
  simp only [mean,mix,add_mul,mul_assoc,sum_add_distrib,← mul_sum]

private theorem closed_all {X : Type*} [TopologicalSpace X] {Y : Sort*}
    {r : X → Y → Prop} (c : ∀ y, IsClosed {x | r x y}) :
    IsClosed {x | ∀ y, r x y} := by
  rw [Set.setOf_forall]
  exact isClosed_iInter c

theorem Law.compact (d : I → E) (p : I → ℝ) : IsCompact {w | Law d p w} := by
  have ev (i j : I) : Continuous (fun w : I → I → ℝ => w i j) :=
    (continuous_apply j).comp (continuous_apply i)
  have c : IsClosed {w | Law d p w} := by
    have k : {w | Law d p w} = {w : I → I → ℝ | (∀ i, ∑ j, w i j=p i) ∧
        (∀ j, ∑ i, w i j=p j) ∧ (∀ i j, 0 ≤ w i j) ∧ (∀ i j, d i ≠ d j → w i j=0)} :=
      Set.ext fun _ => ⟨fun h => ⟨h.row,h.col,h.pos,h.keep⟩,fun h => ⟨h.2.2.1,h.1,h.2.1,h.2.2.2⟩⟩
    rw [k]
    exact (closed_all fun i => isClosed_eq
      (continuous_finset_sum _ fun j _ => ev i j) continuous_const).inter
      ((closed_all fun j => isClosed_eq
        (continuous_finset_sum _ fun i _ => ev i j) continuous_const).inter
      ((closed_all fun i => closed_all fun j =>
        isClosed_le continuous_const (ev i j)).inter
      (closed_all fun i => closed_all fun j =>
        closed_all fun _ => isClosed_eq (ev i j) continuous_const)))
  exact isCompact_Icc.of_isClosed_subset c
    (fun w h => ⟨show (0:I → I → ℝ) ≤ w from h.pos,
      show w ≤ (fun i _ => p i) from h.bound⟩)

end ClockFlow.Snapshot
