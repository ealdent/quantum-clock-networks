import ModularTime.AngleRoot

open Finset Polynomial Filter Topology
open scoped ComplexConjugate
noncomputable section
namespace ModularTime.Krylov
variable {I : Type*} [Fintype I] [DecidableEq I]
namespace Bandwidth
open Real
namespace Crossing
variable {a u v : ℝ}

open Classical in
def angle (a v : ℝ) :=
  if h : ∃ u, u ∈ Set.Ioo 0 (π/3) ∧ fit a u v = 0 then h.choose else (0:ℝ)

theorem solution (l : π ≤ a) (w : v ∈ square) :
    angle a v ∈ Set.Ioo 0 (π/3) ∧ fit a (angle a v) v = 0 := by
  rw [angle,dif_pos (solve l w)]
  exact (solve l w).choose_spec

theorem angle_mem (l : π ≤ a) (w : v ∈ square) : angle a v ∈ small :=
  Set.Ioo_subset_Icc_self (solution l w).1

theorem through (l : π ≤ a) : ContinuousOn (angle a) square := by
  intro v w
  apply tendsto_order.mpr
  obtain ⟨⟨p,r⟩,e⟩ := solution l w
  have q (b : ℝ) : Continuous (fit a b) := by unfold fit;fun_prop
  constructor
  · intro b h
    by_cases k : b < 0
    · filter_upwards [self_mem_nhdsWithin] with z m using k.trans (solution l m).1.1
    have u : b ∈ small := ⟨le_of_not_gt k,(h.trans r).le⟩
    have j : 0 < fit a b v := by rw [← e];exact falling l w u (angle_mem l w) h
    have t : ∀ᶠ z in 𝓝 v, 0 < fit a b z := (q b).continuousAt.eventually (lt_mem_nhds j)
    filter_upwards [self_mem_nhdsWithin,t.filter_mono nhdsWithin_le_nhds] with z y m
    by_contra! n
    have g := (falling l y).antitoneOn (angle_mem l y) u n
    exact m.not_ge (g.trans_eq (solution l y).2)
  intro b h
  by_cases k : π/3 < b
  · filter_upwards [self_mem_nhdsWithin] with z m using (solution l m).1.2.trans k
  have u : b ∈ small := ⟨(p.trans h).le,le_of_not_gt k⟩
  have j : fit a b v < 0 := by rw [← e];exact falling l w (angle_mem l w) u h
  have t : ∀ᶠ z in 𝓝 v, fit a b z < 0 := (q b).continuousAt.eventually (gt_mem_nhds j)
  filter_upwards [self_mem_nhdsWithin,t.filter_mono nhdsWithin_le_nhds] with z y m
  by_contra! n
  have g := (falling l y).antitoneOn u (angle_mem l y) n
  exact m.not_ge (le_trans (solution l y).2.ge g)

def alignment (a v : ℝ) :=
  (a+π+v)*sin v*cos (angle a v)-(a+angle a v)*cos v*sin (angle a v)

theorem continuous_alignment (l : π ≤ a) : ContinuousOn (alignment a) square := by
  have g := through l
  unfold alignment
  fun_prop

end Crossing

end Bandwidth

end ModularTime.Krylov
end
