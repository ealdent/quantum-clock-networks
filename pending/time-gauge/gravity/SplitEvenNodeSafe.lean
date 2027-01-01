import SplitEvenNodeFit

/-! Exact finite pair brackets for the weighted spatial generator. -/
noncomputable section
namespace ADM.Split.EvenNode
open SplitLimit TorusSpace SplitADM
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 1000000
set_option maxRecDepth 3000

open SplitWick

variable {n : ℕ} {A : Type} [Ring A] [Algebra ℂ A] {F : Family (Addr n Slot) A} {t : ℝ}

theorem pair_ball (hc : F.C = Grid.C t) (hn : 20 ≤ n) {x : Site n}
    {l m : List (Addr n Slot)} (hl : SeparatedPair l) (hm : inside x m) : F.Exact l m := by
  obtain ⟨a, b, rfl, ha, hb, hf | hf⟩ := hl
  · exact Split.pair_ball hc hn ⟨a, b, rfl, ha, hb, hf⟩ hm
  by_cases h : Close x a.1
  · apply F.exact_head
    apply separated hc
    intro c hc' d hd he
    obtain rfl := List.mem_singleton.mp hc'
    exact no_overlap hn hf (he.symm ▸ hm d hd) h
  · apply F.exact_left [a] b []
    apply separated hc
    intro c hc' d hd he
    obtain rfl := List.mem_singleton.mp hc'
    exact h (he.symm ▸ hm d hd)

theorem exact_normal (hc : F.C = Grid.C t) (hn : 20 ≤ n) {k u : E}
    (ho : Normal n k u) (r : ℝ) (X : Vec R) (f : R) :
    Exact F (grid n (blend r X)) (grid n (lapse k u f)) := by
  apply exact_grid
  intro x y
  have hx : (expand n (blend r X) x).On SeparatedPair := fit_blend x r X
  rw [lapse, expand]
  apply Exact.symm
  apply Exact.left_coeff
  apply Exact.symm
  rw [expand]
  exact (exact_words hx (ho.kinetic y) (fun _ _ hp hq => pair_ball hc hn hp hq.inside)).sum_right
    (exact_words hx (ho.curvature y) (fun _ _ hp hq => pair_ball hc hn hp hq.region))

theorem exact_shifts (n : ℕ) (r s : ℝ) (X Y : Vec R) :
    Exact (W.system n Slot) (grid n (blend r X)) (grid n (blend s Y)) :=
  mixed_exact (mixed_blend n r X) (mixed_blend n s Y)

theorem dc (r : ℝ) (X : Vec R) (f : R) : W.Safe (.fork (DB r X) (Laplace.CE f)) :=
  ⟨trivial, trivial, fun j =>
    exact_normal (F := W.system (W.index j) Slot) (t := Wave.Cube.siteScale (W.index j+1))
      rfl (W.index_ge j) (Laplace.fit_edge (W.index_ge j)) r X f⟩

theorem dc_centered (r : ℝ) (X : Vec R) (f : R) : W.Safe (.fork (DB r X) (C f)) :=
  ⟨trivial, trivial, fun j =>
    exact_normal (F := W.system (W.index j) Slot) (t := Wave.Cube.siteScale (W.index j+1))
      rfl (W.index_ge j) (fit_normal (W.index_ge j)) r X f⟩

theorem dd_mixed (r s : ℝ) (X Y : Vec R) : W.Safe (.fork (DB r X) (DB s Y)) :=
  ⟨trivial, trivial, fun j => exact_shifts (W.index j) r s X Y⟩

theorem dd (r : ℝ) (X Y : Vec R) : W.Safe (.fork (DB r X) (DB r Y)) :=
  dd_mixed r r X Y

#print axioms pair_ball
#print axioms exact_normal
#print axioms exact_shifts
#print axioms dc
#print axioms dc_centered
#print axioms dd_mixed
#print axioms dd

end ADM.Split.EvenNode
