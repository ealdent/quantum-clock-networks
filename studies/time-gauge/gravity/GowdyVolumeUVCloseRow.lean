import GowdyProductSlot

/-! # Graph approximation under a strong limit of tensor cutoffs

In a finite change of word only the first slots use the pulled-back row.
The remaining slots give the tail of the original series. Neither linearity
nor boundedness of the individual row functions is needed.
-/
noncomputable section
namespace ADM.Gowdy.VolumeUVProduct
open Filter Product
open scoped Topology

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {h : Vacuum H} {f : Word h} {U : ℕ → Op H} {P : Op (Space h)}
variable {R : ℕ → H → H} {x y : Space h}

theorem cutoff_slot (f : Word h) (U : ℕ → Op H) (N n : ℕ) (v : H) :
    cutoff h U N (slot f n v) =
      slot (change (Finset.range N) U f) n (if n ∈ Finset.range N then U n v else v) := by
  rw [slot_apply,cutoff_ket,slot_apply]
  apply congrArg ket
  apply Subtype.ext
  funext i
  by_cases hi : i = n <;> simp [fill,change_apply,hi]

theorem cutoff_row (f : Word h) (U : ℕ → Op H) (R : ℕ → H → H)
    {N J : ℕ} (hNJ : N ≤ J) :
    let g := change (Finset.range N) U f
    cutoff h U N (((∑ n ∈ Finset.range J, slot f n (R n (f.val n))) -
      ∑ n ∈ Finset.range N, slot f n (R n (f.val n))) +
      ∑ n ∈ Finset.range N, slot f n ((U n).symm (R n (U n (f.val n))))) =
      ∑ n ∈ Finset.range J, slot g n (R n (g.val n)) := by
  dsimp only
  have hs := Finset.range_mono hNJ
  rw [← Finset.sum_sdiff_eq_sub hs,map_add,map_sum,map_sum]
  refine Eq.trans ?_ (Finset.sum_sdiff hs)
  congr 1
  · apply Finset.sum_congr rfl
    intro n hn
    simp only [cutoff_slot,change_apply,if_neg (Finset.mem_sdiff.mp hn).2]
  · apply Finset.sum_congr rfl
    intro n hn
    simp only [cutoff_slot,change_apply,if_pos hn,LinearIsometryEquiv.apply_symm_apply]

/-- The sum on each finitely changed word exists, and these graph values
converge to the prescribed sum of the transported rows. -/
theorem row_approx
    (hc : ∀ v, Tendsto (fun N => cutoff h U N v) atTop (𝓝 (P v)))
    (hx : Tendsto (fun N => ∑ n ∈ Finset.range N, slot f n (R n (f.val n))) atTop (𝓝 x))
    (hy : Tendsto (fun N => ∑ n ∈ Finset.range N,
      P (slot f n ((U n).symm (R n (U n (f.val n)))))) atTop (𝓝 y)) :
    ∃ z : ℕ → Space h, Tendsto z atTop (𝓝 y) ∧ ∀ N,
      let g := change (Finset.range N) U f
      Tendsto (fun J => ∑ n ∈ Finset.range J, slot g n (R n (g.val n))) atTop (𝓝 (z N)) := by
  let X (N : ℕ) := ∑ n ∈ Finset.range N, slot f n (R n (f.val n))
  let B (N : ℕ) := ∑ n ∈ Finset.range N, slot f n ((U n).symm (R n (U n (f.val n))))
  have hB : Tendsto B atTop (𝓝 (P.symm y)) := by
    have ht := P.symm.continuous.continuousAt.tendsto.comp hy
    simpa only [Function.comp_def,map_sum,LinearIsometryEquiv.symm_apply_apply] using ht
  refine ⟨fun N => cutoff h U N ((x - X N) + B N),?_,?_⟩
  · have ht := ((tendsto_const_nhds (x := x)).sub hx).add hB
    rw [sub_self,zero_add] at ht
    have hp := hc (P.symm y)
    rw [P.apply_symm_apply] at hp
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [Metric.tendsto_nhds.mp ht (ε/2) (half_pos hε),
      Metric.tendsto_nhds.mp hp (ε/2) (half_pos hε)] with N hN hP
    refine (dist_triangle _ (cutoff h U N (P.symm y)) _).trans_lt ?_
    rw [(cutoff h U N).isometry.dist_eq]
    exact add_halves ε ▸ add_lt_add hN hP
  · intro N
    have ht := (hx.sub (tendsto_const_nhds (x := X N))).add (tendsto_const_nhds (x := B N))
    refine ((cutoff h U N).continuous.continuousAt.tendsto.comp ht).congr' ?_
    filter_upwards [eventually_ge_atTop N] with J hJ
    exact cutoff_row f U R hJ

#print axioms cutoff_slot
#print axioms cutoff_row
#print axioms row_approx

end ADM.Gowdy.VolumeUVProduct
