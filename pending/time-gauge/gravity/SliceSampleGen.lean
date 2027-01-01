import SliceSampleGenBase

/-! # Exact off-shell deformation algebra for finite history cells -/
noncomputable section
namespace ADM.Slice.Sample
open MeasureTheory Pair
set_option synthInstance.maxHeartbeats 330000
set_option synthInstance.maxSize 3700
set_option maxHeartbeats 1300000

variable {S : Finset X} {N M : X → ℝ} {B C : X → X}
  {ι : Type*} [Fintype ι] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

private theorem post_zero_op {f : Frame} (Ψ : ↥(domain f S E)) :
    post f S (0 : Op E) Ψ = 0 :=
  Subtype.ext (funext fun _ => rfl)

section
variable [DecidableEq ι] (b : Direct.Bundle) (P : ι → Op E) (r : ι → ℝ)
  (h : ℝ) (hn : Regular S ℝ N) (hb : Regular S X B)
  (hm : Regular S ℝ M) (hc : Regular S X C)
  (hp : ∀ i j, P i * P j = if i = j then P i else 0)

include hp in
theorem gen_mul_diagonal (Ψ : ↥(domain b.patch S E)) :
    (gen b P r h hn hb * gen b P r h hm hc) Ψ =
      ∑ i, post b.patch S (P i)
        (generator E h (Direct.Bundle.point (b.inside (r i)) hn hb)
          (generator E h (Direct.Bundle.point (b.inside (r i)) hm hc) Ψ)) := by
  rw [gen_mul_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i]
  · rw [hp,if_pos rfl]
  · intro j _ hj
    rw [hp,if_neg (Ne.symm hj),post_zero_op]
  exact fun hi => (hi (Finset.mem_univ i)).elim

include hp in
/-- Orthogonal idempotents suffice. They need neither sum to the identity
nor arise from a Hilbert space representation. -/
theorem hypersurface :
    gen b P r h hn hb * gen b P r h hm hc - gen b P r h hm hc * gen b P r h hn hb =
      raised b P r h hn hb hm hc := by
  apply LinearMap.ext
  intro Ψ
  rw [LinearMap.sub_apply,gen_mul_diagonal b P r h hn hb hm hc hp,
    gen_mul_diagonal b P r h hm hc hn hb hp,← Finset.sum_sub_distrib,raised_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← map_sub]
  apply congrArg (post b.patch S (P i))
  exact LinearMap.congr_fun (generator_bracket E h (Direct.Bundle.point (b.inside (r i)) hn hb)
    (Direct.Bundle.point (b.inside (r i)) hm hc)
    (Direct.Bundle.move (Direction.compose (b.chart (r i)) hn hb hm hc))
    (fun _ hg => bracket_germ (f:=b.chart (r i)) hg hn hb hm hc)) Ψ

end

variable [MeasurableSpace ι] [MeasurableSingletonClass ι]

theorem proj_hypersurface (b : Direct.Bundle) (tag : ℝ → ι) (htag : Measurable tag)
    (r : ι → ℝ) (h : ℝ) (hn : Regular S ℝ N) (hb : Regular S X B)
    (hm : Regular S ℝ M) (hc : Regular S X C) :
    gen b (Cell.proj tag htag) r h hn hb * gen b (Cell.proj tag htag) r h hm hc -
    gen b (Cell.proj tag htag) r h hm hc * gen b (Cell.proj tag htag) r h hn hb =
      raised b (Cell.proj tag htag) r h hn hb hm hc := by
  classical
  exact hypersurface b (Cell.proj tag htag) r h hn hb hm hc (Cell.proj_mul tag htag)

variable {b : Direct.Bundle} {T : ℝ → Surface → ℂ}
  (ht : Direct.Symbolic b S T) (ψ : Shift.H) (tag : ℝ → ι) (htag : Measurable tag)
  (r : ι → ℝ) (h : ℝ) (hn : Regular S ℝ N) (hb : Regular S X B)
  (hm : Regular S ℝ M) (hc : Regular S X C)

theorem gen_atom :
    gen b (Cell.proj tag htag) r h hn hb (atom ht ψ tag htag r) =
      atom ((ht.delta hn hb).scale (-Complex.I * (h:ℂ))) ψ tag htag r := by
  rw [gen_apply]
  conv_rhs => rw [atom]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [post_generator,post_proj_atom,tensor_generator]
  rfl

/-- The sampled raised generator on a symbolic input, in terms of two
ordered derivatives. This expression requires no joint smoothness of
the inverse induced metrics over the history parameter. -/
theorem raised_atom :
    raised b (Cell.proj tag htag) r h hn hb hm hc (atom ht ψ tag htag r) =
      atom ((((ht.delta hm hc).scale (-Complex.I * (h:ℂ))).delta hn hb).scale
        (-Complex.I * (h:ℂ))) ψ tag htag r -
      atom ((((ht.delta hn hb).scale (-Complex.I * (h:ℂ))).delta hm hc).scale
        (-Complex.I * (h:ℂ))) ψ tag htag r := by
  rw [← proj_hypersurface,LinearMap.sub_apply,Module.End.mul_apply,Module.End.mul_apply,
    gen_atom,gen_atom,gen_atom,gen_atom]

#print axioms gen_mul_diagonal
#print axioms hypersurface
#print axioms proj_hypersurface
#print axioms gen_atom
#print axioms raised_atom
end ADM.Slice.Sample
