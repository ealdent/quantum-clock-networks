import Formal.RingTriangle

/-!
A uniform unassisted triangle gap from two off-code tests. These
configurations need no simultaneous quantum preparation. Each is a
product basis input and its weight is affine at every local step.
-/
noncomputable section
namespace RingTriangle
open RingMissing RingStation RingGraph RingObservation RingTensor RingProduct
open RingForest RingParity RingUncovered RingLimit RingGap RingAffine RingGram

universe u
variable {E : Type} [Fintype E] [DecidableEq E] {R : RingHaar.Ring E}
    {X : Links E (Fin 0)} {g : E → Three} {p : Three ≃ E}

def test (f : E → K) (M : States E K) : ℝ := (joint M f f).re

theorem fair (f : E → K) : Separate (test f) := by
  intro i M N h t
  have d : joint (mix t M N) f f = mix t (joint M f f) (joint N f f) :=
    product_mix Finset.univ (Function.Embedding.refl E) f f h t
  rw [test,d]
  simp only [test,mix,Complex.add_re,Complex.smul_re]

omit [DecidableEq E] in
theorem initial (f : E → K) : test f (reference E K) = base E K := by
  simp only [test,joint,reference,Matrix.of_apply,Matrix.smul_apply,Matrix.one_apply_eq,
    Complex.real_smul,mul_one,Finset.prod_const,Finset.card_univ,← Complex.ofReal_pow,
    Complex.ofReal_re,base]

omit [DecidableEq E] in
theorem pure (v : Rows E K) (f : E → K) :
    test f (rank v) = ‖amplitude v f‖^2 := by
  change (∏ i, pureBlock (v i) (f i) (f i)).re = _
  have d (i : E) : pureBlock (v i) (f i) (f i) = (↑(‖v i (f i)‖^2) : ℂ) :=
    star_square _
  simp only [d,← Complex.ofReal_prod,Complex.ofReal_re,amplitude,norm_prod,Finset.prod_pow]

theorem size (v : Rows E K) (U : Report E) (d i : E) (k : K) :
    ‖phaseRow v U d i k‖ = ‖v i k‖ := by
  simp only [phaseRow,norm_mul]
  split <;> simp [correction_norm]

theorem invariant (v : Rows E K) (U : Report E) (d : E) (f : E → K) :
    ‖amplitude (phaseRow v U d) f‖ = ‖amplitude v f‖ := by simp [amplitude,norm_prod,size]

theorem unit (v : Rows E K) (U : Report E) (d : E)
    (ok : ∀ i, BlockOK (rank v i)) : ‖phaseRow v U d‖ ≤ 1 := by
  apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
  intro i
  apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
  intro k
  rw [size]
  have h := (diag_le (ok i).positive k).trans (ok i).bound
  rw [rank,pure_diag] at h
  nlinarith

theorem bound (w : Blind R X p g) (d : E) {ε : ℝ} (ep : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (v : Rows E K) (U : Report E), (∀ i, BlockOK (rank v i)) →
      excess R X p g v ≤ ε + C * energy (signal (basis R X) v) U := by
  have cs : Continuous (fun v : Rows E K => signal (basis R X) v) := by
    apply continuous_pi
    intro s
    simp_rw [simple,amplitude]
    fun_prop
  have ce : Continuous (excess R X p g) := by
    unfold excess central amplitude
    simp_rw [simple,amplitude]
    fun_prop
  obtain ⟨C,hc,f⟩ := penalty (isCompact_closedBall (0 : Rows E K) 1) ce
    (continuous_residual.comp cs) (fun _ _ => residual_pos _) (fun _ _ => flat w _) ep
  have z : 0 ≤ multiplier E := by unfold multiplier; positivity
  refine ⟨C * multiplier E + 1,by positivity,?_⟩
  intro v U ok
  have h := f (phaseRow v U d) (by simpa [Metric.mem_closedBall] using unit v U d ok)
  simp only [excess,invariant,Function.comp_apply,← align_signal,center_align] at h
  apply h.trans
  rw [add_mul,one_mul,mul_assoc]
  exact add_le_add le_rfl ((mul_le_mul_of_nonneg_left (estimate U d) hc).trans
    (le_add_of_nonneg_right (energy_nonneg _ _)))

theorem gap [Nonempty E] (n : Fintype.card E = 3) (R : RingHaar.Ring E)
    (X : Links E (Fin 0)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {V : Type u} {T : History V}
      {H : V → States E K} {s : V → ℝ} {o : V},
      Trial (basis R X) R T H s o → s o ≤ RingScore.optimum (Fintype.card E) - δ := by
  let p : Three ≃ E := (Fintype.equivFinOfCardEq n).symm
  obtain ⟨g,w⟩ := missing R X p
  have r := (base_ok E K).1
  obtain ⟨C,hc,b⟩ := bound w (p 0) (by positivity : 0 < base E K / 4)
  have hs : 0 < coeffScore E K := mul_pos (by norm_num) (RingScore.scale_pos
    (Fintype.card_pos (α := E)) r)
  refine ⟨base E K / 4 / (C * coeffScore E K),by positivity,?_⟩
  intro V T H s o h
  let t := shuffle R X p g
  have z := T.compare (T.sub (T.mul (5/2) (h.process.fair _ (sector_separate (basis R X) ∅)))
    (T.add (h.process.fair _ (fair (t 1))) (h.process.fair _ (fair (t 2)))))
    (T.add (T.constant (base E K / 4)) (T.mul C h.fair_loss))
    (by
      intro i hi
      obtain ⟨v,U,hv,hl⟩ := h.loss_last i hi
      have ok := h.process.ok i
      rw [hv] at ok
      rw [hv,sector_pure,pure,pure,hl]
      simpa only [response,true_or,if_true] using b v U ok) o
  rw [h.initial,sector_ref,initial,initial,h.loss_root (by omega),← mul_assoc] at z
  apply le_sub_comm.mp
  rw [div_le_iff₀ (mul_pos hc hs),mul_comm]
  linarith

end RingTriangle
