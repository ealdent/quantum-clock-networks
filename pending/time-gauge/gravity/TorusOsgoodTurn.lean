import TorusOsgoodExtend

/-! # Translation charge of the real Poisson symbol -/
noncomputable section
namespace ADM.Quantum.Osgood
open Filter Set MeasureTheory
open scoped Topology InnerProductSpace ComplexConjugate Real
open AntiWick (Fock basis)
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 2500
set_option maxHeartbeats 750000
variable {κ ι : Type} {e : ι ↪ κ}

open AntiWick (turn Invariant)
open Bargmann (phase phase_norm)
open AntiWick.Infinite (AllMode component)
variable [DecidableEq ι] {F G : Probe ι} {w : ι → ℝ}

theorem turn_axis (w : ι → ℝ) (t : ℝ) (i : ι) (c : ℂ) (z : ι → ℂ) (r : ℝ) :
    turn w t (z + r • axis i c) = turn w t z + r • axis i (phase w t i * c) := by
  funext j
  by_cases hj : j = i
  · subst j
    simp only [turn,Pi.add_apply,Pi.smul_apply,axis,Pi.single_eq_same,mul_add,mul_smul_comm]
  simp [turn,axis,hj]

theorem along_turn (h : Invariant w F.value) (t : ℝ) (i : ι) (c : ℂ) (z : ι → ℂ) :
    along (axis i c) F.env.val z = along (axis i (phase w t i * c)) F.env.val (turn w t z) := by
  unfold along lineDeriv
  have he (r : ℝ) : F.env.val (z + r • axis i c) =
      F.env.val (turn w t z + r • axis i (phase w t i * c)) := by
    rw [← turn_axis]
    exact congrArg Complex.ofReal (h t _).symm
  simp only [he]

variable [Fintype ι]

theorem along_axis (hf : BddTwo F) (i : ι) (c : ℂ) (z : ι → ℂ) :
    along (axis i c) F.env.val z =
      (c.re:ℂ) * along (axis i 1) F.env.val z +
      (c.im:ℂ) * along (axis i Complex.I) F.env.val z := by
  have he : axis i c = c.re • axis i 1 + c.im • axis i Complex.I := by
    funext j
    by_cases hj : j = i
    · subst j
      simp [axis,Complex.real_smul]
    simp [axis,hj]
  simp only [along_eq hf.one.diff]
  rw [he,map_add,map_smul,map_smul,Complex.real_smul,Complex.real_smul]

theorem grad_turn (hf : BddTwo F) (h : Invariant w F.value) (t : ℝ) (i : ι) (z : ι → ℂ) :
    (hf.symbol.grad i).val z = phase w t i * (hf.symbol.grad i).val (turn w t z) := by
  rw [← (hf.symbol.first i).eq,← (hf.symbol.first i).eq]
  change annihilate i F.env.val z = phase w t i * annihilate i F.env.val (turn w t z)
  unfold annihilate partialZ
  rw [along_turn h t i 1 z,along_turn h t i Complex.I z,along_axis hf i (phase w t i * 1),
    along_axis hf i (phase w t i * Complex.I),mul_one,Complex.mul_I_re,Complex.mul_I_im,
    Complex.ofReal_neg,← Complex.re_add_im (phase w t i)]
  simp only [Complex.add_re,Complex.ofReal_re,Complex.mul_I_re,Complex.ofReal_im,
    neg_zero,add_zero,Complex.add_im,Complex.mul_I_im,zero_add]
  ring_nf
  rw [Complex.I_sq]
  ring

theorem poisson_invariant (hf : BddTwo F) (hg : BddTwo G)
    (hf' : Invariant w F.value) (hg' : Invariant w G.value) (h : ℝ) :
    Invariant w (poisson h hf.symbol hg.symbol).value := by
  intro t z
  have he : ordered hf.symbol hg.symbol (turn w t z) = ordered hf.symbol hg.symbol z := by
    apply Finset.sum_congr rfl
    intro i _
    have hs : phase w t i * conj (phase w t i) = 1 := by
      rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,phase_norm,one_pow,Complex.ofReal_one]
    rw [grad_turn hf hf' t i z,grad_turn hg hg' t i z,map_mul]
    linear_combination -(conj ((hf.symbol.grad i).val (turn w t z)) *
      (hg.symbol.grad i).val (turn w t z)) * hs
  exact congrArg (fun c : ℂ => 2/h * c.im) he

omit [Fintype ι] [DecidableEq ι] in
theorem Detector.Lifts.invariant {A : Detector} {e : ι ↪ AllMode} {F : Probe ι}
    (h : A.Lifts e F) (i : Fin 3) : Invariant (AntiWick.Infinite.component i ∘ e) F.value := by
  intro t z
  let x := put e 0 z
  have ha : x ∘ e = z := put_comp _ _ _
  have hb : turn (AntiWick.Infinite.component i) t x ∘ e = turn (AntiWick.Infinite.component i ∘ e) t z := by
    funext j
    change phase (AntiWick.Infinite.component i) t (e j) * (x ∘ e) j = phase (AntiWick.Infinite.component i) t (e j) * z j
    rw [ha]
  rw [← hb,← h,A.invariant,h,ha]

#print axioms poisson_invariant
#print axioms Detector.Lifts.invariant
end ADM.Quantum.Osgood
