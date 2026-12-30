import DeSitterBurstNorm
import DeSitterBurstDecay

/-! # Exact tail identity and Hilbert convergence under a common majorant -/
noncomputable section
namespace ADM.Quantum.HJ.Flow.DeSitter.Torus
open ADM.Gowdy
open ADM.Gowdy.UV (Step)
open Real Filter TorusSpace
open scoped Topology InnerProductSpace
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 4096
open Operator.Spectrum
open Operator.Spectrum.Occupation (Pattern vector word)

namespace Burst

variable (e : Catalog) (c t : ℝ) (B : Ordered e → ℂ)

theorem difference {A : Ordered e → ℂ} (ha : Summable (fun g => ‖A g‖^2))
    (hb : Summable (fun g => ‖B g‖^2)) :
    HasSum (term e c t (A-B)) (synth e c t A - synth e c t B) := by
  refine ((hasSum e c t A ha).sub (hasSum e c t B hb)).congr_fun (fun g => ?_)
  rw [term,term,term,Pi.sub_apply,sub_smul]

theorem distance_sq {A : Ordered e → ℂ} (ha : Summable (fun g => ‖A g‖^2))
    (hb : Summable (fun g => ‖B g‖^2)) :
    ‖synth e c t A - synth e c t B‖^2 = 2 * ∑' g, ‖A g-B g‖^2 := by
  have h := difference e c t B ha hb
  rw [← h.tsum_eq]
  exact norm_sq e c t _ ((iff_square e c t _).mp h.summable)

theorem tail_sq (hb : Summable (fun g => ‖B g‖^2)) (s : Finset (Ordered e)) :
    ‖synth e c t B - ∑ g ∈ s, term e c t B g‖^2 =
      2 * (∑' g : {g // g ∉ s}, ‖B g.val‖^2) := by
  classical
  let A := fun g => if g ∈ s then B g else 0
  have hA : Summable (fun g => ‖A g‖^2) :=
    (hasSum_sum_of_ne_finset_zero (s := s) (f := fun g => ‖A g‖^2)
      (fun g hg => by simp [A,hg])).summable
  have he : synth e c t A = ∑ g ∈ s, term e c t B g := by
    refine (tsum_eq_sum (f := term e c t A) (s := s) (fun g hg => by simp [term,A,hg])).trans ?_
    exact Finset.sum_congr rfl fun g hg => by simp [term,A,hg]
  rw [← he,distance_sq _ _ _ _ hb hA]
  have hd : Summable (fun g => ‖B g - A g‖^2) :=
    (iff_square e c t _).mp (difference e c t A hb hA).summable
  rw [← hd.sum_add_tsum_compl (s := s),
    Finset.sum_eq_zero (fun g hg => show ‖B g - A g‖^2 = 0 by simp [A,hg]),zero_add]
  congr 1
  apply tsum_congr
  intro g
  simp [A,show g.val ∉ s from g.property]

private theorem dominated_zero {X J : Type} {L : Filter X} (F : X → J → ℝ)
    (D : J → ℝ) (hs : Summable D) (h₀ : ∀ j, Tendsto (fun x => F x j) L (𝓝 0))
    (h : ∀ᶠ x in L, ∀ j, 0 ≤ F x j ∧ F x j ≤ D j) :
    Tendsto (fun x => ∑' j, F x j) L (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨s,ht⟩ := ((tendsto_tsum_compl_atTop_zero D).eventually (gt_mem_nhds (half_pos hε))).exists
  have hh : Tendsto (fun x => ∑ j ∈ s, F x j) L (𝓝 0) := by
    simpa using tendsto_finset_sum (f := fun j x => F x j) (a := fun _ => (0:ℝ)) s (fun j _ => h₀ j)
  filter_upwards [h,hh.eventually (gt_mem_nhds (half_pos hε))] with x hx hf
  have hm := Summable.of_nonneg_of_le (fun j => (hx j).1) (fun j => (hx j).2) hs
  have hf' : Summable (fun j : {j // j ∉ s} => F x j.val) := hm.subtype _
  have hs' : Summable (fun j : {j // j ∉ s} => D j.val) := hs.subtype _
  have he := hf'.tsum_le_tsum (fun j : {j // j ∉ s} => (hx j.val).2) hs'
  have ht' : (∑' j : {j // j ∉ s}, F x j.val) < ε/2 := he.trans_lt ht
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (tsum_nonneg (fun j => (hx j).1)),
    ← hm.sum_add_tsum_compl (s := s)]
  exact (add_lt_add hf ht').trans_eq (add_halves ε)

variable {X : Type} {L : Filter X} [L.NeBot]

theorem synth_tendsto (A : X → Ordered e → ℂ) (D : Ordered e → ℝ)
    (hs : Summable (fun g => D g ^ 2))
    (h₀ : ∀ g, Tendsto (fun x => A x g) L (𝓝 (B g)))
    (h : ∀ᶠ x in L, ∀ g, ‖A x g‖ ≤ D g) :
    Tendsto (fun x => synth e c t (A x)) L (𝓝 (synth e c t B)) := by
  have hb (g) : ‖B g‖ ≤ D g :=
    le_of_tendsto ((h₀ g).norm) (h.mono fun _ hx => hx g)
  have summ (v : Ordered e → ℂ) (hv : ∀ g, ‖v g‖ ≤ D g) : Summable (fun g => ‖v g‖^2) :=
    Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun g => pow_le_pow_left₀
      (norm_nonneg _) (hv g) _) hs
  have hd : Tendsto (fun x => ∑' g, ‖A x g - B g‖^2) L (𝓝 0) := by
    refine dominated_zero (fun x g => ‖A x g - B g‖^2) _ (hs.mul_left 4) ?_ ?_
    · intro g
      simpa using ((h₀ g).sub_const (B g)).norm.pow 2
    · filter_upwards [h] with x hx
      intro g
      refine ⟨sq_nonneg _,?_⟩
      have hn := (norm_sub_le (A x g) (B g)).trans (add_le_add (hx g) (hb g))
      exact (pow_le_pow_left₀ (norm_nonneg _) hn 2).trans_eq (by ring)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hm : Tendsto (fun x => √(2 * ∑' g, ‖A x g - B g‖^2)) L (𝓝 0) := by
    simpa using (hd.const_mul 2).sqrt
  refine hm.congr' (h.mono fun x hx => ?_)
  rw [← distance_sq e c t B (summ _ hx) (summ _ hb),Real.sqrt_sq (norm_nonneg _)]

theorem synth_tendsto_decay (A : X → Ordered e → ℂ) (C : ℝ)
    (h₀ : ∀ g, Tendsto (fun x => A x g) L (𝓝 (B g)))
    (h : ∀ᶠ x in L, ∀ g, ‖A x g‖ ≤ C / (sumK g.val)^4) :
    Tendsto (fun x => synth e c t (A x)) L (𝓝 (synth e c t B)) := by
  refine synth_tendsto e c t B A (fun g => C / (sumK g.val)^4) ?_ h₀ h
  simpa only [div_pow,← pow_mul,show 4*2 = 8 from rfl,mul_one_div] using
    (eighth_sum e).mul_left (C^2)

#print axioms difference
#print axioms distance_sq
#print axioms tail_sq
#print axioms synth_tendsto
#print axioms synth_tendsto_decay

end Burst

end ADM.Quantum.HJ.Flow.DeSitter.Torus
