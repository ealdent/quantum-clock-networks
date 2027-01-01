import DeSitterWickAction

/-! # The parity of a physical TT occupation pattern -/
noncomputable section
namespace ADM.Quantum.HJ.Flow.DeSitter.Torus
open ADM.Gowdy
open Real Filter TorusSpace
open scoped Topology InnerProductSpace ComplexConjugate
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 4096
open Operator.Spectrum
open Operator.Spectrum.Occupation (Pattern vector word)

namespace Wick
open EinsteinVertex.Collinear (cutoff mem_cutoff cutoff_tendsto)
open HJ.TensorCubic (V)


def particles (w : Pattern) : ℕ := ∑ i ∈ w.support, degree (w i)

def paritySign (w : Pattern) := (-1 : ℂ)^particles w

theorem sign_sq (w : Pattern) : paritySign w * paritySign w = 1 := by
  rw [paritySign,← mul_pow]
  simp

theorem sign_real (w : Pattern) : conj (paritySign w) = paritySign w := by simp [paritySign]

theorem sign_extend (w : Pattern) (s : Finset ℕ) (hs : w.support ⊆ s) :
    paritySign w = (-1:ℂ)^(∑ i ∈ s, degree (w i)) := by
  apply congrArg (fun n : ℕ => (-1:ℂ)^n)
  exact Finset.sum_subset hs fun i _ hi => by simp [degree,Finsupp.notMem_support_iff.mp hi]

theorem sign_gain (n : Level) (q up : Bool) (h : root q up n ≠ 0) :
    (-1:ℂ)^degree (gain q up n) = -((-1:ℂ)^degree n) := by
  have p := root_positive h
  cases up with
  | true =>
    have e : degree (gain q true n) = degree n + 1 := by
      cases q <;> simp [degree,gain] <;> omega
    rw [e,pow_succ,mul_neg_one]
  | false =>
    have e : degree n = degree (gain q false n) + 1 := by
      cases q <;> simp [degree,gain,count] at * <;> omega
    rw [e,pow_succ,mul_neg_one,neg_neg]

theorem sign_jump (w : Pattern) (i : ℕ) (q up : Bool) (h : root q up (w i) ≠ 0) :
    paritySign (jump i q up w) = -paritySign w := by
  let s := insert i (w.support ∪ (jump i q up w).support)
  have hw : w.support ⊆ s := Finset.subset_union_left.trans (Finset.subset_insert _ _)
  have hj : (jump i q up w).support ⊆ s := Finset.subset_union_right.trans (Finset.subset_insert _ _)
  have hi : i ∈ s := Finset.mem_insert_self _ _
  rw [sign_extend _ s hj,sign_extend w s hw,← Finset.add_sum_erase _ _ hi,
    ← Finset.add_sum_erase s (fun n => degree (w n)) hi,
    jump_here,pow_add,pow_add,sign_gain _ _ _ h,neg_mul]
  have t : ∑ k ∈ s.erase i, degree (jump i q up w k) = ∑ k ∈ s.erase i, degree (w k) := by
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [jump_away (Finset.mem_erase.mp hk).1]
  rw [t]

theorem sign_target (e : Catalog) (g : Triad) (q : Bool) (j : Signs) (w : Pattern)
    (h : ladder e g q j w ≠ 0) :
    paritySign (target e g q j w) = -paritySign w := by
  obtain ⟨hi,hj,hl⟩ := (live _ _ _ _ _).mp h
  have hj' : root q j.2.1 (jump (g.i e) q j.1 w (g.j e)) ≠ 0 := by
    rw [jump_away (g.ij e).symm]; exact hj
  have hl' : root (!q) j.2.2 (jump (g.j e) q j.2.1 (jump (g.i e) q j.1 w) (g.l e)) ≠ 0 := by
    rw [jump_away (g.jl e).symm,jump_away (g.il e).symm]; exact hl
  rw [target,sign_jump _ _ _ _ hl',sign_jump _ _ _ _ hj',sign_jump _ _ _ _ hi,neg_neg]

#print axioms sign_sq
#print axioms sign_target
end Wick
end ADM.Quantum.HJ.Flow.DeSitter.Torus
