import Formal.ClockContinuity

/-!
Changing the sign of the winding conjugates every basis amplitude.
It has no effect on any snapshot, including all hidden memory rows
and colors. Directed current is odd under this symmetry.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Resonance
open Token Circle

variable {n q : ℕ} [NeZero n] [Fact (2 < n)] [NeZero q]

open scoped ComplexConjugate
def marginal (w : Twin (Basis n q)) (x y : Basis n q) :=
  ∑ z, current (fun t => w t z) x y

theorem conjugate_flow (a b : ℂ) : flow (conj a) (conj b) = -flow a b := by
  rw [flow,starRingEnd_self_apply,mul_comm a (conj b)]
  exact flip_flow b a

variable (b : Bool) (x y : Basis n q) (e : (n:ZMod q) ≠ 0)
include e

omit [NeZero q] in
theorem real_rest : conj (rest n q x) = rest n q x := by
  by_cases k : Wall.Legal (rule n) x
  · obtain ⟨p,rfl⟩ := locate e k
    simp only [rest,locate_value e,pattern,plain,map_mul,Complex.conj_ofReal]
  simp [rest,outside e _ k]

omit [NeZero q] in
theorem reverse_travel : travel (!b) n q x = conj (travel b n q x) := by
  by_cases k : Wall.Legal (rule n) x
  · obtain ⟨p,rfl⟩ := locate e k
    simp only [travel,locate_value e,pattern,tone,map_mul,Complex.conj_ofReal,phase_conj]
  simp [travel,outside e _ k]

omit [NeZero q] in
theorem reverse_joint : joint (!b) n q x y = conj (joint b n q x y) := by
  simp only [joint,share,map_mul,map_add,real_rest _ e,reverse_travel b _ e,
    half,map_inv₀,Complex.conj_ofReal]

omit [NeZero q] in
theorem same_picture :
    Complex.normSq (joint (!b) n q x y) = Complex.normSq (joint b n q x y) := by
  rw [reverse_joint b _ _ e,Complex.normSq_conj]

theorem reversed : marginal (joint (!b) n q) x y = -marginal (joint b n q) x y := by
  simp only [marginal,current,reverse_joint b _ _ e,conjugate_flow,← sum_neg_distrib]
  exact sum_congr rfl fun i _ => by split <;> simp

theorem marginal_entry :
    marginal (joint b n q) x y = current (travel b n q) x y / 2 := by
  by_cases d : Wall.Bond (rule n) x y
  · simp only [marginal,current,if_pos d,flow,← mul_sum,← Complex.im_sum]
    have k := forgotten (modes b e) x y
    change Readout.dot (joint b n q x) (joint b n q y) =
      (conj (rest n q x)*rest n q y + conj (travel b n q x)*travel b n q y)/2 at k
    unfold Readout.dot at k
    rw [k,Complex.div_ofNat_im,Complex.add_im]
    have h : (conj (rest n q x)*rest n q y).im = 0 := by
      have t := Complex.conj_im (conj (rest n q x)*rest n q y)
      simp only [map_mul,real_rest _ e] at t ⊢
      linarith
    rw [h]; ring
  simp [marginal,current,d]

theorem marginal_balance : ∑ y, marginal (joint b n q) x y = 0 := by
  simp only [marginal_entry b _ _ e,← sum_div]
  rw [balanced _ x (1+spacing n) (by
    rw [Complex.ofReal_add,Complex.ofReal_one]; exact (traveling b e).1),zero_div]

end ClockNetwork.Resonance
