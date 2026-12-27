import Formal.ClockResidentTolerance

/-! A bound using only local guard errors. Every dark position costs
at most two comparisons to relate a word to the representative of
its label. The estimate averages this cost over all visible words. -/
noncomputable section
namespace ClockNetwork.Resident.Ring.Label
open Finset
variable {n : ℕ} (h : 2 ≤ n)

def clear (t : Mask n) (i : Fin n) : Mask n := fun j => if j = i then false else t j

theorem preserve (a : Legal n) (t : Mask n) (i : Fin n) (d : a.val i = false) :
    label (toggle h a i, clear t i) = label (a,t) := by
  funext j
  by_cases e : j = i
  · simp [label,keep,clear,e,d]
  · simp [label,keep,clear,toggle,link,ite_apply,StillGround.flip,e]

variable (f : Word n → ℝ) (c : ℝ) (hc : 0 ≤ c)
variable (step : ∀ p w, f w ≤ f (compare h p w) + c)
include hc step

theorem raise (a : Legal n) (t : Mask n) (i : Fin n) (d : a.val i = false) :
    f (a,t) ≤ f (toggle h a i,clear t i) + 2*c := by
  have e : f (a,t) ≤ f (a,clear t i) + c := by
    cases z : t i
    · have k : clear t i = t := by
        funext j
        by_cases w : j = i <;> simp [clear,w,z]
      rw [k]; linarith
    · have k : clear t i = StillGround.flip i t := by
        funext j
        by_cases w : j = i <;> simp [clear,w,z,StillGround.flip]
      simpa [compare,d,k] using step (i,false) (a,t)
  have b := step (i,true) (a,clear t i)
  rw [compare,if_neg (show ¬ clear t i i = true by simp [clear])] at b
  linarith

variable [NeZero n]
theorem to_full (k : ℕ) (a : Legal n) (t : Mask n) (left : n - depth a.val ≤ k) :
    f (a,t) ≤ f (full,label (a,t)) + 2*k*c := by
  induction k using Nat.strong_induction_on generalizing a t with
  | h k ih =>
    by_cases d : sub (full : Legal n).val a.val
    · rw [show a = full from Subtype.ext (sub_equal (fun i _ => full_at i) d),all]
      exact le_add_of_nonneg_right (by positivity)
    obtain ⟨i,x,y,_⟩ := boundary h a.property full.property (fun j _ => full_at j) d
    have e : (toggle h a i).val = StillGround.flip i a.val := if_pos x
    have lt : n - depth (toggle h a i).val < k := by
      have top := finite_space (toggle h a i).val
      rw [e,plus_one y] at top ⊢
      omega
    have v := ih _ lt _ (clear t i) le_rfl
    rw [preserve h a t i y] at v
    have t' : (↑(n - depth (toggle h a i).val) : ℝ) + 1 ≤ k := by exact_mod_cast lt
    linarith [raise h f c hc step a t i y,mul_le_mul_of_nonneg_right t' hc]

omit hc step in
theorem mean_cost :
    (∑ w : Word n, 2 * (n - depth w.1.val)) = Fintype.card (Word n) * n := by
  have e (i : Fin n) :
      (∑ b, 2 * (n - depth (coords (b,i)).val)) = 2*n := by
    rw [Fintype.sum_bool]
    change 2*(n - depth (stripe true i.val : Mask n)) +
      2*(n - depth (stripe false i.val : Mask n)) = _
    rw [length_left _ i.isLt.le,length_right _ i.isLt.le]
    omega
  rw [Fintype.sum_prod_type,sum_comm]
  simp_rw [← Equiv.sum_comp coords (fun a => 2 * (n - depth a.val)),Fintype.sum_prod_type,
    sum_comm (s := (univ : Finset Bool)),e]
  simp [Word,count]
  ring

end ClockNetwork.Resident.Ring.Label
