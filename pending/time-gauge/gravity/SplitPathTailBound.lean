import SplitCap
import SplitGaussianPulseTail

/-! # Gaussian majorants for ordered lapse moments -/
noncomputable section
namespace ADM.Split.Finite
open SplitWick TorusSpace Filter Finset
open Moment (CellPoly joint lapseCov)
open scoped InnerProductSpace Topology
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 1050000
set_option maxRecDepth 3000
attribute [local irreducible] SplitADM.kinetic SplitADM.potential Moment.cell Moment.A

private theorem cuts_length (l : List R) : (cuts l).length = l.length := by
  induction l with
  | nil => rfl
  | cons f l ih => simp only [cuts,List.length_cons,List.length_map,ih]

private theorem slot_bound (l : List R) (f : R → List R → ℂ) (B : ℝ)
    (h : ∀ g r, (g,r) ∈ cuts l → ‖f g r‖ ≤ B) :
    ‖slots l f‖ ≤ (l.length:ℝ) * B := by
  rw [slots_index]
  apply (norm_sum_le _ _).trans
  refine (sum_le_sum (fun i _ => h _ _ ((cuts l).get_mem i))).trans_eq ?_
  rw [sum_const,card_univ,Fintype.card_fin,cuts_length,nsmul_eq_mul]

/-- The ordered pairing formula is bounded by a single-lapse Gaussian
moment if its scalar covariance dominates every pair in the word. -/
theorem joint_majorant (z : ℂ) (n : ℕ) (l : List R) (hl : l.length = n)
    (hc : ∀ f ∈ l, ∀ g ∈ l, ‖lapseCov f g‖ ≤ ‖z‖) :
    ‖joint l‖ ≤ ‖IID.gaussian z n‖ := by
  induction n using Nat.twoStepInduction generalizing l with
  | zero =>
    rw [List.length_eq_zero_iff.mp hl,Moment.joint_nil,IID.gaussian]
  | one =>
    obtain ⟨f,rfl⟩ := List.length_eq_one_iff.mp hl
    rw [Moment.joint_one,IID.gaussian]
  | more n ih _ =>
    cases l with
    | nil => simp at hl
    | cons f l =>
      have he : l.length = n+1 := Nat.succ.inj hl
      rw [Moment.joint_cons,IID.gaussian,norm_mul,norm_mul,←Nat.cast_add_one,
        Complex.norm_natCast,mul_assoc,←he]
      apply slot_bound
      intro g r hg
      obtain ⟨hgl,_,hr⟩ := cut_info hg
      have hr' : r.length = n := by
        obtain ⟨p,s,ht,hs⟩ := cut_iff.mp hg
        rw [ht,List.length_append,List.length_cons] at he
        rw [hs,List.length_append]
        omega
      rw [norm_mul]
      exact mul_le_mul (hc f List.mem_cons_self g (List.mem_cons_of_mem f hgl))
        (ih r hr' (fun x hx y hy => hc x (List.mem_cons_of_mem f (hr x hx))
          y (List.mem_cons_of_mem f (hr y hy)))) (norm_nonneg _) (norm_nonneg _)

/-- An ordered word representing the product of the two indicated powers. -/
def lapseWord (f g : R) (p q : ℕ) := List.replicate p f ++ List.replicate q g

def pairMajorant (f g : R) : ℝ :=
  ‖lapseCov f f‖ + ‖lapseCov f g‖ + ‖lapseCov g g‖

theorem mixed_majorant (f g : R) (p q : ℕ) :
    ‖joint ((lapseWord f g p q).reverse ++ lapseWord f g p q)‖ ≤
      ‖IID.gaussian (pairMajorant f g : ℂ) (2*(p+q))‖ := by
  apply joint_majorant
  · simp only [lapseWord,List.length_append,List.length_reverse,List.length_replicate,two_mul]
  have mem {x : R} (hx : x ∈ (lapseWord f g p q).reverse ++ lapseWord f g p q) :
      x = f ∨ x = g := by
    have ht : x ∈ lapseWord f g p q := (List.mem_append.mp hx).elim List.mem_reverse.mp id
    exact (List.mem_append.mp ht).imp List.eq_of_mem_replicate List.eq_of_mem_replicate
  intro x hx y hy
  have h₁ := norm_nonneg (lapseCov f f)
  have h₂ := norm_nonneg (lapseCov f g)
  have h₃ := norm_nonneg (lapseCov g g)
  rw [pairMajorant,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
  rcases mem hx with rfl|rfl <;> rcases mem hy with rfl|rfl <;>
    first | linarith | rw [Moment.lapseCov_symm]; linarith

#print axioms joint_majorant
#print axioms mixed_majorant
end ADM.Split.Finite
