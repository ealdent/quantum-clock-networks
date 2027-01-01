import SplitLaplaceBase
import SplitFlatCancel

/-! # Cancellation and linearity tests for second derivatives of the metric -/
noncomputable section
namespace ADM.Split.Laplace
open SplitLimit SplitWick TorusSpace Finset Filter SplitADM Repeat FlatPair Dispersion
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 950000
set_option maxRecDepth 3000

variable {n : ℕ}


private def edgeFactor (n : ℕ) (b : Bool) : ℝ := if b then -(mesh n)⁻¹ else (mesh n)⁻¹

private theorem read_step (v : Raw n) (s : Cell n) (a : I) (b : Bool) (e : E) :
    read v s (.step (.edge a b) e) = edgeFactor n b *
      (read v (s + rot n (edgeStep n a b)) e - read v s e) := by
  cases b
  · rfl
  rw [edgeFactor, if_pos rfl, neg_mul]
  rfl

private theorem first_step (v : Raw n) (s : Cell n) (a : I) (b : Bool) (e : E) :
    firstVariation v s (.step (.edge a b) e) = edgeFactor n b *
      (firstVariation v (s + rot n (edgeStep n a b)) e - firstVariation v s e) := by
  apply (deriv_site v s _).unique
  simp only [read_step]
  exact ((deriv_site v _ e).sub (deriv_site v _ e)).const_mul _

theorem edge_step_cancels {e : E} (h : ConstantAtFlat n e) (a : I) (b : Bool) :
    Cancels n (.step (.edge a b) e) where
  value s := by rw [read_step, h _, h s, sub_self, mul_zero]
  linear v := by
    have he (y : Cell n) : ∑ s, firstVariation v (s+y) e = ∑ s, firstVariation v s e :=
      Equiv.sum_comp (Equiv.addRight y) (fun s => firstVariation v s e)
    simp only [first_step, ← Finset.mul_sum, sum_sub_distrib, he, sub_self, mul_zero]

private theorem first_letter (v : Raw n) (s : Cell n) (i : Slot × Bool) :
    firstVariation v s (.field i) = read v s (.field i) := by
  apply (deriv_site v s _).unique
  simp only [read_letter, line]
  simpa only [one_mul] using
    (((hasDerivAt_id' (0 : ℝ)).mul_const (v (s,i))).const_add (diagStep n (s,i)))

/-- A common hypothesis for shifted and centered second differences. -/
structure SecondStencil (n : ℕ) (L : Second) : Prop where
  cancels : ∀ a b i j, Cancels n (L a b i j)
  linear : ∀ (v : Raw n) (s : Cell n) (a b i j : I),
    firstVariation v s (L a b i j) = read v s (L a b i j)
  symm : ∀ (v : Raw n) (s : Cell n) (a b i j : I),
    read v s (L a b i j) = read v s (L a b j i)

theorem centered_stencil (n : ℕ) : SecondStencil n ddq where
  cancels a b i j := by
    have h (k l : I) : Cancels n
        (.step (.diff a r1) (.step (.diff b r1) (.field ((k,l),false)))) :=
      Cancels.diff (Cancels.diff (fun _ => rfl) _ _).constant _ _
    exact ((h i j).add (h j i)).half
  linear v s a b i j := by
    simp only [ddq, symField, first_mul, first_coeff, zero_mul, zero_add, first_add,
      first_diff, first_letter, read_half, read_mul, read_add, read_diff]
  symm v s a b i j := by
    simp only [ddq, symField, read_mul, read_add]
    rw [add_comm]

theorem edge_stencil (n : ℕ) : SecondStencil n secondEdge where
  cancels a b i j := by
    by_cases he : a = b
    · subst b
      rw [edge_same]
      have h (k l : I) : Cancels n
          (.step (.edge a false) (.step (.edge a true) (.field ((k,l),false)))) :=
        edge_step_cancels (edge_step_cancels (fun _ => rfl) _ _).constant _ _
      exact ((h i j).add (h j i)).half
    rw [edge_mixed he]
    exact (centered_stencil n).cancels _ _ _ _
  linear v s a b i j := by
    by_cases he : a = b
    · subst b
      simp only [edge_same, symField, first_mul, first_coeff, zero_mul, zero_add, first_add,
        first_step, first_letter, read_half, read_mul, read_add, read_step]
    rw [edge_mixed he]
    exact (centered_stencil n).linear _ _ _ _ _ _
  symm v s a b i j := by
    by_cases he : a = b
    · subst b
      simp only [edge_same, symField, read_mul, read_add]
      rw [add_comm]
    rw [edge_mixed he]
    exact (centered_stencil n).symm _ _ _ _ _ _

#print axioms edge_step_cancels
#print axioms SecondStencil
#print axioms centered_stencil
#print axioms edge_stencil

end ADM.Split.Laplace
