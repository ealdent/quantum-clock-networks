import SplitOddWord

/-! # Odd periodic transports have exact brackets with every lattice chart -/
noncomputable section
namespace ADM.Split.Repeat
open SplitLimit SplitWick TorusSpace Finset
open SplitADM
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

variable {ι α κ A : Type} [Ring A] [Algebra ℂ A] {n : ℕ}

/-- Symmetrization of both tensor slots preserves the exchange identity. -/
theorem axis_exchange (s t : Cell n) (i j k l : I) (Q : Chart n Slot) :
    residual (Fock n) ((axisBlock s true i j).prod (axisBlock t false k l)) Q =
      residual (Fock n) ((axisBlock t true k l).prod (axisBlock s false i j)) Q := by
  rw [residual_words,residual_words]
  simp [axisBlock,Block.prod,Block.scale,Block.plus,Block.atom,Finset.sum_product,
    Finset.sum_disjSum,Fock]
  rw [tested_exchange s t (i,j) (k,l) Q,tested_exchange s t (i,j) (l,k) Q,
    tested_exchange s t (j,i) (k,l) Q,tested_exchange s t (j,i) (l,k) Q]
  abel

omit [Algebra ℂ A] in
private theorem reverse_sum (x : Cell n) (f : Cell n → Cell n → A)
    (h : ∀ s t, f s t = f t s) :
    (∑ s, f s (s + -x)) = ∑ s, f s (s + x) := by
  conv_lhs => rw [←Equiv.sum_comp (Equiv.addRight x) (fun s => f s (s + -x))]
  apply sum_congr rfl
  intro s _
  change f (s+x) (s+x + -x) = _
  rw [add_neg_cancel_right,h]

/-- Reversing a displacement preserves the full operator remainder. -/
theorem residual_hop_neg (x : Cell n) (Q : Chart n Slot) :
    residual (Fock n) (hop (-x)) Q = residual (Fock n) (hop x) Q := by
  let f := fun s t : Cell n => ∑ i : I, ∑ j : I,
    residual (Fock n) ((axisBlock s true i j).prod (axisBlock t false i j)) Q
  have hf (s t : Cell n) : f s t = f t s :=
    sum_congr rfl fun i _ => sum_congr rfl fun j _ => axis_exchange s t i j i j Q
  simp only [hop,residual_scale,residual_collect]
  exact congrArg (fun U : End => (((count n)⁻¹:ℝ):ℂ) • U) (reverse_sum x f hf)

private theorem odd_cancel (a : Cell n → ℝ) (h : ∀ x, a (-x) = -a x)
    (f : Cell n → A) (hf : ∀ x, f (-x) = f x) :
    (∑ x, (a x:ℂ) • f x) = 0 := by
  have hs : (∑ x, (a x:ℂ) • f x) = -(∑ x, (a x:ℂ) • f x) := by
    conv_lhs => rw [←Equiv.sum_comp (Equiv.neg _) (fun x => (a x:ℂ) • f x)]
    simp only [Equiv.neg_apply,h,hf,Complex.ofReal_neg,neg_smul,Finset.sum_neg_distrib]
  have hz : (2:ℂ) • (∑ x, (a x:ℂ) • f x) = 0 := by
    rw [two_smul]
    exact (congrArg ((∑ x, (a x:ℂ) • f x) + ·) hs).trans (add_neg_cancel _)
  exact (smul_eq_zero.mp hz).resolve_left (by norm_num)

theorem odd_exact (a : Cell n → ℝ) (h : ∀ x, a (-x) = -a x) (Q : Chart n Slot) :
    Exact (Fock n) (kernel a) Q := by
  simp only [exact_iff_residual,kernel,residual_collect,residual_scale]
  exact odd_cancel a h (fun x => residual (Fock n) (hop x) Q) (fun x => residual_hop_neg x Q)

#print axioms axis_exchange
#print axioms residual_hop_neg
#print axioms odd_exact
end ADM.Split.Repeat
