import SplitOddExact

/-! # Odd transports for arbitrary Wick families with the grid covariance -/
noncomputable section
namespace ADM.Split.DisplacedOdd
open SplitLimit SplitWick TorusSpace Finset SplitADM Repeat
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 1000000
set_option maxRecDepth 3200

variable {n : ℕ} {A ι : Type} [Ring A] [Algebra ℂ A]
variable {F : Family (Addr n Slot) A} {r : ℝ}

private theorem swap (c : ℂ) (p q u v : ι → ℂ) (w : List ι → A) (m : List ι)
    (hp : ∀ a, p a = c * q a) (hu : ∀ a, u a = c * v a) :
    SplitWick.contract p (SplitWick.contract v w) m =
      SplitWick.contract u (SplitWick.contract q w) m := by
  have h (a b : ι → ℂ) (ha : ∀ i, a i = c * b i) (f : List ι → A) :
      SplitWick.contract a f m = c • SplitWick.contract b f m := by
    simp only [SplitWick.contract, ha, mul_smul, slots_smul]
  rw [h p q hp, h u v hu, contract_comm]

private theorem phase (hc : F.C = Grid.C r) (s : Cell n) (i : Slot) (a : Addr n Slot) :
    F.C (s,i,true) a = -Complex.I * F.C (s,i,false) a ∧
    F.C a (s,i,true) = Complex.I * F.C a (s,i,false) := by
  rw [hc]
  rcases a with ⟨t,j,_|_⟩ <;>
    by_cases h : s = t <;> by_cases g : i = j <;>
    simp [Grid.C, h, g, Ne.symm, ← mul_assoc, Complex.I_mul_I]

private theorem exchange (hc : F.C = Grid.C r) (s t : Cell n) (i j : Slot)
    (Q : Chart n Slot) :
    testedWord F [(s,i,true),(t,j,false)] Q =
      testedWord F [(t,j,true),(s,i,false)] Q := by
  unfold testedWord
  refine sum_congr rfl fun k _ => congrArg ((Q.c k:ℂ) • ·) ?_
  rw [wordError, wordError, Family.quadratic, Family.quadratic, add_sub_cancel_left,
    add_sub_cancel_left]
  exact congrArg₂ (· - ·)
    (swap (-Complex.I) (F.C (s,i,true)) (F.C (s,i,false))
      (F.C (t,j,true)) (F.C (t,j,false)) F.W (Q.w k)
      (fun a => (phase hc s i a).1) (fun a => (phase hc t j a).1))
    (swap Complex.I (flip F.C (s,i,true)) (flip F.C (s,i,false))
      (flip F.C (t,j,true)) (flip F.C (t,j,false)) F.W (Q.w k)
      (fun a => (phase hc s i a).2) (fun a => (phase hc t j a).2))

private theorem axis_swap (hc : F.C = Grid.C r) (s t : Cell n) (i j : I)
    (Q : Chart n Slot) :
    residual F ((axisBlock s true i j).prod (axisBlock t false i j)) Q =
      residual F ((axisBlock t true i j).prod (axisBlock s false i j)) Q := by
  rw [residual_words, residual_words]
  simp [axisBlock, Block.prod, Block.scale, Block.plus, Block.atom, Finset.sum_product,
    Finset.sum_disjSum]
  rw [exchange hc s t (i,j) (i,j) Q, exchange hc s t (i,j) (j,i) Q,
    exchange hc s t (j,i) (i,j) Q, exchange hc s t (j,i) (j,i) Q]
  abel

/-- Reversal preserves the double contraction independently of the linear fields. -/
theorem even_remainder (hc : F.C = Grid.C r) (y : Cell n) (Q : Chart n Slot) :
    residual F (hop (-y)) Q = residual F (hop y) Q := by
  let f := fun s t : Cell n => ∑ i : I, ∑ j : I,
    residual F ((axisBlock s true i j).prod (axisBlock t false i j)) Q
  have he : (∑ s, f s (s + -y)) = ∑ s, f s (s + y) := by
    conv_lhs => rw [← Equiv.sum_comp (Equiv.addRight y) (fun s => f s (s + -y))]
    refine sum_congr rfl fun s _ => ?_
    change f (s+y) (s+y + -y) = _
    rw [add_neg_cancel_right]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => axis_swap hc _ _ i j Q
  simp only [hop, residual_scale, residual_collect]
  exact congrArg (fun z : A => (((count n)⁻¹:ℝ):ℂ) • z) he

/-- Oddness suffices for exactness at every scale and every grid size. -/
theorem odd_of_covariance (hc : F.C = Grid.C r) (a : Cell n → ℝ)
    (ha : ∀ y, a (-y) = -a y) (Q : Chart n Slot) : Exact F (kernel a) Q := by
  simp only [exact_iff_residual, kernel, residual_collect, residual_scale]
  let f := fun y : Cell n => (a y:ℂ) • residual F (hop y) Q
  have he (y : Cell n) : f (-y) = -f y := by
    simp only [f, ha, Complex.ofReal_neg, neg_smul, even_remainder hc]
  have hs : (∑ y, f y) = -(∑ y, f y) := by
    rw [← Finset.sum_neg_distrib]
    conv_lhs => rw [← Equiv.sum_comp (Equiv.neg _) f]
    exact sum_congr rfl fun y _ => he y
  have hz : (2:ℂ) • (∑ y, f y) = 0 := by
    rw [two_smul]
    exact (congrArg ((∑ y, f y) + ·) hs).trans (add_neg_cancel _)
  exact (smul_eq_zero.mp hz).resolve_left (by norm_num)

#print axioms even_remainder
#print axioms odd_of_covariance
end ADM.Split.DisplacedOdd
