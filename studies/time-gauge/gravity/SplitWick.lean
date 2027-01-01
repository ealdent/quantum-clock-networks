import SplitWickFaithful

/-! # Exact operator tests for finite linear combinations of Wick words

`HasSymbol T P` records the finite occupation formula. It is linear.
The symbol detects equality of operators and supplies a finite witness
whenever the operators differ.
-/
noncomputable section
namespace ADM.SplitWick.Grid
open MvPolynomial
set_option maxHeartbeats 600000
variable {σ I : Type}

/-- Matrix coefficients at all pairs of normalized occupation polynomials. -/
def HasSymbol (T : Module.End ℂ (MvPolynomial σ ℂ)) (P : BiPoly σ) : Prop :=
  ∀ n m : σ →₀ ℕ, gram (basis n) (T (basis m)) =
    (Real.sqrt (weight n) : ℂ) * (Real.sqrt (weight m) : ℂ) *
    coeff (n.sumElim m) (P * kernel (below_finite n).toFinset)

namespace HasSymbol
variable {T U : Module.End ℂ (MvPolynomial σ ℂ)} {P Q : BiPoly σ}

theorem zero (σ : Type) : HasSymbol (0 : Module.End ℂ (MvPolynomial σ ℂ)) 0 := by
  intro n m
  simp [gram]

theorem add (h : HasSymbol T P) (g : HasSymbol U Q) : HasSymbol (T + U) (P + Q) := by
  intro n m
  rw [LinearMap.add_apply,gram_add_right,h,g,add_mul,coeff_add,mul_add]

theorem smul (h : HasSymbol T P) (c : ℂ) : HasSymbol (c • T) (c • P) := by
  intro n m
  rw [LinearMap.smul_apply,gram_smul_right,h,smul_mul_assoc,coeff_smul,smul_eq_mul,mul_left_comm]

theorem sub (h : HasSymbol T P) (g : HasSymbol U Q) : HasSymbol (T - U) (P - Q) := by
  have hu : (-1:ℂ) • U = -U := by
    apply LinearMap.ext
    intro f
    rw [LinearMap.smul_apply,LinearMap.neg_apply,neg_one_smul]
  simpa only [hu,neg_one_smul,sub_eq_add_neg] using h.add (g.smul (-1))

theorem sum (J : Finset I) (T : I → Module.End ℂ (MvPolynomial σ ℂ)) (P : I → BiPoly σ)
    (h : ∀ i ∈ J, HasSymbol (T i) (P i)) :
    HasSymbol (∑ i ∈ J, T i) (∑ i ∈ J, P i) := by
  classical
  induction J using Finset.induction_on with
  | empty => rw [Finset.sum_empty,Finset.sum_empty]; exact zero σ
  | @insert i J hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem witness (h : HasSymbol T P) (hp : P ≠ 0) :
    ∃ n m : σ →₀ ℕ, n.sumElim m ∈ P.support ∧ gram (basis n) (T (basis m)) ≠ 0 := by
  obtain ⟨n,m,he,hc⟩ := kernel_witness P hp
  refine ⟨n,m,he,?_⟩
  have hz (r : σ →₀ ℕ) : (Real.sqrt (weight r) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (weight_pos r)).ne'
  rw [h]
  exact mul_ne_zero (mul_ne_zero (hz n) (hz m)) hc

theorem zero_iff (h : HasSymbol T P) : T = 0 ↔ P = 0 := by
  constructor
  · intro ht
    by_contra hp
    obtain ⟨n,m,_,hne⟩ := h.witness hp
    exact hne (by simp [ht,gram])
  intro hp
  apply basis_separates
  intro n m
  rw [h,hp,zero_mul,coeff_zero,mul_zero]

theorem eq_iff (h : HasSymbol T P) (g : HasSymbol U Q) : T = U ↔ P = Q := by
  simpa only [sub_eq_zero] using (h.sub g).zero_iff

end HasSymbol

variable {α κ : Type} [DecidableEq α] [DecidableEq κ] (s : ℝ)

theorem wick_symbol (l : List (Label α κ)) :
    HasSymbol ((family α κ s).W l) (word s l) := matrix_element s l

/-- One generating polynomial suffices for the entire sum. Apply the theorem
to n and m for the normalized matrix element, or use `.zero_iff` to detect
whether the operator vanishes on the polynomial domain. -/
theorem sum_symbol (J : Finset I) (d : I → ℂ) (l : I → List (Label α κ)) :
    HasSymbol (∑ i ∈ J, d i • (family α κ s).W (l i))
      (∑ i ∈ J, d i • word s (l i)) :=
  HasSymbol.sum _ _ _ (fun i _ => (wick_symbol s (l i)).smul (d i))

#print axioms HasSymbol.zero
#print axioms HasSymbol.add
#print axioms HasSymbol.smul
#print axioms HasSymbol.sub
#print axioms HasSymbol.sum
#print axioms HasSymbol.witness
#print axioms HasSymbol.zero_iff
#print axioms HasSymbol.eq_iff
#print axioms wick_symbol
#print axioms sum_symbol
end ADM.SplitWick.Grid

namespace ADM.SplitWick.Grid
set_option maxHeartbeats 600000
variable {ι σ α κ : Type}

theorem slots_symbol (l : List ι) (T : ι → List ι → Module.End ℂ (MvPolynomial σ ℂ))
    (P : ι → List ι → BiPoly σ) (h : ∀ a r, HasSymbol (T a r) (P a r)) :
    HasSymbol (slots l T) (slots l P) := by
  induction l generalizing T P with
  | nil => exact HasSymbol.zero _
  | cons a l ih =>
    rw [slots_cons,slots_cons]
    exact (h a l).add (ih _ _ (fun b r => h b (a::r)))

variable (s : ℝ)

/-- Commuting symbol variables with no internal contractions.
Cross contractions are supplied separately to `expand`. -/
def commuting (α κ : Type) (s : ℝ) :
    Family (Label α κ) (BiPoly (α × κ)) where
  φ := symbol s
  C := fun _ _ => 0
  ccr := by intro a b; rw [mul_comm,sub_self,sub_self,zero_smul]

theorem commuting_word (l : List (Label α κ)) : (commuting α κ s).W l = word s l := by
  induction l with
  | nil => simp [word]
  | cons a l ih =>
    rw [Family.W_cons,contract_zero ((commuting α κ s).C a) _ _ (fun _ _ => rfl),sub_zero,ih]
    simp [word,commuting]

variable [DecidableEq α] [DecidableEq κ]

theorem expand_symbol (D : Label α κ → Label α κ → ℂ) (l p m : List (Label α κ)) :
    HasSymbol ((family α κ s).expand D l p m) ((commuting α κ s).expand D l p m) := by
  induction l generalizing p m with
  | nil => rw [Family.expand,Family.expand,commuting_word]; exact wick_symbol s _
  | cons a l ih =>
    rw [Family.expand,Family.expand]
    exact (ih (a::p) m).add (slots_symbol _ _ _ (fun b r => (ih p r).smul (D a b)))

theorem product_symbol (l m : List (Label α κ)) :
    HasSymbol ((family α κ s).W l * (family α κ s).W m)
      ((commuting α κ s).expand (C s) l [] m) := by
  rw [Family.product]
  exact expand_symbol _ _ _ _ _

/-- The exact remainder after subtracting all single contractions,
written entirely in commuting polynomial variables. -/
def remainder (l m : List (Label α κ)) : BiPoly (α × κ) :=
  (commuting α κ s).expand (C s) l [] m -
  (commuting α κ s).expand (flip (C s)) l [] m -
  slots l (fun a r => slots m (fun b t => (C s a b - C s b a) • word s (r++t)))

theorem remainder_symbol (l m : List (Label α κ)) :
    HasSymbol ((family α κ s).W l * (family α κ s).W m -
      (family α κ s).W m * (family α κ s).W l - (family α κ s).single l m)
      (remainder s l m) := by
  rw [Family.commutator]
  exact ((expand_symbol s (C s) l [] m).sub (expand_symbol s (flip (C s)) l [] m)).sub
    (slots_symbol l _ _ (fun a r => slots_symbol m _ _
      (fun b t => (wick_symbol s (r++t)).smul (C s a b - C s b a))))

/-- A necessary and sufficient cancellation test on the polynomial domain,
including coincidences among mode labels and cancellations between matchings. -/
theorem exact_iff (l m : List (Label α κ)) :
    (family α κ s).Exact l m ↔ remainder s l m = 0 := by
  rw [Family.Exact,←sub_eq_zero]
  exact (remainder_symbol s l m).zero_iff

#print axioms slots_symbol
#print axioms commuting_word
#print axioms expand_symbol
#print axioms product_symbol
#print axioms remainder_symbol
#print axioms exact_iff
end ADM.SplitWick.Grid

namespace ADM.SplitWick.Grid
variable {α κ : Type} [DecidableEq α] [DecidableEq κ] (s : ℝ)

/-- At a single unsplit mode a vacuum matrix element already detects the
extra double contraction. Here b = 2s². -/
theorem unsplit_vacuum (x : α) (i : κ) :
    let p := (x,i,true)
    let q := (x,i,false)
    let F := family α κ s
    gram 1 ((F.W [p,q] * F.W [q,q] - F.W [q,q] * F.W [p,q] - F.single [p,q] [q,q]) 1) =
      -(Complex.I * (2*(s:ℂ)^2)^2) := by
  dsimp only
  rw [Family.pair,add_sub_cancel_left,LinearMap.smul_apply,Module.End.one_apply,
    gram_smul_right,gram_unit,MvPolynomial.coeff_zero_one,mul_one]
  simp only [family_C,C,if_true,and_self]
  ring

theorem unsplit_failure (hs : s ≠ 0) (x : α) (i : κ) :
    ¬ (family α κ s).Exact [(x,i,true),(x,i,false)] [(x,i,false),(x,i,false)] := by
  intro h
  have hv := unsplit_vacuum s x i
  dsimp only at hv
  rw [show _ = _ from h,sub_self,LinearMap.zero_apply,gram_unit,MvPolynomial.coeff_zero] at hv
  have hz : (s:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs
  exact (neg_ne_zero.mpr (mul_ne_zero Complex.I_ne_zero
    (pow_ne_zero _ (mul_ne_zero two_ne_zero (pow_ne_zero _ hz))))) hv.symm

#print axioms unsplit_vacuum
#print axioms unsplit_failure
end ADM.SplitWick.Grid
