import Direction.Contraction

-- ClockSparseCycleTransfer.lean
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.SparseCycle
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open BinarySign (op mat)
open UnitaryAverage (BasisChange Fixed Actions)
open CycleProbe (changeBasis)
open scoped ComplexConjugate Matrix
variable {X I : Type} [Fintype X] [Fintype I]
variable {U V A B : Mat X} {x y : X → ℂ} {F G : I → X → ℂ}
local instance (priority := 2000) (I X : Type) : DecidableEq (I → X) :=
  fun i j => Classical.propDecidable (i=j)
variable {R : Mat (I → X)} {i j : I}
variable {T : Operator (I → X)}
variable {r s u v : (I → X) → ℂ} {p q : Equiv.Perm I}
open PortAverage
variable {B₀ : ℝ}

omit [Fintype X] [Fintype I] in
theorem add (p : Equiv.Perm I) (u v : (I → X) → ℂ) :
    permute p (u+v) = permute p u + permute p v := rfl

theorem shift (r s u v : (I → X) → ℂ) (p q : Equiv.Perm I) :
    transform (r+permute p r) (s+permute p s) u v q =
    transform r s u v q + transform r s u v (p*q) := by
  simp only [transform,add,compose,LateSign.dot_plus]
  ring

theorem shiftThree (r s u v : (I → X) → ℂ) (p q k : Equiv.Perm I) :
    transform (r+permute p r+permute q r) (s+permute p s+permute q s) u v k =
    transform r s u v k + transform r s u v (p*k) + transform r s u v (q*k) := by
  simp only [transform,add,compose,LateSign.dot_plus]
  ring

theorem vanish (o : Observable R) (h : ∀ k, transform r s u v k = 0) :
    transform r s (R *ᵥ u) (R *ᵥ v) 1 = 0 := by
  have b := contraction o r s u v
  have y := single_le_sum (s := univ)
    (f := fun i => Complex.normSq (transform r s (R *ᵥ u) (R *ᵥ v) i))
    (fun i _ => Complex.normSq_nonneg _) (mem_univ 1)
  apply Complex.normSq_eq_zero.mp
  exact le_antisymm (by simpa [weight,h] using y.trans b) (Complex.normSq_nonneg _)

theorem transferTwo (o : Observable R) (h : ∀ k, input F G k + input F G (p*k) = 0) :
    output F G R 1 + output F G R p = 0 := by
  have a := vanish (u:=tensor F) (v:=tensor G)
    (r:=tensor F+permute p (tensor F)) (s:=tensor G+permute p (tensor G))
    o (fun k => by rw [shift]; exact h k)
  rw [shift,mul_one] at a
  exact a

theorem transferThree (o : Observable R)
    (h : ∀ k, input F G k + input F G (p*k) + input F G (q*k) = 0) :
    output F G R 1 + output F G R p + output F G R q = 0 := by
  have a := vanish (u:=tensor F) (v:=tensor G)
    (r:=tensor F+permute p (tensor F)+permute q (tensor F))
    (s:=tensor G+permute p (tensor G)+permute q (tensor G))
    o (fun k => by rw [shiftThree]; exact h k)
  rw [shiftThree,mul_one,mul_one] at a
  exact a

end ClockNetwork.SparseCycle
end

-- ClockSparseCycleWeight.lean
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.SparseCycle
open Readout Resonance Register Offset Apparatus Grouped

open scoped ComplexConjugate
variable {J : Type} [Fintype J] {p q : J} {x y : J → ℂ} {S : ℝ}

structure Sparse (x : J → ℂ) (p q : J) (S : ℝ) : Prop where
  distinct : p ≠ q
  cancel : x q = -x p
  bound : Complex.normSq (x p) ≤ 4*S^2
  support : ∀ k, k ≠ p → k ≠ q → x k = 0

theorem Sparse.mass (h : Sparse x p q S) : weight x ≤ 8*S^2 := by
  unfold weight
  rw [← sum_subset (subset_univ ({p,q} : Finset J)) (by
      intro k _ e
      simp only [mem_insert,mem_singleton,not_or] at e
      rw [h.support _ e.1 e.2,Complex.normSq_zero]),
      sum_pair h.distinct,h.cancel,Complex.normSq_neg]
  linarith [h.bound]

theorem partialMass (y : J → ℂ) (s : Finset J) :
    ∑ k ∈ s, (y k).re^2 ≤ weight y := by
  apply le_trans (b:=∑ k ∈ s, Complex.normSq (y k))
  · exact sum_le_sum fun k _ => by
      rw [Complex.normSq_apply]
      nlinarith [sq_nonneg (y k).im]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ s)
    (fun i _ _ => Complex.normSq_nonneg _)

theorem pair (g : p ≠ q) (h : y p + y q = 0) :
    2 * (y p).re^2 ≤ weight y := by
  have b := partialMass y {p,q}
  rw [sum_pair g] at b
  have e := congrArg Complex.re h
  rw [Complex.add_re,Complex.zero_re] at e
  calc
    _ = (y p).re^2 + (y q).re^2 := by rw [show (y q).re = -(y p).re by linarith]; ring
    _ ≤ _ := b

theorem triple {k : J} (g : p ≠ q) (a : p ≠ k) (b : q ≠ k) (h : y p + y q + y k = 0) :
    3 * (y p).re^2 ≤ 2 * weight y := by
  have d := partialMass y {p,q,k}
  rw [sum_insert (by simp [g,a]),sum_pair b] at d
  have e := congrArg Complex.re h
  rw [Complex.add_re,Complex.add_re,Complex.zero_re] at e
  rw [show (y p).re = -(y q).re - (y k).re by linarith] at d ⊢
  nlinarith [sq_nonneg ((y q).re-(y k).re)]

end ClockNetwork.SparseCycle
end

-- ClockSparseCycleTranslate.lean
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.SparseCycle
open Readout Resonance Register Offset Apparatus Grouped

variable {J : Type} [Group J] {p q l : J} {x : J → ℂ} {S : ℝ}

theorem two (h : Sparse x p q S) (a : l*p=q) (b : l*q=p) :
    ∀ k, x k + x (l*k) = 0 := by
  intro k
  by_cases s : k=p
  · rw [s,a,h.cancel,add_neg_cancel]
  by_cases t : k=q
  · rw [t,b,h.cancel,neg_add_cancel]
  rw [h.support _ s t,h.support _ (by rw [← b]; exact fun e => t (mul_left_cancel e))
    (by rw [← a]; exact fun e => s (mul_left_cancel e)),zero_add]

theorem three (h : Sparse x p q S) (a : 1 ≠ p) (b : 1 ≠ q) (e : p*p=q)
    (f : p*q=1) : ∀ k, x k + x (p*k) + x (q*k) = 0 := by
  have c : q*p=1 := by rw [← e,mul_assoc,e,f]
  have d : q*q=p := by rw [← e,← mul_assoc,e,c,one_mul]
  have z := h.support _ a b
  intro k
  by_cases g : k=1
  · rw [g,z,mul_one,mul_one,h.cancel,zero_add,add_neg_cancel]
  by_cases s : k=p
  · rw [s,e,c,h.cancel,z,add_neg_cancel,zero_add]
  by_cases t : k=q
  · rw [t,f,d,h.cancel,z,add_zero,neg_add_cancel]
  have u : p*k ≠ p := fun y => g (mul_left_cancel (y.trans (mul_one p).symm))
  have v : p*k ≠ q := fun y => s (mul_left_cancel (y.trans e.symm))
  have w : q*k ≠ p := fun y => t (mul_left_cancel (y.trans d.symm))
  have r : q*k ≠ q := fun y => g (mul_left_cancel (y.trans (mul_one q).symm))
  rw [h.support _ s t,h.support _ u v,h.support _ w r,zero_add,zero_add]

end ClockNetwork.SparseCycle
end

-- ClockSparseCycleAdverse.lean
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.SparseCycle
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open BinarySign (op mat)
open UnitaryAverage (BasisChange Fixed Actions)
open CycleProbe (changeBasis)
open scoped ComplexConjugate Matrix
variable {X I : Type} [Fintype X] [Fintype I]
variable {U V A B : Mat X} {x y : X → ℂ} {F G : I → X → ℂ}
local instance (priority := 2000) (I X : Type) : DecidableEq (I → X) :=
  fun i j => Classical.propDecidable (i=j)
variable {R : Mat (I → X)} {i j : I}
variable {T : Operator (I → X)}
variable {r s u v : (I → X) → ℂ} {p q : Equiv.Perm I}
open PortAverage
variable {S : ℝ}

theorem sqrtBound {x S : ℝ} (a : 0 ≤ S) (b : 3*x^2 ≤ 16*S^2) :
    x / 4 ≤ S / Real.sqrt 3 := by
  have t : 0 < Real.sqrt 3 := by positivity
  rw [div_le_div_iff₀ (by norm_num) t]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt (by norm_num)]
  nlinarith

theorem triangle (f : Normal F) (g : Normal G) (m : Effect T) (u : 0 ≤ S)
    (h : Sparse (input F G) p q S) (a : 1 ≠ p) (b : 1 ≠ q) (e : p*p=q) (k : p*q=1) :
    ∃ U, BasisChange U ∧ RayFrame.chance T F G U ≤ 1/2 + S / Real.sqrt 3 := by
  obtain ⟨R,U,o,c,w⟩ := adverse f g m
  have d := triple a b h.distinct (transferThree o (three h a b e k))
  have z : weight (output F G R) ≤ weight (input F G) := contraction o _ _ _ _
  exact ⟨U,c,w.trans (add_le_add le_rfl (sqrtBound u (by linarith [h.mass])))⟩

theorem square {l : Equiv.Perm I} (f : Normal F) (g : Normal G) (m : Effect T) (u : 0 ≤ S)
    (h : Sparse (input F G) p q S) (a : 1 ≠ l) (b : l*p=q) (e : l*q=p) :
    ∃ U, BasisChange U ∧ RayFrame.chance T F G U ≤ 1/2 + S / 2 := by
  obtain ⟨R,U,o,c,w⟩ := adverse f g m
  have d := pair a (transferTwo o (two h b e))
  have z : weight (output F G R) ≤ weight (input F G) := contraction o _ _ _ _
  have v : (output F G R 1).re ≤ 2*S :=
    le_of_sq_le_sq (by nlinarith [h.mass]) (by positivity)
  exact ⟨U,c,by linarith⟩

end ClockNetwork.SparseCycle
end

-- ClockSparseCycleSupport.lean
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.SparseCycle
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open BinarySign (op mat)
open UnitaryAverage (BasisChange Fixed Actions)
open CycleProbe (changeBasis)
open scoped ComplexConjugate Matrix
variable {X I : Type} [Fintype X] [Fintype I]
variable {U V A B : Mat X} {x y : X → ℂ} {F G : I → X → ℂ}
local instance (priority := 2000) (I X : Type) : DecidableEq (I → X) :=
  fun i j => Classical.propDecidable (i=j)
variable {R : Mat (I → X)} {i j : I}
variable {T : Operator (I → X)}
variable {r s u v : (I → X) → ℂ} {p q : Equiv.Perm I}
open PortAverage
variable {S : ℝ}

def amplitude (F : I → X → ℂ) (p : Equiv.Perm I) := |(loopValue p F).im|

theorem invert (F : I → X → ℂ) (p : Equiv.Perm I) :
    loopValue p⁻¹ F = conj (loopValue p F) := by
  rw [loopValue,loopValue,map_prod,← Equiv.prod_comp p (fun i => dot (F (p⁻¹ i)) (F i))]
  apply prod_congr rfl
  intro i _
  rw [Equiv.Perm.inv_apply_self,dual]

theorem real (h : p*p=1) (F : I → X → ℂ) : (loopValue p F).im = 0 := by
  have a := invert F p
  rw [show p⁻¹=p from inv_eq_of_mul_eq_one_right h] at a
  have b := congrArg Complex.im a
  rw [Complex.conj_im] at b
  linarith

theorem support (k : Mirror F G) (d : p ≠ q) (e : p*q=1)
    (a : ∀ l, l ≠ p → l ≠ q → (loopValue l F).im=0) :
    Sparse (input F G) p q (amplitude F p) := by
  refine ⟨d,?_,?_,?_⟩
  · rw [loops,loops,reflected k,reflected k,
      ← show p⁻¹=q from inv_eq_of_mul_eq_one_right e,invert,starRingEnd_self_apply,neg_sub]
  · rw [loops,reflected k,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
      Complex.conj_re,Complex.conj_im,amplitude,sq_abs]
    exact le_of_eq (by ring)
  · intro l b c
    rw [loops,reflected k,sub_eq_zero]
    exact Complex.ext (by simp) (by simp [a l b c])

def Best (F G : I → X → ℂ) (w : ℝ) : Prop :=
  (∃ M, Fits M ∧ ∀ U, BasisChange U → RayFrame.chance M F G U = w) ∧
  ∀ M, Effect M → ∃ U, BasisChange U ∧ RayFrame.chance M F G U ≤ w

end ClockNetwork.SparseCycle
end

-- ClockSparseCycleDetectors.lean
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.SparseCycle
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open BinarySign (op mat)
open UnitaryAverage (BasisChange Fixed Actions)
open CycleProbe (changeBasis)
open scoped ComplexConjugate Matrix
variable {X I : Type} [Fintype X] [Fintype I]
variable {U V A B : Mat X} {x y : X → ℂ} {F G : I → X → ℂ}
local instance (priority := 2000) (I X : Type) : DecidableEq (I → X) :=
  fun i j => Classical.propDecidable (i=j)
variable {R : Mat (I → X)} {i j : I}
variable {T : Operator (I → X)}
variable {r s u v : (I → X) → ℂ} {p q : Equiv.Perm I}
open PortAverage
variable {S : ℝ}

open CycleProbe (omega)
open FiveDates (sector)

theorem orient {b c : ℝ} (f : Normal F) (g : Normal G) (h : Fits T)
    (s : ∀ U, BasisChange U → RayFrame.chance T F G U = 1/2 + b/c) :
    ∃ M, Fits M ∧ ∀ U, BasisChange U → RayFrame.chance M F G U = 1/2 + |b|/c := by
  rcases le_total 0 b with y|y
  · exact ⟨T,h,fun U k => by rw [abs_of_nonneg y,s U k]⟩
  refine ⟨1-T,⟨Abstain.complement h.1,fun A => OddMeter.negative (h.2 A)⟩,fun U k => ?_⟩
  have e : RayFrame.chance (1-T) F G U = 1 - RayFrame.chance T F G U := by
    unfold RayFrame.chance RayFrame.rate RayFrame.read
    rw [Epoch.other (RayFrame.prepared f k),Epoch.other (RayFrame.prepared g k)]
    ring
  rw [e,s U k,abs_of_nonpos y]
  ring

theorem interference (f : Normal F) (g : Normal G) (k : Mirror F G) (p : Equiv.Perm I) :
    ∃ M, Fits M ∧ ∀ U, BasisChange U →
      RayFrame.chance M F G U = 1/2 + amplitude F p / 2 := by
  have v : Complex.normSq (-Complex.I) = 1 := by simp
  have a : Fits (detector (shuffle X p) (-Complex.I)) :=
    ⟨legal (moves X p) v,fun L => conserving L p _⟩
  apply orient (b:=(loopValue p F).im) f g a
  intro U h
  rw [offset f g h,reflected k]
  simp only [Complex.mul_re,Complex.neg_re,Complex.neg_im,Complex.I_re,Complex.I_im,
    Complex.sub_im,Complex.conj_im]
  ring

theorem rotation (f : Normal F) (g : Normal G) (k : Mirror F G) (h : p*p*p=1) :
    ∃ M, Fits M ∧ ∀ U, BasisChange U →
      RayFrame.chance M F G U = 1/2 + amplitude F p / Real.sqrt 3 := by
  have e := FiveDates.third X (p:=p) (fun i => DFunLike.congr_fun h i)
  have c : Fits (op (sector (shuffle X p) (conj omega))) := by
    refine ⟨FiveDates.nonnegative e CycleProbe.other,fun L => ?_⟩
    rw [BinarySign.matrix]
    exact FiveDates.conserved (Epoch.diagonal_law (RayFrame.fixed L p)) _
  apply orient (b:=(loopValue p F).im) f g c
  intro U u
  rw [RayFrame.chance,RayFrame.rate,RayFrame.read,RayFrame.read,RayFrame.combine,RayFrame.combine,
    prob_ray,prob_ray,FiveDates.response e,FiveDates.response e,
    tensor_weight (still f u),tensor_weight (still g u),
    FiveDates.phase,FiveDates.phase,RayFrame.overlap,RayFrame.overlap,invariant u,invariant u,reflected k]
  simp only [Complex.mul_re,Complex.conj_re,Complex.conj_im,omega]
  have l := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  field_simp
  linear_combination 2 * (loopValue p F).im * l

end ClockNetwork.SparseCycle
end

-- ClockSparseCycleRelabel.lean
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.SparseCycle
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open BinarySign (op mat)
open UnitaryAverage (BasisChange Fixed Actions)
open CycleProbe (changeBasis)
open scoped ComplexConjugate Matrix
variable {X I : Type} [Fintype X] [Fintype I]
variable {U V A B : Mat X} {x y : X → ℂ} {F G : I → X → ℂ}
local instance (priority := 2000) (I X : Type) : DecidableEq (I → X) :=
  fun i j => Classical.propDecidable (i=j)
variable {R : Mat (I → X)} {i j : I}
variable {T : Operator (I → X)}
variable {r s u v : (I → X) → ℂ} {p q : Equiv.Perm I}
open PortAverage
variable {S : ℝ}

structure Isolated (F : I → X → ℂ) (p : Equiv.Perm I) : Prop where
  distinct : p ≠ p⁻¹
  only : ∀ l, l ≠ p → l ≠ p⁻¹ → (loopValue l F).im = 0

theorem change (F : I → X → ℂ) (p σ : Equiv.Perm I) :
    loopValue (MulAut.conj σ p) F = loopValue p (F ∘ σ) := by
  rw [loopValue,loopValue,← Equiv.prod_comp σ (fun i => dot (F (MulAut.conj σ p i)) (F i))]
  simp only [MulAut.conj_apply,Equiv.Perm.mul_apply,Equiv.Perm.inv_apply_self,Function.comp_apply]

theorem Isolated.relabel {σ : Equiv.Perm I} (h : Isolated (F ∘ σ) p) :
    Isolated F (MulAut.conj σ p) := by
  constructor
  · rw [← map_inv]
    exact (MulAut.conj σ).injective.ne h.distinct
  · intro l
    obtain ⟨k,rfl⟩ := (MulAut.conj σ).surjective l
    rw [← map_inv,change]
    exact fun a b => h.only k (fun y => a (congrArg _ y)) (fun y => b (congrArg _ y))

theorem Isolated.sparse (h : Isolated F p) (k : Mirror F G) :
    Sparse (input F G) p p⁻¹ (amplitude F p) :=
  support k h.distinct (mul_inv_cancel p) h.only

omit [Fintype I] [Fintype X] in
theorem squared (h : p ≠ p⁻¹) : 1 ≠ p*p := by
  intro k
  exact h (inv_eq_of_mul_eq_one_right k.symm).symm

end ClockNetwork.SparseCycle
end

-- ClockSparseCycleResult.lean
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.SparseCycle
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open BinarySign (op mat)
open UnitaryAverage (BasisChange Fixed Actions)
open CycleProbe (changeBasis)
open scoped ComplexConjugate Matrix
variable {X I : Type} [Fintype X] [Fintype I]
variable {U V A B : Mat X} {x y : X → ℂ} {F G : I → X → ℂ}
local instance (priority := 2000) (I X : Type) : DecidableEq (I → X) :=
  fun i j => Classical.propDecidable (i=j)
variable {R : Mat (I → X)} {i j : I}
variable {T : Operator (I → X)}
variable {r s u v : (I → X) → ℂ} {p q : Equiv.Perm I}
open PortAverage
variable {S : ℝ}

theorem third (f : Normal F) (g : Normal G) (k : Mirror F G)
    (y : Isolated F p) (h : p*p*p=1) :
    Best F G (1/2+amplitude F p/Real.sqrt 3) := by
  have a : 1 ≠ p := fun w => y.distinct (by rw [← w,inv_one])
  have b : p*p=p⁻¹ := (inv_eq_of_mul_eq_one_left h).symm
  refine ⟨rotation f g k h,fun _ m => ?_⟩
  exact triangle f g m (abs_nonneg _) (y.sparse k) a (b ▸ squared y.distinct) b (mul_inv_cancel p)

theorem fourth (f : Normal F) (g : Normal G) (k : Mirror F G)
    (y : Isolated F p) (h : p*p*p*p=1) :
    Best F G (1/2+amplitude F p/2) :=
  ⟨interference f g k p,fun _ m =>
    square f g m (abs_nonneg _) (y.sparse k) (squared y.distinct)
      (inv_eq_of_mul_eq_one_left h).symm (by group)⟩

theorem three_ports (f : Normal F) (g : Normal G) (k : Mirror F G)
    (σ : Equiv.Perm I) (y : Isolated (F ∘ σ) p) (h : p*p*p=1) :
    Best F G (1/2+amplitude (F ∘ σ) p/Real.sqrt 3) := by
  rw [amplitude,← change]
  apply third f g k y.relabel
  rw [← map_mul,← map_mul,h,map_one]

theorem four_ports (f : Normal F) (g : Normal G) (k : Mirror F G)
    (σ : Equiv.Perm I) (y : Isolated (F ∘ σ) p) (h : p*p*p*p=1) :
    Best F G (1/2+amplitude (F ∘ σ) p/2) := by
  rw [amplitude,← change]
  apply fourth f g k y.relabel
  rw [← map_mul,← map_mul,← map_mul,h,map_one]

end ClockNetwork.SparseCycle
end
