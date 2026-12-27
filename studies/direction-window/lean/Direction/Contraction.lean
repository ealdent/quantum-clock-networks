import Direction.Precedent

-- ClockPortAveragePowers.lean
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.PortAverage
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

def power (I : Type) [Fintype I] (A : Mat X) := RayFrame.joint (fun _ : I => A)

theorem apply (I : Type) [Fintype I] (A : Mat X) (F : I → X → ℂ) :
    power I A *ᵥ tensor F = tensor (fun i => A *ᵥ F i) := by
  funext x
  simp only [power,RayFrame.joint,tensor,Matrix.mulVec,dotProduct,← prod_mul_distrib]
  exact (Fintype.prod_sum (fun i y => A (x i) y * F i y)).symm

theorem mult (I : Type) [Fintype I] (A B : Mat X) :
    power I (A*B) = power I A * power I B := by
  ext x y
  simp only [power,RayFrame.joint,Matrix.mul_apply,← prod_mul_distrib]
  exact Fintype.prod_sum (fun i z => A (x i) z * B z (y i))

omit [Fintype X] in
theorem adjoint (I : Type) [Fintype I] (A : Mat X) :
    power I Aᴴ = (power I A)ᴴ := by
  ext x y
  simp only [power,RayFrame.joint,Matrix.conjTranspose_apply,Complex.star_def,map_prod]

def diag (f : X → ℂ) := Matrix.diagonal f

omit [Fintype X] in
theorem diagonal (I : Type) [Fintype I] (f : X → ℂ) :
    power I (diag f) = diag (tensor (fun _ : I => f)) := by
  ext x y
  by_cases h : x=y
  · subst y
    simp [power,diag,RayFrame.joint,tensor]
  obtain ⟨i,e⟩ := Function.ne_iff.mp h
  rw [power,RayFrame.joint,diag,diag,Matrix.diagonal_apply_ne _ h]
  exact prod_eq_zero (mem_univ i) (Matrix.diagonal_apply_ne _ e)

theorem identity (X I : Type) [Fintype X] [Fintype I] : power I (1 : Mat X) = 1 := by
  have k : ∀ (Z : Type) [Fintype Z], diag (fun _ : Z => (1:ℂ)) = 1 := by
    intros
    ext i j
    rw [Matrix.one_apply]
    by_cases e : i=j <;> simp [diag,e]
  rw [← k X,diagonal]
  have e : tensor (fun (_ : I) (_ : X) => (1:ℂ)) = fun _ => (1:ℂ) := by
    funext i; simp [tensor]
  rw [e]
  exact k (I → X)

end ClockNetwork.PortAverage
end

-- ClockPortAverageFrame.lean
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.PortAverage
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

open scoped Matrix.Norms.Frobenius
def group (X I : Type) [Fintype X] [Fintype I] : Set (Mat (I → X)) :=
  power I '' {U : Mat X | BasisChange U}

theorem unitary (I : Type) [Fintype I] (u : BasisChange U) :
    BasisChange (power I U) := by
  rw [UnitaryAverage.BasisChange,← PortAverage.adjoint,← mult,show Uᴴ*U=1 from u,identity]

theorem actions (X I : Type) [Fintype X] [Fintype I] : Actions (group X I) := by
  refine ⟨⟨1,UnitaryAverage.identity _,identity ..⟩,?_,?_⟩
  · rintro _ ⟨A,a,rfl⟩ _ ⟨B,b,rfl⟩
    exact ⟨_,UnitaryAverage.compose a b,mult ..⟩
  rintro _ ⟨U,p,rfl⟩
  exact unitary _ p

theorem compact (X I : Type) [Fintype X] [Fintype I] : IsCompact (group X I) :=
  (UnitaryAverage.bases X).image (continuous_matrix fun x y =>
    continuous_finset_prod _ fun i _ => continuous_id.matrix_elem (x i) (y i))

def contrast (F G : I → X → ℂ) := ray (tensor F) - ray (tensor G)

theorem expression (T : Operator (I → X)) (F G : I → X → ℂ) (U : Mat X) :
    RayFrame.chance T F G U =
      (1 + probability T (changeBasis (power I U) (contrast F G)))/2 := by
  rw [RayFrame.chance,RayFrame.rate,RayFrame.read,RayFrame.read,RayFrame.combine,RayFrame.combine,
    contrast,changeBasis,mul_sub,sub_mul,← changeBasis,← changeBasis,
    RayFrame.send,RayFrame.send,apply,apply]
  unfold probability
  rw [mul_sub,Matrix.trace_sub,Complex.sub_re]
  ring

theorem bound (F G : I → X → ℂ) (T : Operator (I → X)) (h : Effect T) :
    ∃ (D : Mat (I → X)) (p : D.IsHermitian), Fixed (group X I) D ∧
      ∃ U, BasisChange U ∧ RayFrame.chance T F G U ≤ RayFrame.chance (BinarySign.choice p) F G 1 := by
  have a := actions X I
  obtain ⟨D,m,r⟩ := UnitaryAverage.exists_fixed a (contrast F G)
  have p := ParityRead.hermitian ((ray_psd (tensor F)).1.sub (ray_psd (tensor G)).1) m
  have k : Fixed (group X I) (mat (BinarySign.choice p)) :=
    fun _ y => BinarySign.commutes_matrix p (r _ y)
  obtain ⟨_,⟨U,u,rfl⟩,s⟩ := UnitaryAverage.actual m (compact X I) a T
  have y := (BinarySign.optimal p).2
  have v := s.trans ((y.2 _ h).trans_eq y.1.symm)
  unfold probability at v
  unfold BinarySign.mat at k
  rw [UnitaryAverage.pairing k a m] at v
  refine ⟨D,p,r,U,u,?_⟩
  rw [expression,expression,identity,show changeBasis (1 : Mat (I → X)) (contrast F G) =
      contrast F G by simp [changeBasis]]
  exact div_le_div_of_nonneg_right (add_le_add le_rfl v) (by norm_num)

end ClockNetwork.PortAverage
end

-- ClockPortAverageCounts.lean
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.PortAverage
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

def count (u : I → X) (a : X) := #{i | u i = a}

theorem grouped (u : I → X) (f : X → ℂ) :
    (∏ i, f (u i)) = ∏ a, f a ^ count u a := by
  rw [← prod_fiberwise' univ u f]
  simp only [prod_const,count]

theorem separate {m n : ℕ} (p : m < n) :
    ∃ z : ℂ, Complex.normSq z = 1 ∧ z^m ≠ z^n := by
  let k := n-m
  have a : (k:ℝ) ≠ 0 := by exact_mod_cast Nat.sub_ne_zero_of_lt p
  let z := ToneRead.spin (Real.pi / k)
  have u : ‖z‖ = 1 := ToneRead.unit _
  have q : z^k = -1 := by
    unfold z
    rw [ToneRead.power,mul_div_cancel₀ _ a]
    exact Complex.ext (by simp [(ToneRead.components _).1]) (by simp [(ToneRead.components _).2])
  refine ⟨z,by rw [Complex.normSq_eq_norm_sq,u,one_pow],fun e => ?_⟩
  have g : z^m ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mp (by rw [u];norm_num))
  rw [show n=m+k by unfold k;omega,pow_add,q] at e
  exact (by norm_num : (1:ℂ) ≠ -1) (mul_left_cancel₀ g (by rw [mul_one];exact e))

theorem diagonal_entry (h : Fixed (group X I) R) {u v : I → X} (p : R u v ≠ 0)
    (f : X → ℂ) (q : ∀ i, Complex.normSq (f i) = 1) :
    (∏ i, f (u i)) = ∏ i, f (v i) := by
  have k := h _ ⟨diag f,ReturnTwist.diagonal_unit q,rfl⟩
  rw [diagonal] at k
  exact UnitaryAverage.diagonal (Z:=I → X) (d:=tensor (fun _ : I => f)) k p

theorem powers (h : Fixed (group X I) R) {u v : I → X} (p : R u v ≠ 0)
    (a : X) {z : ℂ} (e : Complex.normSq z = 1) :
    z ^ count u a = z ^ count v a := by
  let f (i : X) := if i=a then z else 1
  have l : ∀ i, Complex.normSq (f i) = 1 := by
    intro i
    unfold f
    split <;> simp [e]
  have w (x : I → X) : (∏ i, f (x i)) = z ^ count x a := by
    simp only [f,count,← prod_filter,prod_const]
  rw [← w,← w]
  exact diagonal_entry h p f l

theorem counts (h : Fixed (group X I) R) {u v : I → X} (p : R u v ≠ 0)
    (a : X) : count u a = count v a := by
  rcases lt_trichotomy (count u a) (count v a) with r|r|r
  · obtain ⟨_,q,e⟩ := separate r
    exact (e (powers h p a q)).elim
  · exact r
  obtain ⟨_,q,e⟩ := separate r
  exact (e (powers h p a q).symm).elim

end ClockNetwork.PortAverage
end

-- ClockPortAverageLinear.lean
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.PortAverage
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

open scoped ComplexOrder MatrixOrder

theorem same_product (h : Fixed (group X I) R) (f : X → ℂ) :
    Commute (power I (diag f)) R := by
  rw [diagonal]
  change _ * _ = _ * _
  ext u v
  rw [diag,Matrix.diagonal_mul,Matrix.mul_diagonal]
  by_cases e : R u v = 0
  · rw [e,mul_zero,zero_mul]
  have p : tensor (fun _ : I => f) u = tensor (fun _ : I => f) v := by
    change (∏ i, f (u i)) = ∏ i, f (v i)
    rw [grouped,grouped]
    exact prod_congr rfl fun a _ => by rw [counts h e a]
  rw [p,mul_comm]

theorem hermitian (h : Fixed (group X I) R) (u : A.IsHermitian) :
    Commute (power I A) R := by
  obtain ⟨V,f,k,y⟩ := UnitaryClock.diagonalize u
  have a : V * Vᴴ = 1 := Matrix.mul_eq_one_comm.mp k
  have v : A = V * diag (fun i => (f i : ℂ)) * Vᴴ := by
    rw [diag,← y,UnitaryClock.basis,← Matrix.mul_assoc,← Matrix.mul_assoc,
      a,Matrix.one_mul,Matrix.mul_assoc,a,Matrix.mul_one]
  rw [v,mult,mult]
  exact ((h _ ⟨_,k,rfl⟩).mul_left (same_product h _)).mul_left (h _ ⟨_,CycleMaximum.dual k,rfl⟩)

theorem polar (A : Mat X) : ∃ U P, BasisChange U ∧ P.IsHermitian ∧ A=U*P := by
  let P := CFC.sqrt (Aᴴ*A)
  have p : P.IsHermitian := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).isHermitian
  have g : Pᴴ * P = Aᴴ*A := by
    rw [p.eq]
    exact CFC.sqrt_mul_sqrt_self _ (Matrix.posSemidef_conjTranspose_mul_self A).nonneg
  have r : ∀ i j, dot (fun k => P k i) (fun k => P k j) =
      dot (fun k => A k i) (fun k => A k j) := fun i j => congrArg (fun M => M i j) g
  obtain ⟨U,u,e⟩ := RayFrame.gram.mpr r
  exact ⟨U,P,u,p,Matrix.ext fun i j => (congrFun (e j) i).symm⟩

theorem linear (h : Fixed (group X I) R) (A : Mat X) : Commute (power I A) R := by
  obtain ⟨U,P,u,p,rfl⟩ := polar A
  rw [mult]
  exact (h _ ⟨_,u,rfl⟩).mul_left (hermitian h p)

end ClockNetwork.PortAverage
end

-- ClockPortAverageSigns.lean
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.PortAverage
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

def sign (s : I → Bool) (i : I) : ℂ := if s i then -1 else 1
def parity (s : I → Bool) := ∏ i, sign s i
def reverse (j : I) (s : I → Bool) (i : I) := if i=j then !(s i) else s i

omit [Fintype I] in
theorem twice (j : I) (s : I → Bool) : reverse j (reverse j s) = s := by
  funext i
  by_cases e : i=j <;> simp [reverse,e]

def flip (j : I) : Equiv.Perm (I → Bool) where
  toFun := reverse j
  invFun := reverse j
  left_inv := twice j
  right_inv := twice j

theorem odd (j : I) (s : I → Bool) : parity (flip j s) = -parity s := by
  have h : ∏ i ∈ univ.erase j, sign (flip j s) i = ∏ i ∈ univ.erase j, sign s i := by
    refine prod_congr rfl fun i p => ?_
    simp [sign,flip,reverse,(mem_erase.mp p).1]
  have e : sign (flip j s) j = -sign s j := by cases p : s j <;> simp [sign,flip,reverse,p]
  rw [parity,parity,← prod_erase_mul _ _ (mem_univ j),← prod_erase_mul _ (sign s) (mem_univ j),
    h,e,mul_neg]

theorem even (s : I → Bool) : parity s * parity s = 1 := by
  rw [parity,← prod_mul_distrib]
  exact prod_eq_one fun i _ => by unfold sign; split <;> simp

def factor (f : I → I) := ∑ s : I → Bool, parity s * ∏ i, sign s (f i)

theorem absent {f : I → I} (h : ¬ Function.Surjective f) : factor f = 0 := by
  unfold Function.Surjective at h
  push Not at h
  obtain ⟨j,q⟩ := h
  have z : factor f = -factor f := by
    rw [factor,← sum_neg_distrib]
    refine Fintype.sum_equiv (flip j) _ _ (fun s => ?_)
    have k : ∏ i, sign (flip j s) (f i) = ∏ i, sign s (f i) := by
      exact prod_congr rfl fun i _ => by simp [sign,flip,reverse,q i]
    rw [k,odd,neg_mul,neg_neg]
  linear_combination z / 2

theorem present (p : Equiv.Perm I) : factor (fun i => p i) = (Fintype.card (I → Bool) : ℂ) := by
  have e (s : I → Bool) : (∏ i, sign s (p i)) = parity s := Equiv.prod_comp p _
  simp only [factor,e,even,sum_const,card_univ,nsmul_eq_mul,mul_one]

end ClockNetwork.PortAverage
end

-- ClockPortAveragePolarize.lean
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.PortAverage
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

theorem polarization (w : I → I → ℂ) :
    ∑ s : I → Bool, parity s * ∏ i, (∑ j, sign s j * w i j) =
      (Fintype.card (I → Bool) : ℂ) * ∑ p : Equiv.Perm I, ∏ i, w i (p i) := by
  simp only [Fintype.prod_sum,prod_mul_distrib,mul_sum]
  rw [sum_comm]
  have r (u : I → I) :
      ∑ s : I → Bool, parity s * ((∏ i, sign s (u i)) * ∏ i, w i (u i)) =
        factor u * ∏ i, w i (u i) := by
    rw [factor,sum_mul]
    simp only [mul_assoc]
  simp only [r]
  symm
  refine Fintype.sum_of_injective (fun p : Equiv.Perm I => fun i => p i)
    (fun _ _ e => Equiv.ext (congrFun e)) _ _ ?_ ?_
  · intro f h
    have q : ¬ Function.Surjective f := by
      intro k
      exact h ⟨Equiv.ofBijective f ⟨Finite.injective_iff_surjective.mpr k,k⟩,rfl⟩
    rw [absent q,zero_mul]
  intro p
  rw [present p]

def sym (M : I → Mat X) :=
  ∑ p : Equiv.Perm I, RayFrame.joint (fun i => M (p i))

omit [Fintype X] in
theorem polarization_matrix (M : I → Mat X) :
    ∑ s : I → Bool, parity s • power I (∑ j, sign s j • M j) =
      (Fintype.card (I → Bool) : ℂ) • sym M := by
  ext x y
  simp only [sym,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,power,RayFrame.joint]
  exact polarization (fun i j => M j (x i) (y i))

theorem symmetric (h : Fixed (group X I) R) (M : I → Mat X) :
    Commute (sym M) R := by
  have r : Commute ((Fintype.card (I → Bool) : ℂ) • sym M) R := by
    rw [← polarization_matrix]
    change _ * _ = _ * _
    rw [sum_mul,mul_sum]
    exact sum_congr rfl fun _ _ => ((linear h _).smul_left _).eq
  have a : (Fintype.card (I → Bool) : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  change _ * _ = _ * _ at r ⊢
  rw [Matrix.smul_mul,Matrix.mul_smul] at r
  exact smul_right_injective _ a r

end ClockNetwork.PortAverage
end

-- ClockPortAveragePermutations.lean
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.PortAverage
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

def permute (p : Equiv.Perm I) (x : (I → X) → ℂ) (u : I → X) := x (u ∘ p.symm)

omit [Fintype I] [Fintype X] in
theorem unchanged (x : (I → X) → ℂ) : permute 1 x = x := rfl

omit [Fintype I] [Fintype X] in
theorem compose (p q : Equiv.Perm I) (u : (I → X) → ℂ) :
    permute p (permute q u) = permute (q*p) u := rfl

omit [Fintype X] in
theorem product (p : Equiv.Perm I) (F : I → X → ℂ) :
    permute p (tensor F) = tensor (F ∘ p) := by
  funext x
  simpa [permute,tensor] using (Equiv.prod_comp p (fun i => F i (x (p.symm i)))).symm

def kernel (r s : (I → X) → ℂ) : Mat (I → X) :=
  ∑ p : Equiv.Perm I, Matrix.vecMulVec (permute p r) (star (permute p s))

theorem pure (h : Fixed (group X I) R) (F G : I → X → ℂ) :
    Commute (kernel (tensor F) (tensor G)) R := by
  have e : kernel (tensor F) (tensor G) = sym (fun i => Matrix.vecMulVec (F i) (star (G i))) := by
    apply sum_congr rfl
    intro p _
    ext x y
    simp only [product,Matrix.vecMulVec_apply,Pi.star_apply,Complex.star_def,tensor,
      RayFrame.joint,Function.comp_apply,map_prod,prod_mul_distrib]
  rw [e]
  exact symmetric h _

omit [Fintype X] in
theorem column (u : I → X) : tensor (fun i => LateSign.ket (u i)) = LateSign.ket u := by
  funext x
  by_cases e : x=u
  · subst x
    simp [tensor,LateSign.ket]
  obtain ⟨i,h⟩ := Function.ne_iff.mp e
  change (∏ j, LateSign.ket (u j) (x j)) = if x=u then (1:ℂ) else 0
  rw [if_neg e]
  exact prod_eq_zero (mem_univ i) (by simp [LateSign.ket,h])

end ClockNetwork.PortAverage
end

-- ClockPortAverageKernel.lean
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.PortAverage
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

theorem expansion (r s : (I → X) → ℂ) :
    kernel r s = ∑ x, ∑ y, (r x * conj (s y)) •
      kernel (LateSign.ket x) (LateSign.ket y) := by
  simp only [kernel,Finset.smul_sum]
  conv_rhs =>
    arg 2;ext x;rw [sum_comm]
  symm
  rw [sum_comm]
  refine sum_congr rfl fun p _ => ?_
  ext i j
  simp [Matrix.sum_apply,Matrix.vecMulVec_apply,Pi.star_apply,permute,LateSign.ket]

theorem commutes (h : Fixed (group X I) R) (r s : (I → X) → ℂ) :
    Commute (kernel r s) R := by
  rw [expansion]
  change _ * _ = _ * _
  rw [sum_mul,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_mul,mul_sum]
  refine sum_congr rfl fun j _ => ?_
  have q := pure h (fun k => LateSign.ket (i k)) (fun k => LateSign.ket (j k))
  rw [column,column] at q
  exact (q.smul_left _).eq

theorem pairing (r s u v : (I → X) → ℂ) :
    dot u (kernel r s *ᵥ v) =
      ∑ p : Equiv.Perm I, dot u (permute p r) * dot (permute p s) v := by
  rw [kernel,Matrix.sum_mulVec,dot_sum_r]
  refine sum_congr rfl fun p _ => ?_
  have e : Matrix.vecMulVec (permute p r) (star (permute p s)) *ᵥ v =
      dot (permute p s) v • permute p r := by
    rw [Matrix.vecMulVec_mulVec]
    ext i
    exact mul_comm _ _
  rw [e,dot_scale_r,mul_comm]

theorem transfer (h : Fixed (group X I) R) (a : R.IsHermitian) (r s u v : (I → X) → ℂ) :
    dot (R *ᵥ u) (kernel r s *ᵥ v) = dot u (kernel r s *ᵥ (R *ᵥ v)) := by
  rw [Matrix.mulVec_mulVec,(commutes h r s).eq,← Matrix.mulVec_mulVec]
  exact (BinarySign.symmetric a u _).symm

end ClockNetwork.PortAverage
end

-- ClockPortAverageTransform.lean
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.PortAverage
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

def transform (r s u v : (I → X) → ℂ) (p : Equiv.Perm I) :=
  dot (permute p r) u - dot (permute p s) v

theorem paired (r s u v a b : (I → X) → ℂ) :
    dot (transform r s u v) (transform r s a b) =
      dot u (kernel r r *ᵥ a) - dot u (kernel r s *ᵥ b)
      - dot v (kernel s r *ᵥ a) + dot v (kernel s s *ᵥ b) := by
  rw [pairing,pairing,pairing,pairing,← sum_sub_distrib,← sum_sub_distrib,← sum_add_distrib]
  refine sum_congr rfl fun p _ => ?_
  simp only [transform,map_sub,dual]
  ring

theorem exchange (h : Fixed (group X I) R) (k : R.IsHermitian) (r s u v a b : (I → X) → ℂ) :
    dot (transform r s (R *ᵥ u) (R *ᵥ v)) (transform r s a b) =
      dot (transform r s u v) (transform r s (R *ᵥ a) (R *ᵥ b)) := by
  simp only [paired,transfer h k]

theorem sub (r s u v a b : (I → X) → ℂ) :
    transform r s (u-a) (v-b) = transform r s u v - transform r s a b := by
  funext p
  simp only [transform,Pi.sub_apply,dot_sub_r]
  ring

structure Observable (R : Mat (I → X)) : Prop where
  fixed : Fixed (group X I) R
  herm : R.IsHermitian
  cube : R*R*R=R

theorem contraction (h : Observable R) (r s u v : (I → X) → ℂ) :
    weight (transform r s (R *ᵥ u) (R *ᵥ v)) ≤ weight (transform r s u v) := by
  have a := exchange h.fixed h.herm r s
  have b (x : (I → X) → ℂ) : R *ᵥ (R *ᵥ (R *ᵥ x)) = R *ᵥ x := by
    rw [Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,h.cube]
  have e : dot (transform r s (u - R *ᵥ (R *ᵥ u)) (v - R *ᵥ (R *ᵥ v)))
      (transform r s (u - R *ᵥ (R *ᵥ u)) (v - R *ᵥ (R *ᵥ v))) =
      dot (transform r s u v) (transform r s u v) -
      dot (transform r s (R *ᵥ u) (R *ᵥ v)) (transform r s (R *ᵥ u) (R *ᵥ v)) := by
    rw [sub,dot_sub_l,dot_sub_r,dot_sub_r,a,a,a,b,b,a]
    ring
  rw [dot_self,dot_self,dot_self,← Complex.ofReal_sub,Complex.ofReal_inj] at e
  exact sub_nonneg.mp (e ▸ weight_nn _)

end ClockNetwork.PortAverage
end

-- ClockPortAverageObservable.lean
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.PortAverage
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

def reflect (A : Operator X) := A + A - 1

theorem cube {A : Operator X} {J : Type} [Fintype J] [DecidableEq J] (B : Reservoir.Basis A J) :
    reflect (BinarySign.test B) * reflect (BinarySign.test B) * reflect (BinarySign.test B) =
    reflect (BinarySign.test B) := by
  apply BinarySign.ext B
  intro j
  let c := (BinarySign.value (B.energy j) : ℂ)
  have e : reflect (BinarySign.test B) (B.vec j) = (c+c-1) • B.vec j := by
    rw [reflect,LinearMap.sub_apply,LinearMap.add_apply,Module.End.one_apply,
        BinarySign.acts B (B.eigen j),sub_smul,add_smul,one_smul]
  have v : (c+c-1)*((c+c-1)*(c+c-1))=c+c-1 := by
    unfold c BinarySign.value
    split_ifs <;> norm_num
  rw [Module.End.mul_apply,Module.End.mul_apply,e,map_smul,e,map_smul,map_smul,e,
    smul_smul,smul_smul]
  first | rw [v] | rw [mul_assoc,v]

theorem observable (h : R.IsHermitian) (k : Fixed (group X I) R) :
    Observable (mat (reflect (BinarySign.choice h))) := by
  have a := (BatchRead.positive (BinarySign.optimal h).1).1
  have m : mat (reflect (BinarySign.choice h)) =
      mat (BinarySign.choice h) + mat (BinarySign.choice h) - 1 := by
    rw [reflect,mat,map_sub,map_add,LinearMap.toMatrix'_one]
    rfl
  refine ⟨?_,?_,?_⟩
  · rw [m]
    intro U u
    have b := BinarySign.commutes_matrix h (k _ u)
    exact (b.add_right b).sub_right (Commute.one_right _)
  · rw [m]
    exact (a.add a).sub Matrix.isHermitian_one
  · have b := congrArg mat (cube (Reservoir.energyBasis (BinarySign.symmetric h)))
    rw [mat,LinearMap.toMatrix'_mul,LinearMap.toMatrix'_mul] at b
    exact b

end ClockNetwork.PortAverage
end

-- ClockPortAverageBound.lean
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.PortAverage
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

def input (F G : I → X → ℂ) := transform (tensor F) (tensor G) (tensor F) (tensor G)
def output (F G : I → X → ℂ) (R : Mat (I → X)) :=
  transform (tensor F) (tensor G) (R *ᵥ tensor F) (R *ᵥ tensor G)

theorem loops (p : Equiv.Perm I) (F G : I → X → ℂ) :
    input F G p = loopValue p F - loopValue p G := by
  rw [input,transform,product,product,tensor_dot,tensor_dot]
  rfl

theorem centered (M : Operator (I → X)) (v : (I → X) → ℂ) :
    (dot v (mat (reflect M) *ᵥ v)).re = mean M v + mean M v - weight v := by
  change (dot v (op (mat (reflect M)) v)).re = _
  rw [BinarySign.recover,reflect,LinearMap.sub_apply,LinearMap.add_apply,
      Module.End.one_apply,dot_sub_r,dot_add_r,dot_self,Complex.sub_re,Complex.add_re,
      Complex.ofReal_re,mean]

theorem difference (M : Operator (I → X)) (f : Normal F) (g : Normal G) :
    RayFrame.chance M F G 1 =
      1/2 + (output F G (mat (reflect M)) 1).re/4 := by
  rw [RayFrame.chance,RayFrame.rate,RayFrame.read,RayFrame.read,RayFrame.combine,
      RayFrame.combine,prob_ray,prob_ray,output,transform,unchanged,unchanged,
      Complex.sub_re,centered,centered,tensor_weight f,tensor_weight g]
  simp only [Matrix.one_mulVec]
  ring

theorem adverse (f : Normal F) (g : Normal G) (h : Effect T) :
    ∃ (R : Mat (I → X)) (U : Mat X), Observable R ∧ BasisChange U ∧
      RayFrame.chance T F G U ≤ 1/2 + (output F G R 1).re/4 := by
  obtain ⟨D,p,k,U,u,s⟩ := bound F G T h
  exact ⟨_,U,observable p k,u,s.trans_eq (difference _ f g)⟩

end ClockNetwork.PortAverage
end
