import Direction.Averaging

-- ClockThreeSymmetryGroup.lean
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.ThreeSymmetry
open Readout Resonance Offset Apparatus Grouped

open EnergyShell BinaryStates Selection
open BinarySign (op mat)
open scoped ComplexConjugate ComplexOrder MatrixOrder Kronecker
variable {Z : Type} [Fintype Z] {A B C U : Mat Z} {F : Z → ℝ} {a : ℂ}
open CycleProbe (Three turn cycle copies changeBasis)
open UnitaryAverage (BasisChange Actions Fixed relabel)
variable {D R : Mat (Three Z)} {x y : Three Z} {i j k l : Z}

def parallel (U : Mat Z) := copies U U U

def group (Z : Type) [Fintype Z] : Set (Mat (Three Z)) :=
  {R | ∃ U : Mat Z, BasisChange U ∧ R = parallel U}

omit [Fintype Z] in
theorem at_ports (U : Mat Z) (x y : Three Z) :
    parallel U x y = U x.1.1 y.1.1 * U x.1.2 y.1.2 * U x.2 y.2 := rfl

theorem changes (U A B C : Mat Z) :
    changeBasis (parallel U) (copies A B C) =
      copies (changeBasis U A) (changeBasis U B) (changeBasis U C) := by
  rw [parallel,copies,copies,UnitaryAverage.tensor_change,UnitaryAverage.tensor_change];rfl

theorem actions (Z : Type) [Fintype Z] : Actions (group Z) where
  id := by
    refine ⟨1,UnitaryAverage.identity Z,?_⟩
    change UnitaryAverage.eye ((Z × Z) × Z) = _
    rw [UnitaryAverage.both,UnitaryAverage.both];rfl
  mul := by
    rintro _ ⟨U,h,rfl⟩ _ ⟨V,g,rfl⟩
    refine ⟨U*V,UnitaryAverage.compose h g,?_⟩
    simp only [parallel,copies,Matrix.mul_kronecker_mul]
  preserves := by
    rintro _ ⟨U,h,rfl⟩
    exact UnitaryAverage.tensor (UnitaryAverage.tensor h h) h

theorem compact (Z : Type) [Fintype Z] : IsCompact (group Z) := by
  have k : group Z = parallel '' {U : Mat Z | BasisChange U} := by
    ext R
    simp [group,eq_comm]
  rw [k]
  exact (UnitaryAverage.bases Z).image (UnitaryAverage.kron
    (UnitaryAverage.kron continuous_id continuous_id) continuous_id)

def Invariant (R : Mat (Three Z)) := Fixed (group Z) R

theorem means (h : Invariant R) (u : BasisChange U) : Commute (parallel U) R :=
  h _ ⟨U,u,rfl⟩

end ClockNetwork.ThreeSymmetry
end

-- ClockThreeSymmetryPorts.lean
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.ThreeSymmetry
open Readout Resonance Offset Apparatus Grouped

open EnergyShell BinaryStates Selection
open BinarySign (op mat)
open scoped ComplexConjugate ComplexOrder MatrixOrder Kronecker
variable {Z : Type} [Fintype Z] {A B C U : Mat Z} {F : Z → ℝ} {a : ℂ}
open CycleProbe (Three turn cycle copies changeBasis)
open UnitaryAverage (BasisChange Actions Fixed relabel)
variable {D R : Mat (Three Z)} {x y : Three Z} {i j k l : Z}

def first (x : Three Z) := ((x.1.2,x.1.1),x.2)
def last (x : Three Z) := ((x.1.1,x.2),x.1.2)
def outer (x : Three Z) := ((x.2,x.1.2),x.1.1)

theorem permutes (f : Three Z → Three Z) (p : Function.Injective f)
    (e : ∀ (U : Mat Z) x y, parallel U (f x) (f y) = parallel U x y) :
    Invariant (relabel f) := by
  rintro _ ⟨U,_,rfl⟩
  change _ * _ = _ * _
  ext x y
  obtain ⟨z,rfl⟩ := (Finite.surjective_of_injective p) y
  rw [UnitaryAverage.row,UnitaryAverage.column p,e]

omit [Fintype Z] in
theorem turn_matrix (Z : Type) : cycle Z = relabel (@turn Z) := by
  ext i j
  by_cases h : turn i = j <;> simp [CycleProbe.cycle,relabel,h]

theorem rotating (Z : Type) [Fintype Z] : Invariant (cycle Z) := by
  rw [turn_matrix]
  apply permutes turn (Function.LeftInverse.injective
    (show Function.LeftInverse (fun x => turn (turn x)) (@turn Z) from fun x => rfl))
  intro U x y
  simp only [at_ports,turn];ring

theorem ab (Z : Type) [Fintype Z] : Invariant (relabel (@first Z)) := by
  apply permutes first (Function.LeftInverse.injective
    (show Function.LeftInverse first (@first Z) from fun x => rfl))
  intro U x y
  simp only [at_ports,first];ring

theorem bc (Z : Type) [Fintype Z] : Invariant (relabel (@last Z)) := by
  apply permutes last (Function.LeftInverse.injective
    (show Function.LeftInverse last (@last Z) from fun x => rfl))
  intro U x y
  simp only [at_ports,last];ring

theorem ac (Z : Type) [Fintype Z] : Invariant (relabel (@outer Z)) := by
  apply permutes outer (Function.LeftInverse.injective
    (show Function.LeftInverse outer (@outer Z) from fun x => rfl))
  intro U x y
  simp only [at_ports,outer];ring

theorem back (Z : Type) [Fintype Z] : Invariant (cycle Z * cycle Z) :=
  fun _ p => (rotating Z _ p).mul_right (rotating Z _ p)

end ClockNetwork.ThreeSymmetry
end

-- ClockThreeSymmetrySupport.lean
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.ThreeSymmetry
open Readout Resonance Offset Apparatus Grouped

open EnergyShell BinaryStates Selection
open BinarySign (op mat)
open scoped ComplexConjugate ComplexOrder MatrixOrder Kronecker
variable {Z : Type} [Fintype Z] {A B C U : Mat Z} {F : Z → ℝ} {a : ℂ}
open CycleProbe (Three turn cycle copies changeBasis)
open UnitaryAverage (BasisChange Actions Fixed relabel)
variable {D R : Mat (Three Z)} {x y : Three Z} {i j k l : Z}

open ExchangeRead (color spot)

def tint (i : Z) (x : Three Z) := color i x.1 * spot i x.2

def Related (x y : Three Z) := y = x ∨ y = turn x ∨ y = turn (turn x) ∨
    y = first x ∨ y = last x ∨ y = outer x

theorem colors (h : Invariant R) (p : R x y ≠ 0) (i : Z) : tint i x = tint i y := by
  have m : Matrix.diagonal (tint i) ∈ group Z := by
    refine ⟨_,UnitaryAverage.phase i,?_⟩
    rw [parallel,copies,Matrix.diagonal_kronecker_diagonal,Matrix.diagonal_kronecker_diagonal]
    rfl
  exact UnitaryAverage.diagonal (h _ m) p

omit [Fintype Z] in
theorem missing (i : Z) (x : Three Z) :
    tint i x = 1 ↔ i ≠ x.1.1 ∧ i ≠ x.1.2 ∧ i ≠ x.2 := by
  unfold tint color ExchangeRead.tag spot
  split_ifs <;> norm_num [*,Complex.ext_iff]

omit [Fintype Z] in
theorem same_last (h : ∀ i : Z, tint i x = tint i y) (p : x.2 = y.2) :
    x.1 = y.1 ∨ y.1 = x.1.swap := by
  by_contra! g
  obtain ⟨i,r⟩ := ExchangeRead.distinguish g.1 g.2
  have t := h i
  rw [tint,tint,p] at t
  exact r (mul_right_cancel₀ (by unfold spot;split_ifs <;> simp) t).symm

theorem support (h : Invariant R) (p : R x y ≠ 0) : Related x y := by
  have t := colors h p
  obtain ⟨⟨i,j⟩,k⟩ := x
  obtain ⟨⟨l,m⟩,n⟩ := y
  have g : k=l ∨ k=m ∨ k=n := by
    by_contra! a
    have e := (missing k ((l,m),n)).mpr a
    rw [← t,missing] at e
    exact e.2.2 rfl
  rcases g with rfl|rfl|rfl
  · have c := same_last (x:=((i,j),k)) (y:=((m,n),k))
      (fun r => by rw [t r];simp only [tint,color,ExchangeRead.tag];ring) rfl
    simp only [Related,first,last,outer,turn,Prod.mk.injEq,Prod.swap_prod_mk] at *
    aesop
  · have c := same_last (x:=((i,j),k)) (y:=((l,n),k))
      (fun r => by rw [t r];simp only [tint,color,ExchangeRead.tag];ring) rfl
    simp only [Related,first,last,outer,turn,Prod.mk.injEq,Prod.swap_prod_mk] at *
    aesop
  have c := same_last t rfl
  simp only [Related,first,last,outer,turn,Prod.mk.injEq,Prod.swap_prod_mk] at *
  aesop

end ClockNetwork.ThreeSymmetry
end

-- ClockThreeSymmetryLetters.lean
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.ThreeSymmetry
open Readout Resonance Offset Apparatus Grouped

open EnergyShell BinaryStates Selection
open BinarySign (op mat)
open scoped ComplexConjugate ComplexOrder MatrixOrder Kronecker
variable {Z : Type} [Fintype Z] {A B C U : Mat Z} {F : Z → ℝ} {a : ℂ}
open CycleProbe (Three turn cycle copies changeBasis)
open UnitaryAverage (BasisChange Actions Fixed relabel)
variable {D R : Mat (Three Z)} {x y : Three Z} {i j k l : Z}

def map3 (f : Z → Z) := Prod.map (Prod.map f f) f

def weight3 (d : Z → ℂ) (x : Three Z) := d x.1.1 * d x.1.2 * d x.2

omit [Fintype Z] in
theorem preserve (d : Z → ℂ) (e : Related x y) : weight3 d x = weight3 d y := by
  rcases e with rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [weight3,first,last,outer,turn] <;> ring

theorem diagonal (h : Invariant R) (d : Z → ℂ) :
    Commute (parallel (Matrix.diagonal d)) R := by
  change _ * _ = _ * _
  rw [parallel,copies,Matrix.diagonal_kronecker_diagonal,Matrix.diagonal_kronecker_diagonal]
  ext x y
  rw [Matrix.diagonal_mul,Matrix.mul_diagonal]
  by_cases e : R x y = 0
  · rw [e,mul_zero,zero_mul]
  change weight3 d x * R x y = R x y * weight3 d y
  rw [preserve d (support h e),mul_comm]

omit [Fintype Z] in
theorem lifted (f : Z → Z) : relabel (map3 f) = parallel (relabel f) := by
  rw [map3,UnitaryAverage.together,UnitaryAverage.together];rfl

theorem relabeled (h : Invariant R) {f : Z → Z} (v : Function.Injective f) (x y : Three Z) :
    R (map3 f x) (map3 f y) = R x y := by
  apply UnitaryAverage.equivariant ((v.prodMap v).prodMap v)
  change Commute (relabel (map3 f)) R
  rw [lifted]
  exact means h (UnitaryAverage.permutation v)

theorem product (h : Commute (parallel A) R) (g : Commute (parallel B) R) :
    Commute (parallel (A*B)) R := by
  have t : parallel (A*B) = parallel A * parallel B := by
    simp only [parallel,copies,Matrix.mul_kronecker_mul]
  rw [t]
  exact h.mul_left g

end ClockNetwork.ThreeSymmetry
end

-- ClockThreeSymmetryMixer.lean
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.ThreeSymmetry
open Readout Resonance Offset Apparatus Grouped

open EnergyShell BinaryStates Selection
open BinarySign (op mat)
open scoped ComplexConjugate ComplexOrder MatrixOrder Kronecker
variable {Z : Type} [Fintype Z] {A B C U : Mat Z} {F : Z → ℝ} {a : ℂ}
open CycleProbe (Three turn cycle copies changeBasis)
open UnitaryAverage (BasisChange Actions Fixed relabel)
variable {D R : Mat (Three Z)} {x y : Three Z} {i j k l : Z}

def flip (i j : Z) := relabel (Equiv.swap i j)

def mix (i j : Z) :=
  (3/5:ℂ) • (1 : Mat Z) + (4*Complex.I/5) • flip i j

omit [Fintype Z] in
theorem adj (i j : Z) : (flip i j).conjTranspose = flip i j := by
  ext x y
  have e : Equiv.swap i j y = x ↔ Equiv.swap i j x = y := by
    constructor <;> intro h <;> rw [← h,Equiv.swap_apply_self]
  simp only [Matrix.conjTranspose_apply,flip,relabel,e]
  split <;> simp

theorem involution (i j : Z) : flip i j * flip i j = 1 := by
  have r := UnitaryAverage.permutation (Equiv.swap i j).injective
  change (flip i j).conjTranspose * flip i j = 1 at r
  rwa [adj] at r

theorem mixing (i j : Z) : BasisChange (mix i j) := by
  rw [BasisChange,mix,Matrix.conjTranspose_add,Matrix.conjTranspose_smul,
    Matrix.conjTranspose_smul,Matrix.conjTranspose_one,adj,add_mul,mul_add,mul_add]
  simp only [Matrix.smul_mul,Matrix.mul_smul,one_mul,mul_one,involution,smul_smul,
    Complex.star_def,map_div₀,map_mul,map_ofNat,Complex.conj_I]
  have c : (4*Complex.I/5)* -(4*Complex.I/5) = (16/25:ℂ) := by
    linear_combination (-16/25:ℂ) * Complex.I_mul_I
  rw [mul_neg,neg_div,c]
  module

end ClockNetwork.ThreeSymmetry
end

-- ClockThreeSymmetryCollapse.lean
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.ThreeSymmetry
open Readout Resonance Offset Apparatus Grouped

open EnergyShell BinaryStates Selection
open BinarySign (op mat)
open scoped ComplexConjugate ComplexOrder MatrixOrder Kronecker
variable {Z : Type} [Fintype Z] {A B C U : Mat Z} {F : Z → ℝ} {a : ℂ}
open CycleProbe (Three turn cycle copies changeBasis)
open UnitaryAverage (BasisChange Actions Fixed relabel)
variable {D R : Mat (Three Z)} {x y : Three Z} {i j k l : Z}

def merge (i j x : Z) := if x = i then j else x

def coeff (i j x : Z) : ℂ :=
  if x = i then 4*Complex.I/5 else if x = j then 3/5 else 3/5 + 4*Complex.I/5

omit [Fintype Z] in
theorem live (i j x : Z) : coeff i j x ≠ 0 := by
  unfold coeff
  split_ifs
  · exact div_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero) (by norm_num)
  · norm_num
  intro h
  have a := congrArg Complex.re h
  norm_num [Complex.div_re] at a

omit [Fintype Z] in
theorem reduced (p : i ≠ j) (x y : Z) :
    mix i j x y * (if y=i then 0 else 1) = coeff i j x * relabel (merge i j) x y := by
  by_cases u : x=i
  · subst x
    by_cases v : y=i
    · subst y;simp [coeff,relabel,merge,p.symm]
    simp [mix,flip,relabel,merge,coeff,v,Ne.symm v]
  by_cases w : x=j
  · subst x
    by_cases v : y=i
    · subst y;simp [coeff,relabel,merge,p.symm]
    simp [mix,Matrix.one_apply,flip,relabel,merge,coeff,v,Ne.symm v,u]
  by_cases v : y=x
  · subst y
    simp [mix,flip,relabel,merge,coeff,u,w,
      Equiv.swap_apply_of_ne_of_ne u w]
  simp [mix,flip,relabel,merge,coeff,u,w,
    Equiv.swap_apply_of_ne_of_ne u w,Ne.symm v]

theorem collapse (p : i ≠ j) (h : Invariant R) :
    Commute (relabel (map3 (merge i j))) R := by
  have e : relabel (merge i j) =
      Matrix.diagonal (fun x => (coeff i j x)⁻¹) *
        (mix i j * Matrix.diagonal (fun y => if y=i then 0 else 1)) := by
    ext x y
    rw [Matrix.diagonal_mul,Matrix.mul_diagonal,reduced p,← mul_assoc,inv_mul_cancel₀ (live i j x),
      one_mul]
  rw [lifted,e]
  exact product (diagonal h _) (product (means h (mixing i j)) (diagonal h _))

end ClockNetwork.ThreeSymmetry
end

-- ClockThreeSymmetryReach.lean
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.ThreeSymmetry
open Readout Resonance Offset Apparatus Grouped

open EnergyShell BinaryStates Selection
open BinarySign (op mat)
open scoped ComplexConjugate ComplexOrder MatrixOrder Kronecker
variable {Z : Type} [Fintype Z] {A B C U : Mat Z} {F : Z → ℝ} {a : ℂ}
open CycleProbe (Three turn cycle copies changeBasis)
open UnitaryAverage (BasisChange Actions Fixed relabel)
variable {D R : Mat (Three Z)} {x y : Three Z} {i j k l : Z}

def EmptyRow (R : Mat (Three Z)) (x : Three Z) := ∀ y, R x y = 0

theorem send (h : Invariant R) (e : EmptyRow R x) (f : Equiv.Perm Z) :
    EmptyRow R (map3 f x) := by
  intro y
  obtain ⟨z,rfl⟩ := (Finite.surjective_of_injective
    ((f.injective.prodMap f.injective).prodMap f.injective)) y
  exact (relabeled h f.injective x z).trans (e z)

theorem join (h : Invariant R) (e : EmptyRow R x) (i j : Z) :
    EmptyRow R (map3 (merge i j) x) := by
  by_cases p : i=j
  · subst j
    have g : merge i i = id := by ext y;simp [merge];exact Eq.symm
    rw [g];exact e
  intro y
  rw [← UnitaryAverage.row (map3 (merge i j)) R x y,(collapse p h).eq,Matrix.mul_apply]
  exact sum_eq_zero fun z _ => by rw [e z,zero_mul]

theorem second (h : Invariant R) (e : EmptyRow R ((i,j),k))
    (a : i ≠ j) (b : i ≠ k) (c : j ≠ k) (t : Z) :
    ∃ u, i ≠ u ∧ t ≠ u ∧ EmptyRow R ((i,t),u) := by
  by_cases w : i=t
  · subst t
    exact ⟨k,b,b,by simpa [map3,Prod.map,merge,a,c.symm] using join h e j i⟩
  let f := Equiv.swap j t
  have g : f i = i := Equiv.swap_apply_of_ne_of_ne a w
  have v : f j = t := Equiv.swap_apply_left _ _
  refine ⟨f k,g ▸ f.injective.ne b,v ▸ f.injective.ne c,?_⟩
  simpa only [map3,Prod.map,g,v] using send h e f

theorem reach (h : Invariant R) (e : EmptyRow R ((i,j),k))
    (a : i ≠ j) (b : i ≠ k) (c : j ≠ k) : R = 0 := by
  ext ⟨⟨s,t⟩,u⟩ y
  let f := Equiv.swap i s
  have v : f i = s := Equiv.swap_apply_left _ _
  have z : EmptyRow R ((f i,f j),f k) := send h e f
  obtain ⟨w,q,r,g⟩ := second h z (f.injective.ne a) (f.injective.ne b) (f.injective.ne c) t
  have m := join h g w u
  rw [v] at m q
  simpa [map3,Prod.map,merge,q,r] using m y

end ClockNetwork.ThreeSymmetry
end

-- ClockThreeSymmetryExpansion.lean
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.ThreeSymmetry
open Readout Resonance Offset Apparatus Grouped

open EnergyShell BinaryStates Selection
open BinarySign (op mat)
open scoped ComplexConjugate ComplexOrder MatrixOrder Kronecker
variable {Z : Type} [Fintype Z] {A B C U : Mat Z} {F : Z → ℝ} {a : ℂ}
open CycleProbe (Three turn cycle copies changeBasis)
open UnitaryAverage (BasisChange Actions Fixed relabel)
variable {D R : Mat (Three Z)} {x y : Three Z} {i j k l : Z}

def form (Z : Type) [Fintype Z] (a b c u v w : ℂ) : Mat (Three Z) :=
  a • (1 : Mat (Three Z)) + b • cycle Z + c • (cycle Z * cycle Z) +
  u • relabel first + v • relabel last + w • relabel outer

def Spanned (R : Mat (Three Z)) := ∃ a b c u v w, R = form Z a b c u v w

theorem subtract (h : Invariant R) (g : Invariant D) : Invariant (R-D) :=
  fun _ p => (h _ p).sub_right (g _ p)

theorem formed (Z : Type) [Fintype Z] (a b c u v w : ℂ) :
    Invariant (form Z a b c u v w) := by
  intro M p
  have m : Commute M (1 : Mat (Three Z)) := Commute.one_right _
  exact (((((m.smul_right a).add_right ((rotating Z M p).smul_right b)).add_right
    ((back Z M p).smul_right c)).add_right ((ab Z M p).smul_right u)).add_right
    ((bc Z M p).smul_right v)).add_right ((ac Z M p).smul_right w)

theorem large (h : Invariant R) (p : i ≠ j) (q : i ≠ k) (r : j ≠ k) : Spanned R := by
  let t : Three Z := ((i,j),k)
  let f := R t
  let S := form Z (f t) (f (turn t)) (f (turn (turn t)))
    (f (first t)) (f (last t)) (f (outer t))
  refine ⟨_,_,_,_,_,_,show R = S from sub_eq_zero.mp ?_⟩
  have d := subtract h (show Invariant S from formed Z _ _ _ _ _ _)
  apply reach d _ p q r
  intro y
  by_contra e
  have b := support d e
  rcases b with rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [S,f,t,form,CycleProbe.twice,CycleProbe.cycle,relabel,
      turn,first,last,outer,p,q,r,p.symm,q.symm,r.symm] at e

end ClockNetwork.ThreeSymmetry
end

-- ClockThreeSymmetryBlock.lean
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.ThreeSymmetry
open Readout Resonance Offset Apparatus Grouped

open EnergyShell BinaryStates Selection
open BinarySign (op mat)
open scoped ComplexConjugate ComplexOrder MatrixOrder Kronecker
variable {Z : Type} [Fintype Z] {A B C U : Mat Z} {F : Z → ℝ} {a : ℂ}
open CycleProbe (Three turn cycle copies changeBasis)
open UnitaryAverage (BasisChange Actions Fixed relabel)
variable {D R : Mat (Three Z)} {x y : Three Z} {i j k l : Z}

def flat (i : Z) : Three Z := ((i,i),i)
def one (i j : Z) : Three Z := ((j,i),i)
def two (i j : Z) : Three Z := ((i,j),i)
def three (i j : Z) : Three Z := ((i,i),j)

def InBlock (i j : Z) (x : Three Z) :=
  x = one i j ∨ x = two i j ∨ x = three i j

omit [Fintype Z] in
theorem stable (p : InBlock i j x) (e : Related x y) : InBlock i j y := by
  rcases p with rfl|rfl|rfl <;> rcases e with rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [InBlock,one,two,three,first,last,outer,turn]

omit [Fintype Z] in
theorem fall (p : InBlock i j x) : map3 (merge j i) x = flat i := by
  rcases p with rfl|rfl|rfl <;> simp [map3,Prod.map,merge,one,two,three,flat]

theorem alone (h : Invariant R) (e : R (flat i) (flat i) = 0) :
    EmptyRow R (flat i) := by
  intro y
  by_contra t
  have d : y=flat i := by
    rcases support h t with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
  exact t (d ▸ e)

theorem fill (h : Invariant R) (n : i ≠ j) (e : R (flat i) (flat i) = 0)
    (p : InBlock i j x) (a : R x (one i j) = 0) (b : R x (two i j) = 0) :
    EmptyRow R x := by
  intro y
  by_contra r
  have u : ∀ z, R x z ≠ 0 → z = three i j := by
    intro z g
    rcases stable p (support h g) with d|d|d
    · exact False.elim (g (d ▸ a))
    · exact False.elim (g (d ▸ b))
    exact d
  have w := congrArg (fun M : Mat (Three Z) => M x (flat i)) (collapse n.symm h).eq
  dsimp only at w
  rw [UnitaryAverage.row,fall p,e,Matrix.mul_apply,sum_eq_single_of_mem y (mem_univ y)] at w
  · apply r
    rw [relabel,fall (stable p (support h r)),if_pos rfl,mul_one] at w
    exact w.symm
  intro z _ m
  have t : R x z = 0 := Classical.byContradiction fun f => m ((u z f).trans (u y r).symm)
  rw [t,zero_mul]

end ClockNetwork.ThreeSymmetry
end

-- ClockThreeSymmetryDouble.lean
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.ThreeSymmetry
open Readout Resonance Offset Apparatus Grouped

open EnergyShell BinaryStates Selection
open BinarySign (op mat)
open scoped ComplexConjugate ComplexOrder MatrixOrder Kronecker
variable {Z : Type} [Fintype Z] {A B C U : Mat Z} {F : Z → ℝ} {a : ℂ}
open CycleProbe (Three turn cycle copies changeBasis)
open UnitaryAverage (BasisChange Actions Fixed relabel)
variable {D R : Mat (Three Z)} {x y : Three Z} {i j k l : Z}

theorem corner (h : Invariant R) (n : i ≠ j) (e : R (flat i) (flat i) = 0)
    (a : R (one i j) (one i j) = 0) (b : R (one i j) (two i j) = 0)
    (c : R (two i j) (one i j) = 0) (d : R (two i j) (two i j) = 0)
    (p : InBlock i j x) : EmptyRow R x := by
  have t := UnitaryAverage.adjoint (actions Z) h
  have g : R.conjTranspose (flat i) (flat i) = 0 := by simp [e]
  have u := fill t n g (x:=one i j) (Or.inl rfl) (by simp [a]) (by simp [c])
  have v := fill t n g (x:=two i j) (Or.inr (Or.inl rfl)) (by simp [b]) (by simp [d])
  apply fill h n e p
  · simpa using u x
  · simpa using v x

theorem double (h : Invariant R) (n : i ≠ j) (cover : ∀ k, k=i ∨ k=j)
    (e : R (flat i) (flat i) = 0)
    (a : R (one i j) (one i j) = 0) (b : R (one i j) (two i j) = 0)
    (c : R (two i j) (one i j) = 0) (d : R (two i j) (two i j) = 0) :
    R = 0 := by
  have o := alone h e
  have l := corner h n e a b c d (x:=one i j) (Or.inl rfl)
  have m := corner h n e a b c d (x:=two i j) (Or.inr (Or.inl rfl))
  have r := corner h n e a b c d (x:=three i j) (Or.inr (Or.inr rfl))
  have l' := send h l (Equiv.swap i j)
  have m' := send h m (Equiv.swap i j)
  have r' := send h r (Equiv.swap i j)
  have o' := send h o (Equiv.swap i j)
  simp only [map3,Prod.map,Equiv.swap_apply_left,Equiv.swap_apply_right,flat,one,two,three]
    at l m r o l' m' r' o'
  ext ⟨⟨s,t⟩,u⟩ y
  rcases cover s with rfl|rfl <;> rcases cover t with rfl|rfl <;>
    rcases cover u with rfl|rfl <;>
    first | exact l y | exact m y | exact r y | exact o y | exact l' y | exact m' y |
      exact r' y | exact o' y

end ClockNetwork.ThreeSymmetry
end

-- ClockThreeSymmetrySix.lean
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.ThreeSymmetry
open Readout Resonance Offset Apparatus Grouped

open EnergyShell BinaryStates Selection
open BinarySign (op mat)
open scoped ComplexConjugate ComplexOrder MatrixOrder Kronecker
variable {Z : Type} [Fintype Z] {A B C U : Mat Z} {F : Z → ℝ} {a : ℂ}
open CycleProbe (Three turn cycle copies changeBasis)
open UnitaryAverage (BasisChange Actions Fixed relabel)
variable {D R : Mat (Three Z)} {x y : Three Z} {i j k l : Z}

theorem small (h : Invariant R) (n : i ≠ j) (cover : ∀ k, k=i ∨ k=j) :
    Spanned R := by
  let b := R (one i j) (two i j)
  let c := R (two i j) (one i j)
  let a := R (one i j) (one i j) + R (two i j) (two i j) + b + c - R (flat i) (flat i)
  let v := R (one i j) (one i j) - a
  let w := R (two i j) (two i j) - a
  refine ⟨a,b,c,0,v,w,sub_eq_zero.mp ?_⟩
  apply double (subtract h (formed Z _ _ _ _ _ _)) n cover <;>
    simp [form,flat,v,w,a,b,c,one,two,turn,last,outer,relabel,
      CycleProbe.twice,CycleProbe.cycle,n,n.symm]
  ring

theorem tiny (R : Mat (Three Z)) [Subsingleton Z] : Spanned R := by
  cases isEmpty_or_nonempty Z with
  | inl e =>
    refine ⟨0,0,0,0,0,0,?_⟩
    ext x
    exact isEmptyElim x.2
  | inr e =>
    obtain ⟨i⟩ := e
    refine ⟨R (flat i) (flat i),0,0,0,0,0,?_⟩
    ext x y
    rw [Subsingleton.elim x (flat i),Subsingleton.elim y (flat i)]
    simp [form]

theorem six (h : Invariant R) : Spanned R := by
  cases subsingleton_or_nontrivial Z with
  | inl _ => exact tiny R
  | inr e =>
    obtain ⟨i,j,p⟩ := exists_pair_ne Z
    by_cases g : ∀ k, k=i ∨ k=j
    · exact small h p g
    push_neg at g
    obtain ⟨k,u,v⟩ := g
    exact large h p u.symm v.symm

end ClockNetwork.ThreeSymmetry
end
