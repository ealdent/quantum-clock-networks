import Direction.Symmetry

-- ClockCycleMaximumAverage.lean
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.CycleMaximum
open Readout Resonance Offset Apparatus Grouped

open Register (Operator)
open EnergyShell BinaryStates Selection
open BinarySign (op mat)
open scoped ComplexConjugate ComplexOrder MatrixOrder Kronecker
variable {Z : Type} [Fintype Z] {A B C U : Mat Z} {F : Z → ℝ} {a : ℂ}
open CycleProbe (Three turn cycle copies changeBasis)
open UnitaryAverage (BasisChange Actions Fixed relabel)
variable {D R : Mat (Three Z)} {x y : Three Z} {i j k l : Z}
open CycleProbe (Root omega sector)
open ThreeSymmetry (Invariant group parallel first last outer form)
open UnitaryAverage (mixes)
variable {V M L : Mat Z} {G : Set (Mat Z)} {T : Operator Z}
variable {b c u v w : ℂ}

def Valid (M : Mat Z) :=
  ∀ X : Mat Z, X.PosSemidef → (M * X).trace.re ∈ Set.Icc (0:ℝ) X.trace.re

theorem testValue (A B : Mat Z) : probability (op B) A = (A*B).trace.re := by
  change (mat (op B)*A).trace.re = _
  rw [BinarySign.matrix,Matrix.trace_mul_comm]

theorem lower (m : M ∈ mixes G (mat T)) (h : Effect T) (X : Mat Z)
    (p : X.PosSemidef) : 0 ≤ (M * X).trace.re := by
  have t : probability (op X) M = (M * X).trace.re := by
    change (mat (op X) * M).trace.re = _
    rw [BinarySign.matrix,Matrix.trace_mul_comm]
  rw [← t]
  apply UnitaryAverage.guarantee m
  intro U _
  have a := (Frozen.interval (p.conjTranspose_mul_mul_same U) h).1
  change 0 ≤ (mat (op X) * changeBasis U (mat T)).trace.re
  rw [BinarySign.matrix,changeBasis,← mul_assoc,← mul_assoc,Matrix.trace_mul_cycle,
    ← mul_assoc U.conjTranspose X,Matrix.trace_mul_comm]
  exact a

theorem allowed (g : Actions G) (m : M ∈ mixes G (mat T)) (h : Effect T) : Valid M := by
  intro X p
  refine ⟨lower m h X p,?_⟩
  have t : probability (op (-X)) M = -(M * X).trace.re := by
    change (mat (op (-X)) * M).trace.re = _
    rw [BinarySign.matrix,Matrix.trace_mul_comm,mul_neg,Matrix.trace_neg,Complex.neg_re]
  apply neg_le_neg_iff.mp
  rw [← t]
  apply UnitaryAverage.guarantee m
  intro U r
  have a := (Frozen.interval (p.conjTranspose_mul_mul_same U) h).2
  rw [Matrix.trace_mul_cycle,Matrix.mul_eq_one_comm.mp (g.preserves _ r),one_mul] at a
  change -_ ≤ (mat (op (-X)) * changeBasis U (mat T)).trace.re
  rw [BinarySign.matrix,neg_mul,Matrix.trace_neg,Complex.neg_re,neg_le_neg_iff,
    changeBasis,← mul_assoc,← mul_assoc,Matrix.trace_mul_cycle,← mul_assoc U.conjTranspose X,Matrix.trace_mul_comm]
  exact a

end ClockNetwork.CycleMaximum
end

-- ClockCycleMaximumReduce.lean
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.CycleMaximum
open Readout Resonance Offset Apparatus Grouped

open Register (Operator)
open EnergyShell BinaryStates Selection
open BinarySign (op mat)
open scoped ComplexConjugate ComplexOrder MatrixOrder Kronecker
variable {Z : Type} [Fintype Z] {A B C U : Mat Z} {F : Z → ℝ} {a : ℂ}
open CycleProbe (Three turn cycle copies changeBasis)
open UnitaryAverage (BasisChange Actions Fixed relabel)
variable {D R : Mat (Three Z)} {x y : Three Z} {i j k l : Z}
open CycleProbe (Root omega sector)
open ThreeSymmetry (Invariant group parallel first last outer form)
open UnitaryAverage (mixes)
variable {V M L : Mat Z} {G : Set (Mat Z)} {T : Operator Z}
variable {b c u v w : ℂ}

theorem exchange (A B U : Mat Z) :
    (changeBasis U A * B).trace = (A * changeBasis U.conjTranspose B).trace := by
  rw [changeBasis,changeBasis,Matrix.conjTranspose_conjTranspose,mul_assoc (U*A),
    mul_assoc U,Matrix.trace_mul_comm U]
  simp only [mul_assoc]

theorem dual (p : BasisChange U) : BasisChange U.conjTranspose := by
  rw [BasisChange,Matrix.conjTranspose_conjTranspose,Matrix.mul_eq_one_comm]
  exact p

omit [Fintype Z] in
theorem reverse (U : Mat Z) : (parallel U).conjTranspose = parallel U.conjTranspose := by
  simp only [parallel,copies,Matrix.conjTranspose_kronecker]

theorem reduce {T : Operator (Three Z)} (h : Effect T) (D : Mat (Three Z)) :
    ∃ R, Invariant R ∧ Valid R ∧
      ∃ U : Mat Z, BasisChange U ∧
        probability T (changeBasis (parallel U) D) ≤ (R*D).trace.re := by
  have p := ThreeSymmetry.actions Z
  obtain ⟨R,m,q⟩ := UnitaryAverage.exists_fixed p (mat T)
  obtain ⟨_,⟨U,r,rfl⟩,t⟩ := UnitaryAverage.actual m (ThreeSymmetry.compact Z) p (op D)
  refine ⟨R,q,allowed p m h,U.conjTranspose,dual r,?_⟩
  rw [testValue,testValue,exchange,reverse] at t
  exact t

theorem level (A : Mat Z) (x : Z) :
    (A * DateEdges.level x).trace = A x x := by
  simp [Matrix.trace,DateEdges.level,Matrix.mul_diagonal]

theorem diagonal (p : Valid M) (q : A.IsHermitian) (l : A*A=A) (x : Z) :
    ((A*M*A) x x).re ∈ Set.Icc (0:ℝ) (A x x).re := by
  have t := p _ ((DateEdges.state_level x).positive.mul_mul_conjTranspose_same A)
  rw [q.eq,Matrix.trace_mul_cycle A,l,level,← mul_assoc M,Matrix.trace_mul_cycle,
    ← mul_assoc,level] at t
  exact t

end ClockNetwork.CycleMaximum
end

-- ClockCycleMaximumFourier.lean
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.CycleMaximum
open Readout Resonance Offset Apparatus Grouped

open Register (Operator)
open EnergyShell BinaryStates Selection
open BinarySign (op mat)
open scoped ComplexConjugate ComplexOrder MatrixOrder Kronecker
variable {Z : Type} [Fintype Z] {A B C U : Mat Z} {F : Z → ℝ} {a : ℂ}
open CycleProbe (Three turn cycle copies changeBasis)
open UnitaryAverage (BasisChange Actions Fixed relabel)
variable {D R : Mat (Three Z)} {x y : Three Z} {i j k l : Z}
open CycleProbe (omega)
open CycleProbe renaming Root → IsRoot3, sector → channel3
open ThreeSymmetry (Invariant group parallel first last outer form)
open UnitaryAverage (mixes)
variable {V M L : Mat Z} {G : Set (Mat Z)} {T : Operator Z}
variable {b c u v w : ℂ}

def radial (Z : Type) [Fintype Z] (a b c : ℂ) :=
  a • (1 : Mat (Three Z)) + b • cycle Z + c • (cycle Z * cycle Z)

def response (a b c z : ℂ) := a + b * conj z + c * z

theorem combine : conj omega = -1 - omega := by
  apply Complex.ext <;>
    simp [CycleProbe.omega]
  ring

theorem complete (Z : Type) [Fintype Z] :
    channel3 Z 1 + channel3 Z omega + channel3 Z (conj omega) = 1 := by
  simp only [channel3,map_one,starRingEnd_self_apply]
  rw [combine]
  module

theorem acts {z : ℂ} (h : IsRoot3 z) (Z : Type) [Fintype Z] (a b c : ℂ) :
    radial Z a b c * channel3 Z z = response a b c z • channel3 Z z := by
  rw [radial,add_mul,add_mul,Matrix.smul_mul,Matrix.smul_mul,Matrix.smul_mul,one_mul,
    mul_assoc,CycleProbe.eigen Z h,Matrix.mul_smul,CycleProbe.eigen Z h,
    smul_smul (conj z),h.2,response]
  module

theorem polynomial (Z : Type) [Fintype Z] (a b c : ℂ) :
    radial Z a b c = response a b c 1 • channel3 Z 1 +
      response a b c omega • channel3 Z omega +
      response a b c (conj omega) • channel3 Z (conj omega) := by
  calc
    _ = radial Z a b c * (channel3 Z 1 + channel3 Z omega + channel3 Z (conj omega)) := by
      rw [complete,mul_one]
    _ = _ := by
      rw [mul_add,mul_add,acts CycleProbe.plain,acts CycleProbe.primitive,
        acts CycleProbe.other]

theorem right {z : ℂ} (h : IsRoot3 z) (Z : Type) [Fintype Z] :
    channel3 Z z * cycle Z = conj z • channel3 Z z := by
  rw [← CycleProbe.eigen Z h]
  simp only [channel3,Matrix.smul_mul,Matrix.mul_smul,mul_add,add_mul,mul_one,one_mul,
    mul_assoc]

end ClockNetwork.CycleMaximum
end

-- ClockCycleMaximumFlip.lean
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.CycleMaximum
open Readout Resonance Offset Apparatus Grouped

open Register (Operator)
open EnergyShell BinaryStates Selection
open BinarySign (op mat)
open scoped ComplexConjugate ComplexOrder MatrixOrder Kronecker
variable {Z : Type} [Fintype Z] {A B C U : Mat Z} {F : Z → ℝ} {a : ℂ}
open CycleProbe (Three turn cycle copies changeBasis)
open UnitaryAverage (BasisChange Actions Fixed relabel)
variable {D R : Mat (Three Z)} {x y : Three Z} {i j k l : Z}
open CycleProbe (omega)
open CycleProbe renaming Root → IsRoot3, sector → channel3
open ThreeSymmetry (Invariant group parallel first last outer form)
open UnitaryAverage (mixes)
variable {V M L : Mat Z} {G : Set (Mat Z)} {T : Operator Z}
variable {b c u v w : ℂ}

def flips (Z : Type) (u v w : ℂ) : Mat (Three Z) :=
  u • relabel first + v • relabel last + w • relabel outer

theorem split (Z : Type) [Fintype Z] (a b c u v w : ℂ) :
    form Z a b c u v w = radial Z a b c + flips Z u v w := by
  simp only [ThreeSymmetry.form,radial,flips,add_assoc]

theorem reverses (Z : Type) [Fintype Z] (u v w : ℂ) :
    cycle Z * flips Z u v w * cycle Z = flips Z u v w := by
  have h (f : Three Z → Three Z) (p : ∀ x, turn (f (turn x)) = f x) :
      cycle Z * relabel f * cycle Z = relabel f := by
    ext x y
    rw [mul_assoc,ThreeSymmetry.turn_matrix,UnitaryAverage.row,UnitaryAverage.row]
    by_cases d : f x = y <;> simp [relabel,p,d]
  rw [flips,mul_add,mul_add,add_mul,add_mul]
  simp only [Matrix.mul_smul,Matrix.smul_mul,h first (fun _ => rfl),
    h last (fun _ => rfl),h outer (fun _ => rfl)]

theorem no_block {z : ℂ} (h : IsRoot3 z) (p : z ≠ 1) (Z : Type) [Fintype Z] (u v w : ℂ) :
    channel3 Z z * flips Z u v w * channel3 Z z = 0 := by
  let M := channel3 Z z * flips Z u v w * channel3 Z z
  have e : M = z • M := by
    dsimp only [M]
    conv_lhs => lhs;rhs;rw [← reverses Z u v w]
    rw [mul_assoc (cycle Z),← mul_assoc,← mul_assoc, right h,
      mul_assoc _ (flips Z u v w) (cycle Z),mul_assoc,mul_assoc (flips Z u v w),CycleProbe.eigen Z h]
    simp only [Matrix.smul_mul,Matrix.mul_smul,smul_smul,h.2,mul_assoc]
  have m : (z-1) • M = 0 := by rw [sub_smul,one_smul,← e,sub_self]
  exact (smul_eq_zero.mp m).resolve_left (sub_ne_zero.mpr p)

theorem central (Z : Type) [Fintype Z] (u v w : ℂ) :
    channel3 Z 1 * flips Z u v w * channel3 Z 1 = flips Z u v w * channel3 Z 1 := by
  let N := flips Z u v w * channel3 Z 1
  have e : cycle Z * N = N := by
    dsimp only [N]
    conv_rhs => lhs;rw [← reverses Z u v w]
    rw [mul_assoc (cycle Z * _),CycleProbe.eigen Z CycleProbe.plain,map_one,one_smul,
      mul_assoc]
  change channel3 Z 1 * flips Z u v w * channel3 Z 1 = N
  rw [mul_assoc]
  change channel3 Z 1 * N = N
  rw [channel3,Matrix.smul_mul,add_mul,add_mul,one_mul,Matrix.smul_mul,Matrix.smul_mul,
    mul_assoc (cycle Z),e,e,map_one]
  module

end ClockNetwork.CycleMaximum
end

-- ClockCycleMaximumBounds.lean
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.CycleMaximum
open Readout Resonance Offset Apparatus Grouped

open Register (Operator)
open EnergyShell BinaryStates Selection
open BinarySign (op mat)
open scoped ComplexConjugate ComplexOrder MatrixOrder Kronecker
variable {Z : Type} [Fintype Z] {A B C U : Mat Z} {F : Z → ℝ} {a : ℂ}
open CycleProbe (Three turn cycle copies changeBasis)
open UnitaryAverage (BasisChange Actions Fixed relabel)
variable {D R : Mat (Three Z)} {x y : Three Z} {i j k l : Z}
open CycleProbe (omega)
open CycleProbe renaming Root → IsRoot3, sector → channel3
open ThreeSymmetry (Invariant group parallel first last outer form)
open UnitaryAverage (mixes)
variable {V M L : Mat Z} {G : Set (Mat Z)} {T : Operator Z}
variable {b c u v w : ℂ}

variable {z : ℂ}

theorem compress (r : IsRoot3 z) (Z : Type) [Fintype Z] (a b c u v w : ℂ) :
    channel3 Z z * ThreeSymmetry.form Z a b c u v w * channel3 Z z =
      response a b c z • channel3 Z z + channel3 Z z * flips Z u v w * channel3 Z z := by
  rw [split,mul_add,add_mul,mul_assoc _ (radial _ _ _ _),acts r,
    Matrix.mul_smul,CycleProbe.projects Z r]

theorem sparse (x : Three Z) (z : ℂ) (p : turn x ≠ x) :
    channel3 Z z x x = (3:ℂ)⁻¹ := by
  have q : turn (turn x) ≠ x := by
    intro e
    exact p (congrArg turn e).symm
  simp [channel3,CycleProbe.twice,CycleProbe.cycle,p,q]

theorem interval (r : IsRoot3 z) (g : Valid (ThreeSymmetry.form Z a b c u v w))
    (p : turn x ≠ x) (q : (channel3 Z z * flips Z u v w * channel3 Z z) x x = 0) :
    (response a b c z).re ∈ Set.Icc (0:ℝ) 1 := by
  have t := diagonal g (CycleProbe.symmetric Z z) (CycleProbe.projects Z r) x
  rw [compress r,Matrix.add_apply,q,add_zero,Matrix.smul_apply,smul_eq_mul,sparse x z p] at t
  norm_num [Complex.inv_re,Complex.inv_im,Complex.mul_re] at t
  constructor <;> linarith [t.1,t.2]

theorem nonreal (r : IsRoot3 z) (h : z ≠ 1)
    (g : Valid (ThreeSymmetry.form Z a b c u v w)) (n : i ≠ j) :
    (response a b c z).re ∈ Set.Icc (0:ℝ) 1 := by
  apply interval (x:=((i,i),j)) r g
  · simp [turn,n.symm]
  rw [no_block r h];rfl

theorem real (g : Valid (ThreeSymmetry.form Z a b c u v w)) (p : i ≠ j)
    (q : i ≠ k) (r : j ≠ k) : (response a b c 1).re ∈ Set.Icc (0:ℝ) 1 := by
  apply interval (x:=((i,j),k)) CycleProbe.plain g
  · simp [turn,q.symm]
  rw [central,flips,add_mul,add_mul,Matrix.smul_mul,Matrix.smul_mul,Matrix.smul_mul]
  simp only [Matrix.add_apply,Matrix.smul_apply,UnitaryAverage.row]
  simp [channel3,CycleProbe.twice,CycleProbe.cycle,ThreeSymmetry.first,
    ThreeSymmetry.last,ThreeSymmetry.outer,turn,p,q,r,p.symm,q.symm,r.symm]

end ClockNetwork.CycleMaximum
end

-- ClockCycleMaximumMatched.lean
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.CycleMaximum
open Readout Resonance Offset Apparatus Grouped

open Register (Operator)
open EnergyShell BinaryStates Selection
open BinarySign (op mat)
open scoped ComplexConjugate ComplexOrder MatrixOrder Kronecker
variable {Z : Type} [Fintype Z] {A B C U : Mat Z} {F : Z → ℝ} {a : ℂ}
open CycleProbe (Three turn cycle copies changeBasis)
open UnitaryAverage (BasisChange Actions Fixed relabel)
variable {D R : Mat (Three Z)} {x y : Three Z} {i j k l : Z}
open CycleProbe (omega)
open CycleProbe renaming Root → IsRoot3, sector → channel3
open ThreeSymmetry (Invariant group parallel first last outer form)
open UnitaryAverage (mixes)
variable {V M L : Mat Z} {G : Set (Mat Z)} {T : Operator Z}
variable {b c u v w : ℂ}

structure Matched (D : Mat (Three Z)) : Prop where
  herm : D.IsHermitian
  zero : D.trace = 0
  ab : (relabel first * D).trace = 0
  bc : (relabel last * D).trace = 0
  ac : (relabel outer * D).trace = 0

def gap (D : Mat (Three Z)) (z : ℂ) := (channel3 Z z * D).trace.re

theorem gaps (h : Matched D) :
    gap D 1 + gap D omega + gap D (conj omega) = 0 := by
  rw [gap,gap,gap,← Complex.add_re,← Complex.add_re,← Matrix.trace_add,← Matrix.trace_add,
    ← add_mul,← add_mul,complete,one_mul,h.zero,Complex.zero_re]

theorem no_third (n : ∀ i j k : Z, i=j ∨ i=k ∨ j=k) :
    (1 : Mat (Three Z)) + cycle Z + cycle Z * cycle Z =
      relabel first + relabel last + relabel outer := by
  ext ⟨⟨i,j⟩,k⟩ y
  rcases n i j k with rfl|rfl|rfl <;>
    simp only [Matrix.add_apply,Matrix.one_apply,CycleProbe.twice,CycleProbe.cycle,
      relabel,ThreeSymmetry.first,ThreeSymmetry.last,ThreeSymmetry.outer,turn] <;>
    split_ifs <;> norm_num

theorem need_three (h : Matched D) (p : gap D 1 ≠ 0) :
    ∃ i j k : Z, i ≠ j ∧ i ≠ k ∧ j ≠ k := by
  by_contra! e
  apply p
  have g : ∀ i j k : Z, i=j ∨ i=k ∨ j=k := by
    intro i j k
    by_cases u : i=j
    · exact Or.inl u
    by_cases v : i=k
    · exact Or.inr (Or.inl v)
    exact Or.inr (Or.inr (e i j k u v))
  rw [gap,channel3,map_one,one_smul,one_smul,no_third g,Matrix.smul_mul,Matrix.trace_smul,
    add_mul,add_mul,Matrix.trace_add,Matrix.trace_add,h.ab,h.bc,h.ac,add_zero,add_zero,
    smul_zero,Complex.zero_re]

theorem need_two (h : Matched D) {z : ℂ} (p : gap D z ≠ 0) : ∃ i j : Z, i ≠ j := by
  by_contra! e
  haveI : Subsingleton Z := ⟨e⟩
  have t : D = 0 := by
    ext x y
    have q : D.trace = D x x := Fintype.sum_subsingleton _ x
    rw [← Subsingleton.elim x y,← q,h.zero];rfl
  exact p (by simp [gap,t])

end ClockNetwork.CycleMaximum
end

-- ClockCycleMaximumPayoff.lean
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.CycleMaximum
open Readout Resonance Offset Apparatus Grouped

open Register (Operator)
open EnergyShell BinaryStates Selection
open BinarySign (op mat)
open scoped ComplexConjugate ComplexOrder MatrixOrder Kronecker
variable {Z : Type} [Fintype Z] {A B C U : Mat Z} {F : Z → ℝ} {a : ℂ}
open CycleProbe (Three turn cycle copies changeBasis)
open UnitaryAverage (BasisChange Actions Fixed relabel)
variable {D R : Mat (Three Z)} {x y : Three Z} {i j k l : Z}
open CycleProbe (omega)
open CycleProbe renaming Root → IsRoot3, sector → channel3
open ThreeSymmetry (Invariant group parallel first last outer form)
open UnitaryAverage (mixes)
variable {V M L : Mat Z} {G : Set (Mat Z)} {T : Operator Z}
variable {b c u v w : ℂ}

variable {z : ℂ}

theorem reality (h : Matched D) (z : ℂ) :
    (channel3 Z z * D).trace.im = 0 := by
  have e : conj (channel3 Z z * D).trace = (channel3 Z z * D).trace := by
    rw [← Complex.star_def,← Matrix.trace_conjTranspose,Matrix.conjTranspose_mul,h.herm.eq,
      (CycleProbe.symmetric Z z).eq,Matrix.trace_mul_comm]
  have p := congrArg Complex.im e
  rw [Complex.conj_im] at p
  linarith

theorem payoff (h : Matched D) (a b c u v w : ℂ) :
    (ThreeSymmetry.form Z a b c u v w * D).trace.re =
      (response a b c 1).re * gap D 1 +
      (response a b c omega).re * gap D omega +
      (response a b c (conj omega)).re * gap D (conj omega) := by
  rw [split,add_mul,Matrix.trace_add,polynomial,flips]
  simp only [add_mul,Matrix.smul_mul,Matrix.trace_add,Matrix.trace_smul,h.ab,h.bc,h.ac,
    add_zero,smul_eq_mul,Complex.add_re,Complex.mul_re,reality h,mul_zero,
    sub_zero,gap]

theorem limited (h : Matched D) (g : Valid (ThreeSymmetry.form Z a b c u v w))
    (r : IsRoot3 z) :
    (response a b c z).re * gap D z ≤ max (gap D z) 0 := by
  by_cases p : gap D z = 0
  · simp [p]
  have k : (response a b c z).re ∈ Set.Icc (0:ℝ) 1 := by
    by_cases e : z = 1
    · subst z
      obtain ⟨i,j,k,s,t,f⟩ := need_three h p
      exact real g s t f
    obtain ⟨i,j,s⟩ := need_two h p
    exact nonreal r e g s
  rcases le_total 0 (gap D z) with l|l
  · exact (mul_le_of_le_one_left l k.2).trans (le_max_left ..)
  exact (mul_nonpos_of_nonneg_of_nonpos k.1 l).trans (le_max_right ..)

def advantage (D : Mat (Three Z)) :=
  max (gap D 1) 0 + max (gap D omega) 0 + max (gap D (conj omega)) 0

theorem upper (h : Matched D) (r : Invariant R) (g : Valid R) :
    (R*D).trace.re ≤ advantage D := by
  obtain ⟨a,b,c,u,v,w,rfl⟩ := ThreeSymmetry.six r
  rw [payoff h]
  exact add_le_add (add_le_add (limited h g CycleProbe.plain)
    (limited h g CycleProbe.primitive)) (limited h g CycleProbe.other)

end ClockNetwork.CycleMaximum
end

-- ClockCycleMaximumChoice.lean
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.CycleMaximum
open Readout Resonance Offset Apparatus Grouped

open Register (Operator)
open EnergyShell BinaryStates Selection
open BinarySign (op mat)
open scoped ComplexConjugate ComplexOrder MatrixOrder Kronecker
variable {Z : Type} [Fintype Z] {A B C U : Mat Z} {F : Z → ℝ} {a : ℂ}
open CycleProbe (Three turn cycle copies changeBasis)
open UnitaryAverage (BasisChange Actions Fixed relabel)
variable {D R : Mat (Three Z)} {x y : Three Z} {i j k l : Z}
open CycleProbe (omega)
open CycleProbe renaming Root → IsRoot3, sector → channel3
open ThreeSymmetry (Invariant group parallel first last outer form)
open UnitaryAverage (mixes)
variable {V M L : Mat Z} {G : Set (Mat Z)} {T : Operator Z}
variable {b c u v w : ℂ}

variable {z : ℂ}

theorem three {x y z : ℝ} (e : x+y+z=0) :
    max x 0 + max y 0 + max z 0 = max |x| (max |y| |z|) := by
  rw [max_def x 0,max_def y 0,max_def z 0]
  split_ifs <;> apply le_antisymm <;>
    simp only [abs_eq_max_neg,max_le_iff,le_max_iff,or_assoc] <;>
    (repeat' first | apply And.intro | left; linarith | right | linarith)

theorem size (h : Matched D) :
    advantage D = max |gap D 1| (max |gap D omega| |gap D (conj omega)|) :=
  three (gaps h)

theorem choose (h : Matched D) : ∃ z, IsRoot3 z ∧ |gap D z| = advantage D := by
  rw [size h]
  rcases le_total (max |gap D omega| |gap D (conj omega)|) |gap D 1| with p|p
  · exact ⟨1,CycleProbe.plain,(max_eq_left p).symm⟩
  rw [max_eq_right p]
  rcases le_total |gap D (conj omega)| |gap D omega| with q|q
  · exact ⟨omega,CycleProbe.primitive,(max_eq_left q).symm⟩
  exact ⟨_,CycleProbe.other,(max_eq_right q).symm⟩

def chooseYes (D : Mat (Three Z)) (z : ℂ) :=
  if 0 ≤ gap D z then channel3 Z z else 1 - channel3 Z z

theorem sharp (D : Mat (Three Z)) (p : IsRoot3 z) : Storage.Sharp (op (chooseYes D z)) := by
  rw [chooseYes]
  split
  · exact CycleProbe.sharp Z p
  apply CycleProbe.projection (Matrix.isHermitian_one.sub (CycleProbe.symmetric Z z))
  rw [sub_mul,one_mul,mul_sub,mul_one,CycleProbe.projects Z p,sub_self,sub_zero]

theorem legal (D : Mat (Three Z)) (z : ℂ) (F : Z → ℝ) :
    Commute (Epoch.law (CycleProbe.total F)) (chooseYes D z) := by
  have t := CycleProbe.legal F z
  rw [CycleProbe.test,BinarySign.matrix] at t
  rw [chooseYes]
  split
  · exact t
  exact (Commute.one_right _).sub_right t

theorem invariant (D : Mat (Three Z)) (z : ℂ) : Invariant (chooseYes D z) := by
  intro M p
  have c := ThreeSymmetry.rotating Z M p
  have t : Commute M (channel3 Z z) :=
    (((Commute.one_right _).add_right (c.smul_right _)).add_right
      ((c.mul_right c).smul_right _)).smul_right _
  rw [chooseYes]
  split
  · exact t
  exact (Commute.one_right _).sub_right t

end ClockNetwork.CycleMaximum
end

-- ClockCycleMaximumOptimum.lean
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.CycleMaximum
open Readout Resonance Offset Apparatus Grouped

open Register (Operator)
open EnergyShell BinaryStates Selection
open BinarySign (op mat)
open scoped ComplexConjugate ComplexOrder MatrixOrder Kronecker
variable {Z : Type} [Fintype Z] {A B C U : Mat Z} {F : Z → ℝ} {a : ℂ}
open CycleProbe (Three turn cycle copies changeBasis)
open UnitaryAverage (BasisChange Actions Fixed relabel)
variable {D R : Mat (Three Z)} {x y : Three Z} {i j k l : Z}
open CycleProbe (omega)
open CycleProbe renaming Root → IsRoot3, sector → channel3
open ThreeSymmetry (Invariant group parallel first last outer form)
open UnitaryAverage (mixes)
variable {V M L : Mat Z} {G : Set (Mat Z)} {T : Operator Z}
variable {b c u v w : ℂ}

variable {z : ℂ}

theorem attains (h : Matched D) (z : ℂ) (p : BasisChange U) :
    probability (op (chooseYes D z)) (changeBasis (parallel U) D) = |gap D z| := by
  change (mat (op (chooseYes D z)) * _).trace.re = _
  rw [BinarySign.matrix,UnitaryAverage.unchanged (invariant D z) (ThreeSymmetry.actions Z)
    ⟨U,p,rfl⟩,chooseYes]
  split
  next e => exact (abs_of_nonneg e).symm
  next e =>
    rw [sub_mul,one_mul,Matrix.trace_sub,h.zero,zero_sub,Complex.neg_re,abs_of_neg (lt_of_not_ge e)]
    rfl

theorem adverse (h : Matched D) {T : Operator (Three Z)} (g : Effect T) :
    ∃ U : Mat Z, BasisChange U ∧
    probability T (changeBasis (parallel U) D) ≤ advantage D := by
  obtain ⟨R,q,v,U,p,t⟩ := reduce g D
  exact ⟨U,p,t.trans (upper h q v)⟩

def contest (T : Operator (Three Z)) (A B : Mat (Three Z)) (U : Mat Z) :=
  (probability T (changeBasis (parallel U) A) + 1 -
    probability T (changeBasis (parallel U) B))/2

theorem value (T : Operator (Three Z)) (A B : Mat (Three Z)) (U : Mat Z) :
    contest T A B U = (1 + probability T (changeBasis (parallel U) (A-B)))/2 := by
  rw [contest,UnitaryAverage.linear]
  ring

def Exact (A B : Mat (Three Z)) (s : ℝ) :=
  (∃ T, Storage.Sharp T ∧
    (∀ F, Commute (Epoch.law (CycleProbe.total F)) (mat T)) ∧
    ∀ U : Mat Z, BasisChange U → contest T A B U = s) ∧
  ∀ T, Effect T → ∃ U : Mat Z, BasisChange U ∧ contest T A B U ≤ s

theorem optimum (h : Matched (D-R)) :
    Exact D R ((1 + advantage (D-R))/2) := by
  obtain ⟨z,p,t⟩ := choose h
  refine ⟨⟨op (chooseYes (D-R) z),sharp _ p,?_,?_⟩,?_⟩
  · intro F
    rw [BinarySign.matrix]
    exact legal _ _ _
  · intro U u
    rw [value,attains h z u,t]
  intro T g
  obtain ⟨U,q,v⟩ := adverse h g
  exact ⟨U,q,by rw [value];linarith⟩

end ClockNetwork.CycleMaximum
end

-- ClockFrameOrderSwaps.lean
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.FrameOrder
open Readout Resonance Offset Apparatus Grouped

open Register (Operator)
open EnergyShell BinaryStates Selection
open BinarySign (op mat)
open scoped ComplexConjugate ComplexOrder MatrixOrder Kronecker
variable {Z : Type} [Fintype Z] {A B C U : Mat Z} {F : Z → ℝ} {a : ℂ}
open CycleProbe (Three turn cycle copies changeBasis)
open UnitaryAverage (BasisChange Actions Fixed relabel)
variable {D R : Mat (Three Z)} {x y : Three Z} {i j k l : Z}
open CycleProbe (omega)
open CycleProbe renaming Root → IsRoot3, sector → channel3
open ThreeSymmetry (Invariant group parallel first last outer form)
open UnitaryAverage (mixes)
variable {V M L : Mat Z} {G : Set (Mat Z)} {T : Operator Z}
variable {b c u v w : ℂ}
open CycleMaximum (Matched Exact gap advantage)
variable {H J K : Mat Z}

theorem ab (A B C : Mat Z) :
    (relabel first * copies A B C).trace = (B*A).trace * C.trace := by
  simp only [Matrix.trace,Matrix.diag_apply,Three,Fintype.sum_prod_type,UnitaryAverage.row,
    ThreeSymmetry.first,copies,Matrix.kroneckerMap_apply]
  simp only [Matrix.mul_apply,sum_mul]
  simp only [mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem bc (A B C : Mat Z) :
    (relabel last * copies A B C).trace = A.trace * (C*B).trace := by
  simp only [Matrix.trace,Matrix.diag_apply,Three,Fintype.sum_prod_type,UnitaryAverage.row,
    ThreeSymmetry.last,copies,Matrix.kroneckerMap_apply]
  simp only [Matrix.mul_apply,sum_mul]
  simp only [mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem ac (A B C : Mat Z) :
    (relabel outer * copies A B C).trace = B.trace * (C*A).trace := by
  simp only [Matrix.trace,Matrix.diag_apply,Three,Fintype.sum_prod_type,UnitaryAverage.row,
    ThreeSymmetry.outer,copies,Matrix.kroneckerMap_apply]
  simp only [Matrix.mul_apply,sum_mul]
  simp only [mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem matched (h : State A) (g : State B) (k : State C)
    (d : State H) (e : State J) (f : State K)
    (l : (A*B).trace = (H*J).trace) (m : (B*C).trace = (J*K).trace)
    (n : (A*C).trace = (H*K).trace) :
    Matched (copies A B C - copies H J K) := by
  have p := CycleProbe.state h g k
  have q := CycleProbe.state d e f
  refine ⟨p.positive.isHermitian.sub q.positive.isHermitian,?_,?_,?_,?_⟩
  · rw [Matrix.trace_sub,p.normalized,q.normalized,sub_self]
  · rw [mul_sub,Matrix.trace_sub,ab,ab,k.normalized,f.normalized,
      Matrix.trace_mul_comm B A,Matrix.trace_mul_comm J H,l,sub_self]
  · rw [mul_sub,Matrix.trace_sub,bc,bc,h.normalized,d.normalized,
      Matrix.trace_mul_comm C B,Matrix.trace_mul_comm K J,m,sub_self]
  · rw [mul_sub,Matrix.trace_sub,ac,ac,g.normalized,e.normalized,
      Matrix.trace_mul_comm C A,Matrix.trace_mul_comm K H,n,sub_self]

end ClockNetwork.FrameOrder
end

-- ClockFrameOrderMetric.lean
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.FrameOrder
open Readout Resonance Offset Apparatus Grouped

open Register (Operator)
open EnergyShell BinaryStates Selection
open BinarySign (op mat)
open scoped ComplexConjugate ComplexOrder MatrixOrder Kronecker
variable {Z : Type} [Fintype Z] {A B C U : Mat Z} {F : Z → ℝ} {a : ℂ}
open CycleProbe (Three turn cycle copies changeBasis)
open UnitaryAverage (BasisChange Actions Fixed relabel)
variable {D R : Mat (Three Z)} {x y : Three Z} {i j k l : Z}
open CycleProbe (omega)
open CycleProbe renaming Root → IsRoot3, sector → channel3
open ThreeSymmetry (Invariant group parallel first last outer form)
open UnitaryAverage (mixes)
variable {V M L : Mat Z} {G : Set (Mat Z)} {T : Operator Z}
variable {b c u v w : ℂ}
open CycleMaximum (Matched Exact gap advantage)
variable {H J K : Mat Z}

def distance (z : ℂ) :=
  max (2*|z.re|/3) ((|z.re| + Real.sqrt 3 * |z.im|)/3)

def value (z : ℂ) := (1 + distance z)/2

theorem planar (x y : ℝ) : max |(-x-y)/3| |(-x+y)/3| = (|x|+|y|)/3 := by
  rw [abs_div,abs_div,abs_of_pos (by norm_num : (0:ℝ)<3)]
  rw [max_eq_iff]
  rcases le_total 0 x with g|g <;> rcases le_total 0 y with k|k
  · rw [abs_of_nonneg g,abs_of_nonneg k,abs_of_nonpos (show -x-y ≤ 0 by linarith)]
    exact Or.inl ⟨by ring,by apply div_le_div_of_nonneg_right _ (by norm_num);rw [abs_le];constructor <;> linarith⟩
  · rw [abs_of_nonneg g,abs_of_nonpos k,abs_of_nonpos (show -x+y ≤ 0 by linarith)]
    exact Or.inr ⟨by ring,by apply div_le_div_of_nonneg_right _ (by norm_num);rw [abs_le];constructor <;> linarith⟩
  · rw [abs_of_nonpos g,abs_of_nonneg k,abs_of_nonneg (show 0 ≤ -x+y by linarith)]
    exact Or.inr ⟨by ring,by apply div_le_div_of_nonneg_right _ (by norm_num);rw [abs_le];constructor <;> linarith⟩
  rw [abs_of_nonpos g,abs_of_nonpos k,abs_of_nonneg (show 0 ≤ -x-y by linarith)]
  exact Or.inl ⟨by ring,by apply div_le_div_of_nonneg_right _ (by norm_num);rw [abs_le];constructor <;> linarith⟩

theorem change (h : State A) (g : State B) (k : State C)
    (d : State H) (e : State J) (f : State K) (z : ℂ) :
    gap (copies A B C - copies H J K) z =
      2*(z*(CycleProbe.phase A B C - CycleProbe.phase H J K)).re/3 := by
  have t (X Y W : Mat Z) :
      (channel3 Z z * copies X Y W).trace.re = CycleProbe.read z X Y W := by
    change _ = (mat (op (channel3 Z z)) * copies X Y W).trace.re
    rw [BinarySign.matrix]
  rw [CycleMaximum.gap,mul_sub,Matrix.trace_sub,Complex.sub_re,t,t,CycleProbe.chance h g k,
    CycleProbe.chance d e f,mul_sub,Complex.sub_re]
  ring

end ClockNetwork.FrameOrder
end

-- ClockFrameOrderProducts.lean
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.FrameOrder
open Readout Resonance Offset Apparatus Grouped

open Register (Operator)
open EnergyShell BinaryStates Selection
open BinarySign (op mat)
open scoped ComplexConjugate ComplexOrder MatrixOrder Kronecker
variable {Z : Type} [Fintype Z] {A B C U : Mat Z} {F : Z → ℝ} {a : ℂ}
open CycleProbe (Three turn cycle copies changeBasis)
open UnitaryAverage (BasisChange Actions Fixed relabel)
variable {D R : Mat (Three Z)} {x y : Three Z} {i j k l : Z}
open CycleProbe (omega)
open CycleProbe renaming Root → IsRoot3, sector → channel3
open ThreeSymmetry (Invariant group parallel first last outer form)
open UnitaryAverage (mixes)
variable {V M L : Mat Z} {G : Set (Mat Z)} {T : Operator Z}
variable {b c u v w : ℂ}
open CycleMaximum (Matched Exact gap advantage)
variable {H J K : Mat Z}

theorem geometry (z : ℂ) :
    max |2 * (1*z).re/3|
      (max |2 * (omega*z).re/3| |2 * (conj omega*z).re/3|) = distance z := by
  have t : 2 * (omega*z).re/3 = (-z.re - Real.sqrt 3*z.im)/3 := by
    rw [CycleProbe.omega,Complex.mul_re];dsimp;ring
  have q : 2 * (conj omega*z).re/3 = (-z.re + Real.sqrt 3*z.im)/3 := by
    rw [Complex.mul_re,Complex.conj_re,Complex.conj_im,CycleProbe.omega];dsimp;ring
  rw [t,q,planar,abs_mul (Real.sqrt 3),abs_of_nonneg (Real.sqrt_nonneg _),one_mul,
    abs_div,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),abs_of_pos (by norm_num : (0:ℝ)<3)]
  rfl

theorem products (h : State A) (g : State B) (k : State C)
    (d : State H) (e : State J) (f : State K)
    (l : (A*B).trace = (H*J).trace) (m : (B*C).trace = (J*K).trace)
    (n : (A*C).trace = (H*K).trace) :
    Exact (copies A B C) (copies H J K)
      (value (CycleProbe.phase A B C - CycleProbe.phase H J K)) := by
  have p := matched h g k d e f l m n
  have u := CycleMaximum.optimum p
  simp only [CycleMaximum.size p,change h g k d e f,geometry] at u
  exact u

theorem imaginary_axis (z : ℂ) :
    value (z - conj z) = 1/2 + |z.im|/Real.sqrt 3 := by
  have t : 0 < Real.sqrt 3 := by positivity
  rw [value,distance,Complex.sub_re,Complex.sub_im,Complex.conj_re,Complex.conj_im,
    sub_self,abs_zero,mul_zero,zero_div,zero_add,sub_neg_eq_add,← two_mul,abs_mul,
    abs_of_pos (by norm_num : (0:ℝ)<2),max_eq_right (by positivity)]
  field_simp
  linear_combination 2 * |z.im| * Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)

end ClockNetwork.FrameOrder
end

-- ClockSpreadPairRays.lean
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.SpreadPair
open Readout Resonance Register Offset Apparatus Grouped

open EnergyShell BinaryStates Selection
open CycleProbe (omega changeBasis)
open ExchangeRead (shifted)
open UnitaryAverage (BasisChange)

open scoped ComplexConjugate ComplexOrder MatrixOrder
variable {Z : Type} [Fintype Z] {A B C D X Y : Mat Z}
variable {i j k d n : ℕ} {a b c u v w : ℝ} {s t : ℝ}
variable {α β γ : ℕ → ℝ} {z : ℂ}

theorem trace_vectors (x y z : Z → ℂ) :
    (ray x * ray y * ray z).trace = dotProduct (star x) y *
      dotProduct (star y) z * dotProduct (star z) x := by
  rw [ray,ray,ray,Matrix.vecMulVec_mul_vecMulVec,Matrix.vecMulVec_mul_vecMulVec,
    Matrix.trace_vecMulVec,smul_dotProduct,dotProduct_smul,dotProduct_comm x,
    smul_eq_mul,smul_eq_mul]

end ClockNetwork.SpreadPair
end
