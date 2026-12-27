import Direction.Permutation

-- ClockUnitaryAverageNorm.lean
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.UnitaryAverage
open Readout Resonance Register Offset Apparatus Grouped

open EnergyShell BinaryStates Selection
open BinarySign (op mat)
open CycleProbe (changeBasis)
open scoped ComplexConjugate ComplexOrder MatrixOrder Matrix.Norms.Frobenius
variable {Z : Type} [Fintype Z] {A B C U : Mat Z} {G : Set (Mat Z)}

theorem trace_norm (A : Mat Z) : (A.conjTranspose*A).trace.re = ‖A‖^2 := by
  rw [Matrix.frobenius_norm_def,← Real.sqrt_eq_rpow,Real.sq_sqrt (by positivity)]
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,
    Complex.re_sum,Complex.star_def,Complex.conj_mul',← Complex.ofReal_pow,Complex.ofReal_re]
  rw [sum_comm];simp only [Real.rpow_two]

theorem iso (h : U.conjTranspose * U = 1) (A : Mat Z) : ‖changeBasis U A‖ = ‖A‖ := by
  have e : ‖changeBasis U A‖^2 = ‖A‖^2 := by
    rw [← trace_norm,← trace_norm,changeBasis,Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose]
    have c (M : Mat Z) : U.conjTranspose * (U * M) = M := by
      rw [← mul_assoc,h,one_mul]
    simp only [mul_assoc,c]
    rw [Matrix.trace_mul_comm,mul_assoc,mul_assoc,h,mul_one]
  nlinarith [norm_nonneg A,norm_nonneg (changeBasis U A)]

theorem strict (g : ‖B‖ = ‖A‖) (h : ‖A‖ ≤ ‖(1/2:ℝ) • A + (1/2:ℝ) • B‖) : A = B := by
  have a : ‖A‖^2 ≤ ‖(1/2:ℝ) • (A+B)‖^2 := by
    rw [smul_add]
    exact pow_le_pow_left₀ (norm_nonneg _) h 2
  have b : ‖A+B‖^2 + ‖A-B‖^2 = 2 * (‖A‖^2 + ‖B‖^2) := by
    simp only [← trace_norm,Matrix.conjTranspose_add,Matrix.conjTranspose_sub,
      add_mul,mul_add,sub_mul,mul_sub,Matrix.trace_add,Matrix.trace_sub,Complex.add_re,
      Complex.sub_re]
    ring
  rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)] at a
  exact sub_eq_zero.mp (norm_eq_zero.mp (by rw [g] at b;nlinarith [norm_nonneg (A-B)]))

end ClockNetwork.UnitaryAverage
end

-- ClockUnitaryAverageOrbit.lean
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.UnitaryAverage
open Readout Resonance Register Offset Apparatus Grouped

open EnergyShell BinaryStates Selection
open BinarySign (op mat)
open CycleProbe (changeBasis)
open scoped ComplexConjugate ComplexOrder MatrixOrder Matrix.Norms.Frobenius
variable {Z : Type} [Fintype Z] {A B C U : Mat Z} {G : Set (Mat Z)}

structure Actions (G : Set (Mat Z)) : Prop where
  id : 1 ∈ G
  mul : ∀ U ∈ G, ∀ V ∈ G, U * V ∈ G
  preserves : ∀ U ∈ G, U.conjTranspose * U = 1

def orbit (G : Set (Mat Z)) (A : Mat Z) := (fun U => changeBasis U A) '' G

def mixes (G : Set (Mat Z)) (A : Mat Z) := closure (convexHull ℝ (orbit G A))

theorem entry (g : Actions G) (A : Mat Z) : A ∈ mixes G A :=
  subset_closure (subset_convexHull ℝ _ ⟨1,g.id,by simp [changeBasis]⟩)

theorem compact (g : Actions G) (A : Mat Z) : IsCompact (mixes G A) := by
  apply (isCompact_closedBall (0 : Mat Z) ‖A‖).of_isClosed_subset isClosed_closure
  apply closure_minimal _ Metric.isClosed_closedBall
  apply convexHull_min _ (convex_closedBall _ _)
  rintro _ ⟨U,p,rfl⟩
  rw [Metric.mem_closedBall,dist_zero_right,iso (g.preserves U p)]

theorem convex (G : Set (Mat Z)) (A : Mat Z) : Convex ℝ (mixes G A) :=
  (convex_convexHull ℝ _).closure

def action (U : Mat Z) : Mat Z →ₗ[ℝ] Mat Z where
  toFun := changeBasis U
  map_add' A B := by rw [changeBasis,mul_add,add_mul];rfl
  map_smul' c A := by rw [changeBasis,Matrix.mul_smul,Matrix.smul_mul];rfl

theorem stays (g : Actions G) (p : U ∈ G) (a : B ∈ mixes G A) :
    changeBasis U B ∈ mixes G A := by
  have f : Continuous (action U) := (action U).continuous_of_finiteDimensional
  have h : (action U) '' orbit G A ⊆ orbit G A := by
    rintro _ ⟨_,⟨V,v,rfl⟩,rfl⟩
    refine ⟨U*V,g.mul _ p _ v,?_⟩
    change changeBasis (U*V) A = changeBasis U (changeBasis V A)
    simp only [changeBasis,Matrix.conjTranspose_mul,mul_assoc]
  apply closure_mono (convexHull_mono h)
  rw [← LinearMap.image_convexHull]
  exact image_closure_subset_closure_image f ⟨_,a,rfl⟩

end ClockNetwork.UnitaryAverage
end

-- ClockUnitaryAverageFixed.lean
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.UnitaryAverage
open Readout Resonance Register Offset Apparatus Grouped

open EnergyShell BinaryStates Selection
open BinarySign (op mat)
open CycleProbe (changeBasis)
open scoped ComplexConjugate ComplexOrder MatrixOrder Matrix.Norms.Frobenius
variable {Z : Type} [Fintype Z] {A B C U : Mat Z} {G : Set (Mat Z)}

def Fixed (G : Set (Mat Z)) (A : Mat Z) := ∀ U ∈ G, Commute U A

theorem exists_fixed (g : Actions G) (A : Mat Z) :
    ∃ B ∈ mixes G A, Fixed G B := by
  obtain ⟨B,b,m⟩ := (compact g A).exists_isMinOn ⟨A,entry g A⟩ continuous_norm.continuousOn
  refine ⟨B,b,fun U p => ?_⟩
  have q := stays g p b
  have d := (convex G A) b q (show 0 ≤ (1/2:ℝ) by norm_num)
    (show 0 ≤ (1/2:ℝ) by norm_num) (by norm_num)
  have t := strict (iso (g.preserves U p) B) (m d)
  change U * B = B * U
  conv_rhs => lhs;rw [t]
  rw [changeBasis,mul_assoc (U*B),g.preserves U p,mul_one]

theorem unchanged (q : Fixed G C) (g : Actions G) (p : U ∈ G) (A : Mat Z) :
    (C * changeBasis U A).trace = (C * A).trace := by
  rw [changeBasis,← mul_assoc,← mul_assoc,← (q U p).eq,mul_assoc U C,
    Matrix.trace_mul_cycle,g.preserves U p,one_mul]

theorem pairing (q : Fixed G C) (g : Actions G) (m : B ∈ mixes G A) :
    (C * B).trace = (C * A).trace := by
  let S := {D : Mat Z | (C * D).trace = (C * A).trace}
  have c : IsClosed S := isClosed_eq (continuous_const.mul continuous_id).matrix_trace
    continuous_const
  apply closure_minimal _ c m
  apply convexHull_min
  · rintro _ ⟨U,p,rfl⟩
    exact unchanged q g p A
  intro D d E e x y _ _ r
  change (C * D).trace = _ at d
  change (C * E).trace = _ at e
  change (C * _).trace = _
  rw [mul_add,Matrix.mul_smul,Matrix.mul_smul,Matrix.trace_add,Matrix.trace_smul,
    Matrix.trace_smul,d,e,← add_smul,r,one_smul]

end ClockNetwork.UnitaryAverage
end

-- ClockUnitaryAverageRisk.lean
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.UnitaryAverage
open Readout Resonance Register Offset Apparatus Grouped

open EnergyShell BinaryStates Selection
open BinarySign (op mat)
open CycleProbe (changeBasis)
open scoped ComplexConjugate ComplexOrder MatrixOrder Matrix.Norms.Frobenius
variable {Z : Type} [Fintype Z] {A B C U : Mat Z} {G : Set (Mat Z)}

theorem guarantee (m : B ∈ mixes G A) (T : Operator Z) {c : ℝ}
    (h : ∀ U ∈ G, c ≤ probability T (changeBasis U A)) : c ≤ probability T B := by
  let S := {D : Mat Z | c ≤ probability T D}
  have a : Continuous (fun D : Mat Z => probability T D) :=
    Complex.continuous_re.comp
      (((continuous_const (y:=mat T)).mul continuous_id).matrix_trace)
  have b : IsClosed S := isClosed_le continuous_const a
  apply closure_minimal _ b m
  apply convexHull_min
  · rintro _ ⟨U,p,rfl⟩
    exact h U p
  intro D d E e x y i j r
  have k := add_le_add (mul_le_mul_of_nonneg_left (show c ≤ probability T D from d) i)
    (mul_le_mul_of_nonneg_left (show c ≤ probability T E from e) j)
  rw [← add_mul,r,one_mul] at k
  change c ≤ probability T _
  rwa [probability,mul_add,Matrix.mul_smul,Matrix.mul_smul,Matrix.trace_add,
    Matrix.trace_smul,Matrix.trace_smul,Complex.add_re,Complex.real_smul,Complex.real_smul,
    Complex.re_ofReal_mul,Complex.re_ofReal_mul]

theorem adjoint (g : Actions G) (q : Fixed G C) : Fixed G C.conjTranspose := by
  intro U p
  have a := congrArg Matrix.conjTranspose (q U p).eq
  rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_mul] at a
  have k := Matrix.mul_eq_one_comm.mp (g.preserves U p)
  have b := congrArg (fun M => U * M * U) a
  dsimp only at b
  rw [mul_assoc U (C.conjTranspose*U.conjTranspose),mul_assoc C.conjTranspose,
    g.preserves U p,mul_one,← mul_assoc U U.conjTranspose,k,one_mul] at b
  exact b

end ClockNetwork.UnitaryAverage
end

-- ClockUnitaryAverageActions.lean
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.UnitaryAverage
open Readout Resonance Register Offset Apparatus Grouped

open EnergyShell BinaryStates Selection
open BinarySign (op mat)
open CycleProbe (changeBasis)
open scoped ComplexConjugate ComplexOrder MatrixOrder Matrix.Norms.Frobenius
variable {Z : Type} [Fintype Z] {A B C U : Mat Z} {G : Set (Mat Z)}
open scoped Kronecker
variable {Y : Type} [Fintype Y]

def BasisChange (U : Mat Z) := U.conjTranspose * U = 1

theorem identity (Z : Type) [Fintype Z] : BasisChange (1 : Mat Z) := by
  simp [BasisChange]

theorem compose (h : BasisChange U) (g : BasisChange A) : BasisChange (U*A) := by
  rw [BasisChange,Matrix.conjTranspose_mul,← mul_assoc,mul_assoc _ U.conjTranspose,
    show U.conjTranspose*U = 1 from h,mul_one]
  exact g

def eye (Z : Type) [Fintype Z] : Mat Z := 1

theorem both (Z Y : Type) [Fintype Z] [Fintype Y] :
    eye (Z × Y) = eye Z ⊗ₖ eye Y := by
  have e {W : Type} [Fintype W] (i j : W) :
      eye W i j = if i = j then 1 else 0 := Matrix.one_apply ..
  ext ⟨i,j⟩ ⟨k,l⟩
  by_cases a : i=k <;> by_cases b : j=l <;>
    simp [e,Matrix.kroneckerMap_apply,a,b]

theorem tensor (h : BasisChange U) {D : Mat Y} (g : BasisChange D) :
    BasisChange (U ⊗ₖ D) := by
  unfold BasisChange at *
  rw [Matrix.conjTranspose_kronecker,← Matrix.mul_kronecker_mul,h,g]
  exact (both Z Y).symm

theorem tensor_change (U A : Mat Z) (V D : Mat Y) :
    changeBasis (U ⊗ₖ V) (A ⊗ₖ D) = changeBasis U A ⊗ₖ changeBasis V D := by
  simp only [changeBasis,Matrix.conjTranspose_kronecker,Matrix.mul_kronecker_mul]

theorem phase (i : Z) : BasisChange (Matrix.diagonal (ExchangeRead.spot i)) := by
  rw [BasisChange,Matrix.diagonal_conjTranspose,Matrix.diagonal_mul_diagonal,
    ← Matrix.diagonal_one]
  congr 1
  funext j
  simpa only [Pi.star_apply,Complex.star_def,mul_comm] using
    (unit_cancel (ExchangeRead.unit_spot i) j)

end ClockNetwork.UnitaryAverage
end

-- ClockUnitaryAverageAttainment.lean
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.UnitaryAverage
open Readout Resonance Register Offset Apparatus Grouped

open EnergyShell BinaryStates Selection
open BinarySign (op mat)
open CycleProbe (changeBasis)
open scoped ComplexConjugate ComplexOrder MatrixOrder Matrix.Norms.Frobenius
variable {Z : Type} [Fintype Z] {A B C U : Mat Z} {G : Set (Mat Z)}
open scoped Kronecker
variable {Y : Type} [Fintype Y]

theorem bases (Z : Type) [Fintype Z] : IsCompact {U : Mat Z | BasisChange U} := by
  have e : IsClosed {U : Mat Z | BasisChange U} :=
    isClosed_eq ((continuous_id.matrix_conjTranspose).mul continuous_id) continuous_const
  apply (isCompact_closedBall (0 : Mat Z) ‖(1:Mat Z)‖).of_isClosed_subset e
  intro U h
  have q : ‖U‖^2 = ‖(1:Mat Z)‖^2 := by
    rw [← trace_norm,← trace_norm,show U.conjTranspose*U = 1 from h,
      Matrix.conjTranspose_one,one_mul]
  rw [Metric.mem_closedBall,dist_zero_right]
  nlinarith [norm_nonneg (1:Mat Z)]

omit [Fintype Z] [Fintype Y] in
theorem kron {X : Type} [TopologicalSpace X] {f : X → Mat Z} {g : X → Mat Y}
    (a : Continuous f) (b : Continuous g) :
    Continuous (fun x => f x ⊗ₖ g x) :=
  continuous_matrix fun i j => (a.matrix_elem i.1 j.1).mul (b.matrix_elem i.2 j.2)

theorem actual (m : B ∈ mixes G A) (k : IsCompact G) (h : Actions G) (T : Operator Z) :
    ∃ U ∈ G, probability T (changeBasis U A) ≤ probability T B := by
  have c : Continuous (fun U => probability T (changeBasis U A)) :=
    Complex.continuous_re.comp (((continuous_const (y:=mat T)).mul
      ((continuous_id.mul continuous_const).mul continuous_id.matrix_conjTranspose)).matrix_trace)
  obtain ⟨U,p,t⟩ := k.exists_isMinOn ⟨1,h.id⟩ c.continuousOn
  exact ⟨U,p,guarantee m T fun _ v => t v⟩

end ClockNetwork.UnitaryAverage
end

-- ClockUnitaryAveragePermutation.lean
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.UnitaryAverage
open Readout Resonance Register Offset Apparatus Grouped

open EnergyShell BinaryStates Selection
open BinarySign (op mat)
open CycleProbe (changeBasis)
open scoped ComplexConjugate ComplexOrder MatrixOrder Matrix.Norms.Frobenius
variable {Z : Type} [Fintype Z] {A B C U : Mat Z} {G : Set (Mat Z)}
open scoped Kronecker
variable {Y : Type} [Fintype Y]

def relabel (f : Z → Z) : Mat Z := fun x y => if f x = y then 1 else 0

theorem row (f : Z → Z) (A : Mat Z) (x y : Z) :
    (relabel f * A) x y = A (f x) y := by
  simp [Matrix.mul_apply,relabel]

theorem column {f : Z → Z} (p : Function.Injective f) (A : Mat Z) (x y : Z) :
    (A * relabel f) x (f y) = A x y := by
  simp [Matrix.mul_apply,relabel,p.eq_iff]

theorem permutation {f : Z → Z} (p : Function.Injective f) : BasisChange (relabel f) := by
  rw [BasisChange,Matrix.mul_eq_one_comm]
  ext x y
  rw [row,Matrix.conjTranspose_apply]
  simp [relabel,p.eq_iff,Matrix.one_apply,eq_comm]

theorem equivariant {f : Z → Z} (p : Function.Injective f) (h : Commute (relabel f) A)
    (x y : Z) : A (f x) (f y) = A x y := by
  rw [← row f A x (f y),h.eq,column p]

omit [Fintype Z] [Fintype Y] in
theorem together (f : Z → Z) (g : Y → Y) :
    relabel (Prod.map f g) = relabel f ⊗ₖ relabel g := by
  ext ⟨i,j⟩ ⟨k,l⟩
  by_cases a : f i=k <;> by_cases b : g j=l <;>
    simp [relabel,Prod.map,a,b]

theorem diagonal [DecidableEq Z] {d : Z → ℂ} {x y : Z}
    (h : Commute (Matrix.diagonal d) A) (g : A x y ≠ 0) : d x = d y := by
  have t := congrArg (fun R : Mat Z => R x y) h.eq
  dsimp only at t
  rw [Matrix.diagonal_mul,Matrix.mul_diagonal,mul_comm (A x y)] at t
  exact mul_right_cancel₀ g t

end ClockNetwork.UnitaryAverage
end

-- ClockUnitaryAveragePair.lean
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.UnitaryAverage
open Readout Resonance Register Offset Apparatus Grouped

open EnergyShell BinaryStates Selection
open BinarySign (op mat)
open CycleProbe (changeBasis)
open scoped ComplexConjugate ComplexOrder MatrixOrder Matrix.Norms.Frobenius
variable {Z : Type} [Fintype Z] {A B C U : Mat Z} {G : Set (Mat Z)}
open scoped Kronecker
variable {Y : Type} [Fintype Y]

theorem linear (T : Operator Z) (U A B : Mat Z) :
    probability T (changeBasis U (A-B)) =
      probability T (changeBasis U A) - probability T (changeBasis U B) := by
  rw [changeBasis,mul_sub,sub_mul,probability,mul_sub,Matrix.trace_sub,Complex.sub_re]
  rfl

def blind (Z : Type) [Fintype Z] := op (0 : Mat Z)

theorem baseline (Z : Type) [Fintype Z] :
    Storage.Sharp (blind Z) ∧ ∀ H : Mat Z, Commute H (mat (blind Z)) := by
  refine ⟨CycleProbe.projection Matrix.isHermitian_zero (zero_mul _),fun H => ?_⟩
  rw [blind,BinarySign.matrix]
  exact Commute.zero_right _

end ClockNetwork.UnitaryAverage
end
