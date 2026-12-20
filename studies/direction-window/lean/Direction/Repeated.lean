import Direction.Minimum

-- ClockRepeatDateIdentity.lean

/-!
A finite group identity sufficient for a sharp measurement of the sign with one duplicate input. Use the regular convolution of two signed permutation functions.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.RepeatDate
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
variable {c : ℝ} {h d : Equiv.Perm I → ℂ}

def conv (h d : Equiv.Perm I → ℂ) (k : Equiv.Perm I) := ∑ p, h p * d (p⁻¹*k)

structure Rule (h d : Equiv.Perm I → ℂ) : Prop where
  real : ∀ p, conj (h p) = h p
  even : ∀ p, conj (d p) = d p
  odd : ∀ p, h p⁻¹ = -h p
  square : conv h h = d
  cube : ∀ p, conv d h p = -32*h p
  size : weight h = 8
  cost : weight d = 256

def Pattern (F G : I → X → ℂ) (h : Equiv.Perm I → ℂ) (c : ℝ) :=
  ∀ p, input F G p = (2*Complex.I*(c:ℂ))*h p

theorem squares (a : Rule h d) : ∑ p, h p * h p = 8 := by
  have e := dot_self h
  rw [a.size] at e
  simpa only [dot,a.real,Complex.ofReal_ofNat] using e

theorem transport (σ : MulAut (Equiv.Perm I)) (h d : Equiv.Perm I → ℂ) :
    conv (h ∘ σ) (d ∘ σ) = conv h d ∘ σ := by
  funext p
  rw [Function.comp_apply,conv,conv,← Equiv.sum_comp σ.toEquiv
    (fun q => h q * d (q⁻¹ * σ p))]
  refine sum_congr rfl fun q _ => ?_
  simp only [Function.comp_apply,map_mul,map_inv]
  rfl

theorem Rule.relabel (a : Rule h d) (σ : MulAut (Equiv.Perm I)) :
    Rule (h ∘ σ) (d ∘ σ) := by
  refine ⟨fun p => a.real _,fun p => a.even _,fun p => ?_,?_,fun p => ?_,?_,?_⟩
  · simp only [Function.comp_apply,map_inv,a.odd]
  · rw [transport,a.square]
  · rw [transport,Function.comp_apply,Function.comp_apply,a.cube]
  · exact (Equiv.sum_comp σ.toEquiv (fun p => Complex.normSq (h p))).trans a.size
  exact (Equiv.sum_comp σ.toEquiv (fun p => Complex.normSq (d p))).trans a.cost

theorem Pattern.relabel {σ : Equiv.Perm I} (a : Pattern (F ∘ σ) (G ∘ σ) h c) :
    Pattern F G (h ∘ (MulAut.conj σ).symm) c := by
  intro p
  obtain ⟨k,rfl⟩ := (MulAut.conj σ).surjective p
  rw [Function.comp_apply,MulEquiv.symm_apply_apply,loops,SparseCycle.change,SparseCycle.change]
  exact (loops k _ _).symm.trans (a k)

end ClockNetwork.RepeatDate
end

-- ClockRepeatDateTranslate.lean

/-!
The cubic identity reproduces the input vector by convolution with the square. Use a coherent sum of permuted test kets to transfer this constraint to the output.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.RepeatDate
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
variable {c : ℝ} {h d : Equiv.Perm I → ℂ}

def probe (d : Equiv.Perm I → ℂ) (r : (I → X) → ℂ) :=
  (∑ p, d p • permute p⁻¹ r) + (32:ℂ) • r

omit [Fintype X] in
theorem distribute (d : Equiv.Perm I → ℂ) (r : (I → X) → ℂ) (p : Equiv.Perm I) :
    permute p (probe d r) =
    (∑ q, d q • permute (q⁻¹*p) r) + (32:ℂ) • permute p r := by
  funext k
  simp only [probe,permute,Pi.add_apply,Finset.sum_apply,Pi.smul_apply]
  rfl

theorem pairing (a : Rule h d) (r s u v : (I → X) → ℂ) (k : Equiv.Perm I) :
    transform (probe d r) (probe d s) u v k =
    conv d (transform r s u v) k + 32*transform r s u v k := by
  simp only [transform,distribute,LateSign.dot_plus,dot_sum_left,dot_scale_l,
    map_ofNat,a.even,conv,mul_sub,sum_sub_distrib]
  ring

theorem relation (a : Rule h d) (b : Pattern F G h c) (o : Observable R) :
    conv d (output F G R) 1 = -32*output F G R 1 := by
  have n (k : Equiv.Perm I) :
      conv d (input F G) k = (2*Complex.I*(c:ℂ)) * conv d h k := by
    rw [conv,conv,mul_sum]
    exact sum_congr rfl fun p _ => by rw [b];ring
  have y := SparseCycle.vanish (r:=probe d (tensor F)) (s:=probe d (tensor G))
    (u:=tensor F) (v:=tensor G) o (fun k => by
      rw [pairing a,← PortAverage.input,n,b,a.cube]
      ring)
  rw [pairing a,← PortAverage.output] at y
  exact (eq_neg_of_add_eq_zero_left y).trans (by ring)

end ClockNetwork.RepeatDate
end

-- ClockRepeatDateAdverse.lean

/-!
The signed coefficient vector has squared norm 32 times the squared imaginary triangle. Cauchy–Schwarz against its reproducing vector yields the exact upper constant.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.RepeatDate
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
variable {c : ℝ} {h d : Equiv.Perm I → ℂ}

def reverse (I : Type) : Equiv.Perm (Equiv.Perm I) := ⟨Inv.inv,Inv.inv,inv_inv,inv_inv⟩

theorem bound (a : Rule h d) (y : Equiv.Perm I → ℂ) :
    Complex.normSq (conv d y 1) ≤ 256 * weight y := by
  have e : conv d y 1 = dot d (y ∘ reverse I) := by
    simp only [conv,dot,a.even,mul_one]
    rfl
  have f : weight (y ∘ reverse I) = weight y :=
    Equiv.sum_comp (reverse I) (fun p => Complex.normSq (y p))
  rw [e,← f,← a.cost]
  exact Readout.cauchy d _

theorem mass (a : Rule h d) (b : Pattern F G h c) :
    weight (input F G) = 32*c^2 := by
  rw [show input F G = fun p => 2*Complex.I*(c:ℂ)*h p from funext b,weight_scale,a.size]
  simp only [map_mul,Complex.normSq_I,Complex.normSq_ofReal]
  norm_num
  ring

def price (c : ℝ) := 1/2 + Real.sqrt 2 * |c|/2

theorem upper (a : Rule h d) (b : Pattern F G h c) (f : Normal F) (g : Normal G) (m : Effect T) :
    ∃ U, BasisChange U ∧ RayFrame.chance T F G U ≤ price c := by
  obtain ⟨R,U,o,k,y⟩ := adverse f g m
  have z : weight (output F G R) ≤ weight (input F G) := contraction o _ _ _ _
  rw [mass a b] at z
  have r := (bound a (output F G R)).trans (mul_le_mul_of_nonneg_left z (by norm_num))
  rw [relation a b o,map_mul,Complex.normSq_neg] at r
  have u : Complex.normSq 32 = 1024 := by norm_num
  rw [u,Complex.normSq_apply] at r
  have e : (output F G R 1).re ≤ 2 * Real.sqrt 2 * |c| := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,mul_pow,sq_abs,Real.sq_sqrt (by norm_num)]
    nlinarith [sq_nonneg (output F G R 1).im]
  exact ⟨U,k,y.trans (by unfold price;linarith)⟩

end ClockNetwork.RepeatDate
end

-- ClockRepeatDateAlgebra.lean

/-!
Represent convolution by linear combinations of tensor permutations. The signed sum is skew-Hermitian, satisfies a cubic, and commutes with the sum of any common one-port energy.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.RepeatDate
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
variable {c : ℝ} {h d : Equiv.Perm I → ℂ}

def action (X : Type) (h : Equiv.Perm I → ℂ) := ∑ p, h p • shuffle X p

theorem compose (X : Type) [Fintype X] (p q : Equiv.Perm I) :
    shuffle X p * shuffle X q = shuffle X (p*q) := by
  ext x y
  rw [RayFrame.shuffle,UnitaryAverage.row]
  rfl

theorem inverse (X : Type) [Fintype X] (p : Equiv.Perm I) :
    (shuffle X p)ᴴ = shuffle X p⁻¹ := by
  have a : (shuffle X p)ᴴ * shuffle X p = 1 := moves X p
  have b : shuffle X p * shuffle X p⁻¹ = 1 := by
    rw [compose,mul_inv_cancel]
    ext x y
    rw [RayFrame.shuffle,UnitaryAverage.relabel,Matrix.one_apply]
    rfl
  exact left_inv_eq_right_inv a b

theorem multiply (X : Type) [Fintype X] (h d : Equiv.Perm I → ℂ) :
    action X h * action X d = action X (conv h d) := by
  rw [action,action,action,sum_mul]
  simp only [conv,sum_smul,mul_sum,Matrix.smul_mul,Matrix.mul_smul,
    smul_smul,compose]
  rw [sum_comm (f:=fun q p => (h p * d (p⁻¹*q)) • shuffle X q)]
  refine sum_congr rfl fun p _ => ?_
  refine Fintype.sum_equiv (Equiv.mulLeft p) _ _ fun q => ?_
  simp only [Equiv.coe_mulLeft,inv_mul_cancel_left]
  rw [mul_comm (d q)]

theorem skew (a : Rule h d) (X : Type) [Fintype X] :
    (action X h)ᴴ = -action X h := by
  rw [action,Matrix.conjTranspose_sum,← sum_neg_distrib]
  refine Fintype.sum_equiv (reverse I) _ _ fun p => ?_
  change _ = -(h p⁻¹ • shuffle X p⁻¹)
  rw [Matrix.conjTranspose_smul,Complex.star_def,a.real,inverse,a.odd,neg_smul,neg_neg]

theorem cubic (a : Rule h d) (X : Type) [Fintype X] :
    action X h * action X h * action X h = (-32:ℂ) • action X h := by
  rw [multiply,a.square,multiply,action,action,smul_sum]
  exact sum_congr rfl fun p _ => by rw [a.cube,smul_smul]

theorem conserved (h : Equiv.Perm I → ℂ) (A : X → ℝ) :
    Commute (Epoch.law (energy I A)) (action X h) :=
  Commute.sum_right _ _ _ fun p _ =>
    (Epoch.diagonal_law (RayFrame.fixed A p)).smul_right _

end ClockNetwork.RepeatDate
end

-- ClockRepeatDateProjection.lean

/-!
The positive spectral projection of the normalized signed sum is a fixed conserving detector. The normalization is forced by the cubic.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.RepeatDate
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
variable {c : ℝ} {h d : Equiv.Perm I → ℂ}

def scale : ℂ := -Complex.I * (Real.sqrt 2 : ℂ) / 8
def signed (X : Type) (h : Equiv.Perm I → ℂ) := scale • action X h
def positive (A : Mat X) := (2:ℂ)⁻¹ • (A*A+A)
def test (X : Type) [Fintype X] (h : Equiv.Perm I → ℂ) := op (positive (signed X h))

theorem normalization : scale * scale = -1/32 := by
  have l : (Real.sqrt 2 : ℂ)^2 = 2 := by
    rw [← Complex.ofReal_pow,Real.sq_sqrt (by norm_num)]
    norm_num
  rw [scale]
  linear_combination (Real.sqrt 2 : ℂ)^2 / 64 * Complex.I_sq - 1/64 * l

theorem symmetric (a : Rule h d) (X : Type) [Fintype X] : (signed X h).IsHermitian := by
  have y : conj scale = -scale := by
    simp only [RepeatDate.scale,map_div₀,map_mul,map_neg,Complex.conj_I,
      Complex.conj_ofReal,map_ofNat]
    ring
  rw [Matrix.IsHermitian,signed,Matrix.conjTranspose_smul,Complex.star_def,y,skew a,
    neg_smul,smul_neg,neg_neg]

theorem square (a : Rule h d) (X : Type) [Fintype X] :
    signed X h * signed X h = (-1/32:ℂ) • action X d := by
  rw [signed,Matrix.smul_mul,Matrix.mul_smul,smul_smul,normalization,multiply,a.square]

theorem order (a : Rule h d) (X : Type) [Fintype X] :
    signed X h * signed X h * signed X h = signed X h := by
  rw [square a,← a.square,← multiply,signed,Matrix.smul_mul,Matrix.mul_smul,
    cubic a,smul_smul,smul_smul]
  congr 1
  ring

theorem projection (e : A.IsHermitian) (p : A*A*A=A) :
    Storage.Sharp (op (positive A)) := by
  apply CycleProbe.projection
  · simp only [Matrix.IsHermitian,positive,Matrix.conjTranspose_smul,
      Matrix.conjTranspose_add,Matrix.conjTranspose_mul,e.eq,Complex.star_def,
      map_inv₀,map_ofNat]
  rw [positive,Matrix.smul_mul,Matrix.mul_smul,add_mul,mul_add,mul_add,← mul_assoc,p,
    ← mul_assoc,p]
  module

theorem allowed (a : Rule h d) (X : Type) [Fintype X] : Fits (test X h) := by
  refine ⟨Storage.yes_effect (projection (symmetric a X) (order a X)),fun A => ?_⟩
  have b := (conserved h A).smul_right scale
  rw [test,BinarySign.matrix]
  exact ((b.mul_right b).add_right b).smul_right _

end ClockNetwork.RepeatDate
end

-- ClockRepeatDatePayoff.lean

/-!
For either orientation the fixed projection responds linearly to the signed triangle. Relabel the two outcomes according to the known calibration.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.RepeatDate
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
variable {c : ℝ} {h d : Equiv.Perm I → ℂ}

def level (h : Equiv.Perm I → ℂ) (F : I → X → ℂ) := ∑ p, h p * loopValue p F

theorem total (a : Rule h d) : ∑ p, d p * h p = 0 := by
  have u : h 1 = 0 := by
    have e := a.odd 1
    rw [inv_one] at e
    linear_combination e / 2
  have v := a.cube 1
  simp only [conv,mul_one,a.odd,mul_neg,sum_neg_distrib,u,mul_zero,neg_eq_zero] at v
  exact v

theorem gap (b : Pattern F G h c) (m : Equiv.Perm I → ℂ) :
    level m F - level m G = (2*Complex.I*(c:ℂ)) * ∑ p, m p * h p := by
  rw [level,level,← sum_sub_distrib,mul_sum]
  refine sum_congr rfl fun p _ => ?_
  rw [← mul_sub,← loops,b]
  ring

theorem expectation (F : I → X → ℂ) (h : Equiv.Perm I → ℂ) (u : BasisChange U) :
    dot (tensor (fun i => U *ᵥ F i)) (action X h *ᵥ tensor (fun i => U *ᵥ F i)) =
    level h F := by
  simp only [action,Matrix.sum_mulVec,dot_sum_r,Matrix.smul_mulVec,dot_scale_r,RayFrame.overlap,
    invariant u,level]

theorem value (a : Rule h d) (F : I → X → ℂ) (u : BasisChange U) :
    RayFrame.read (test X h) (view F U) =
      ((2:ℂ)⁻¹ * (-1/32 * level d F + scale * level h F)).re := by
  rw [RayFrame.read,RayFrame.combine,prob_ray]
  change (dot _ (positive (signed X h) *ᵥ tensor (fun i => U *ᵥ F i))).re = _
  rw [positive,square a,signed,Matrix.smul_mulVec,Matrix.add_mulVec,Matrix.smul_mulVec,
    Matrix.smul_mulVec,dot_scale_r,dot_add_r,dot_scale_r,dot_scale_r,expectation F d u,
    expectation F h u]

theorem constant (a : Rule h d) (b : Pattern F G h c) (u : BasisChange U) :
    RayFrame.chance (test X h) F G U = 1/2 + (Real.sqrt 2*c)/2 := by
  have w : (2:ℂ)⁻¹ * (-1/32 * level d F + scale * level h F) -
      2⁻¹ * (-1/32 * level d G + scale * level h G) = ((Real.sqrt 2*c:ℝ):ℂ) := by
    have r := gap b h
    have s := gap b d
    rw [squares a] at r
    rw [total a,mul_zero] at s
    rw [RepeatDate.scale,Complex.ofReal_mul]
    linear_combination (-Complex.I * (Real.sqrt 2 : ℂ) / 16) * r - s / 64 -
      (Real.sqrt 2 : ℂ) * (c:ℂ) * Complex.I_sq
  have y := congrArg Complex.re w
  rw [Complex.sub_re,Complex.ofReal_re] at y
  rw [RayFrame.chance,RayFrame.rate,value a F u,value a G u]
  linarith

theorem optimum (a : Rule h d) (b : Pattern F G h c) (f : Normal F) (g : Normal G) :
    SparseCycle.Best F G (price c) := by
  refine ⟨?_,fun M m => upper a b f g m⟩
  rw [price,← abs_of_nonneg (Real.sqrt_nonneg 2),← abs_mul]
  exact SparseCycle.orient f g (allowed a X) (fun _ => constant a b)

end ClockNetwork.RepeatDate
end

-- ClockRepeatDateCounting.lean

/-!
Count permutations by the images of two specified positions. Every ordered pair of distinct images occurs twice.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.RepeatDate
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open UnitaryAverage (BasisChange)
open PortAverage (input)
open scoped ComplexConjugate Matrix
variable {X Y : Type} [Fintype X] [Fintype Y] {U : Mat X} {x : X → ℂ}
variable {F G : Fin 4 → X → ℂ} {p q σ : Equiv.Perm (Fin 4)}
variable {f g : ℕ → X → ℂ} {d t n i j k l s : ℕ}
local instance (priority := 2000) : DecidableEq (Fin 4) :=
  fun i j => Classical.propDecidable (i=j)

abbrev Port := Fin 4
abbrev Perm := Equiv.Perm Port

def pairs {K : Type} [AddCommMonoid K] (v : Port → Port → K) :=
  ∑ i, ∑ j, if i.val=j.val then 0 else v i j

theorem place (i j : Port) (h : i ≠ j) : ∃ p : Perm, p 2=i ∧ p 3=j := by
  let a := Equiv.swap 2 i
  have u : a 2 = i := Equiv.swap_apply_left _ _
  have b : a 2 ≠ a 3 := a.injective.ne (by change (2:Fin 4) ≠ 3; omega)
  have c : a 2 ≠ j := by rwa [u]
  exact ⟨Equiv.swap (a 3) j * a,(Equiv.swap_apply_of_ne_of_ne b c).trans u,
    Equiv.swap_apply_left _ _⟩

theorem reindex (p : Perm) (v : Port → Port → ℂ) :
    pairs (fun i j => v (p i) (p j)) = pairs v := by
  rw [pairs,pairs,← Equiv.sum_comp p (fun i => ∑ j, if i.val=j.val then 0 else v i j)]
  refine sum_congr rfl fun i _ => ?_
  rw [← Equiv.sum_comp p (fun j => if (p i).val=j.val then 0 else v (p i) j)]
  simp only [Fin.val_inj,p.injective.eq_iff]

theorem count (v : Port → Port → ℂ) : ∑ p : Perm, v (p 2) (p 3) = 2*pairs v := by
  let w := ∑ p : Perm, v (p 2) (p 3)
  have b (i j : Port) (h : i ≠ j) : (∑ p : Perm, v (p i) (p j)) = w := by
    obtain ⟨q,u,g⟩ := place i j h
    exact (Fintype.sum_equiv (Equiv.mulRight q) _ (fun p => v (p 2) (p 3))
      (fun p => by change _ = v (p (q 2)) (p (q 3)); rw [u,g]))
  have a : (∑ p : Perm, pairs (fun i j => v (p i) (p j))) = 12*w := by
    unfold pairs
    rw [sum_comm]
    have z (i : Port) : (∑ p : Perm, ∑ j : Port, if i.val=j.val then (0:ℂ) else v (p i) (p j)) =
        ∑ j : Port, if i.val=j.val then 0 else w := by
      rw [sum_comm]
      refine sum_congr rfl fun j _ => ?_
      split
      next _ => exact sum_const_zero
      next e => simpa only [if_neg e] using b i j (fun x => e (congrArg Fin.val x))
    simp only [z]
    norm_num [Fin.sum_univ_four,show (2:Fin 4) ≠ 0 by omega, show (3:Fin 4) ≠ 0 by omega]
    ring
  simp only [reindex,sum_const,card_univ,Fintype.card_perm,Fintype.card_fin,nsmul_eq_mul] at a
  norm_num [Nat.factorial] at a
  change w = _
  linear_combination -a/12

end ClockNetwork.RepeatDate
end

-- ClockRepeatDateTable.lean

/-!
Compute the two convolutions and squared norms by a table of twelve ordered pairs.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.RepeatDate
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open UnitaryAverage (BasisChange)
open PortAverage (input)
open scoped ComplexConjugate Matrix
variable {X Y : Type} [Fintype X] [Fintype Y] {U : Mat X} {x : X → ℂ}
variable {F G : Fin 4 → X → ℂ} {p q σ : Equiv.Perm (Fin 4)}
variable {f g : ℕ → X → ℂ} {d t n i j k l s : ℕ}
local instance (priority := 2000) : DecidableEq (Fin 4) :=
  fun i j => Classical.propDecidable (i=j)

def hit (a b : Port) : ℤ := if a.val=b.val then 1 else 0

def edge (a b : Port) := hit b 2 - hit a 3

def row (a b : Port) := 4 - 2*hit b 2 - 2*hit a 3 - 6*hit a 2 - 6*hit b 3

def link (i j a b : Port) := hit b i - hit a j

set_option maxHeartbeats 800000 in
theorem table : ∀ a b : Port, a.val ≠ b.val →
    2*pairs (fun i j => edge i j * link i j a b) = row a b ∧
    2*pairs (fun i j => row i j * link i j a b) = -32*edge a b := by
  simp only [pairs,Fin.sum_univ_four]
  decide

theorem norms : 2*pairs (fun i j => edge i j * edge i j) = 8 ∧
    2*pairs (fun i j => row i j * row i j) = 256 := by
  simp only [pairs,Fin.sum_univ_four]
  decide

theorem sum_int (v : Port → Port → ℤ) :
    ∑ p : Perm, (v (p 2) (p 3) : ℂ) = ((2 * pairs v : ℤ) : ℂ) := by
  rw [count (fun a b => (v a b : ℂ))]
  simp [pairs,Int.cast_sum,apply_ite ((↑) : ℤ → ℂ)]

end ClockNetwork.RepeatDate
end

-- ClockRepeatDateCertificate.lean

/-!
The signed pair of edges satisfies the real skew cubic certificate. The proof uses only counted sums of integers.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.RepeatDate
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open UnitaryAverage (BasisChange)
open PortAverage (input)
open scoped ComplexConjugate Matrix
variable {X Y : Type} [Fintype X] [Fintype Y] {U : Mat X} {x : X → ℂ}
variable {F G : Fin 4 → X → ℂ} {p q σ : Equiv.Perm (Fin 4)}
variable {f g : ℕ → X → ℂ} {d t n i j k l s : ℕ}
local instance (priority := 2000) : DecidableEq (Fin 4) :=
  fun i j => Classical.propDecidable (i=j)

def arrows (p : Perm) : ℂ := (edge (p 2) (p 3) : ℂ)

def second (p : Perm) : ℂ := (row (p 2) (p 3) : ℂ)

theorem arrows_link (p q : Perm) :
    arrows (p⁻¹ * q) = (link (p 2) (p 3) (q 2) (q 3) : ℂ) := by
  unfold arrows edge link hit
  simp only [Equiv.Perm.mul_apply,Fin.val_inj,show ∀ i j, p⁻¹ i = j ↔ i = p j from
    fun i j => p.symm_apply_eq]

theorem weight_int (v : Port → Port → ℤ) :
    weight (fun p : Perm => (v (p 2) (p 3) : ℂ)) =
    ((2*pairs (fun i j => v i j * v i j) : ℤ) : ℝ) := by
  apply Complex.ofReal_injective
  rw [← dot_self,Complex.ofReal_intCast,← sum_int]
  simp only [dot,map_intCast,Int.cast_mul]

theorem certificate : Rule arrows second := by
  refine ⟨fun _ => map_intCast _ _,fun _ => map_intCast _ _,fun p => ?_,?_,fun p => ?_,?_,?_⟩
  · have e := arrows_link p 1
    rw [mul_one] at e
    rw [e,arrows]
    simp only [link,edge,hit,Equiv.Perm.one_apply,eq_comm (a:=(2:Port).val),
      eq_comm (a:=(3:Port).val),Int.cast_sub]
    ring
  · funext p
    have g := (table (p 2) (p 3) (fun e => (by change (2:Fin 4) ≠ 3; omega : (2:Port) ≠ 3)
      (p.injective (Fin.val_inj.mp e)))).1
    simp only [conv,arrows_link]
    simp only [arrows,← Int.cast_mul,second]
    exact (sum_int (fun i j => edge i j * link i j (p 2) (p 3))).trans
      (congrArg (fun x : ℤ => (x : ℂ)) g)
  · have g := (table (p 2) (p 3) (fun e => (by change (2:Fin 4) ≠ 3; omega : (2:Port) ≠ 3)
      (p.injective (Fin.val_inj.mp e)))).2
    simp only [conv,arrows_link,second,← Int.cast_mul]
    rw [sum_int (fun i j => row i j * link i j (p 2) (p 3)),g,arrows]
    norm_num
  · unfold arrows
    rw [weight_int edge,norms.1]
    norm_num
  unfold second
  rw [weight_int row,norms.2]
  norm_num

end ClockNetwork.RepeatDate
end

-- ClockRepeatDateImage.lean

/-!
Identify the two equal ports. Only twelve image lists of the multiset with multiplicities 2, 1, 1 remain.
-/
noncomputable section
open Finset

namespace ClockNetwork.RepeatDate
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open UnitaryAverage (BasisChange)
open PortAverage (input)
open scoped ComplexConjugate Matrix
variable {X Y : Type} [Fintype X] [Fintype Y] {U : Mat X} {x : X → ℂ}
variable {F G : Fin 4 → X → ℂ} {p q σ : Equiv.Perm (Fin 4)}
variable {f g : ℕ → X → ℂ} {d t n i j k l s : ℕ}

def mark (i : Port) : Port := if i.val=1 then 0 else i

omit [Fintype X] in
theorem duplicate (h : F 0 = F 1) (i : Port) : F i = F (mark i) := by
  unfold mark
  split
  next e =>
    rw [show i=1 from Fin.val_inj.mp e,h]
  rfl

theorem reduced : ∀ i j : Port, edge i j = edge (mark i) (mark j) := by
  decide

set_option synthInstance.maxSize 16384 in
theorem lists : ∀ a b c d : Fin 4,
    a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
    (mark a=0 ∧ mark b=0 ∧ mark c=2 ∧ mark d=3) ∨
    (mark a=0 ∧ mark b=0 ∧ mark c=3 ∧ mark d=2) ∨
    (mark a=0 ∧ mark b=2 ∧ mark c=0 ∧ mark d=3) ∨
    (mark a=0 ∧ mark b=2 ∧ mark c=3 ∧ mark d=0) ∨
    (mark a=0 ∧ mark b=3 ∧ mark c=0 ∧ mark d=2) ∨
    (mark a=0 ∧ mark b=3 ∧ mark c=2 ∧ mark d=0) ∨
    (mark a=2 ∧ mark b=0 ∧ mark c=0 ∧ mark d=3) ∨
    (mark a=2 ∧ mark b=0 ∧ mark c=3 ∧ mark d=0) ∨
    (mark a=2 ∧ mark b=3 ∧ mark c=0 ∧ mark d=0) ∨
    (mark a=3 ∧ mark b=0 ∧ mark c=0 ∧ mark d=2) ∨
    (mark a=3 ∧ mark b=0 ∧ mark c=2 ∧ mark d=0) ∨
    (mark a=3 ∧ mark b=2 ∧ mark c=0 ∧ mark d=0) := by
  decide

theorem difference (z : ℂ) : 2*Complex.I*(z.im:ℂ) = z - conj z := by
  apply Complex.ext <;> simp
  ring

end ClockNetwork.RepeatDate
end

-- ClockRepeatDateOverlap.lean

/-!
For a list A, A, B, C every imaginary permutation moment is the same triangle with a sign, or zero.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.RepeatDate
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open UnitaryAverage (BasisChange)
open PortAverage (input)
open scoped ComplexConjugate Matrix
variable {X Y : Type} [Fintype X] [Fintype Y] {U : Mat X} {x : X → ℂ}
variable {F G : Fin 4 → X → ℂ} {p q σ : Equiv.Perm (Fin 4)}
variable {f g : ℕ → X → ℂ} {d t n i j k l s : ℕ}
local instance (priority := 2000) : DecidableEq (Fin 4) :=
  fun i j => Classical.propDecidable (i=j)

def oriented (F : Fin 4 → X → ℂ) :=
  dot (F 0) (F 2) * dot (F 2) (F 3) * dot (F 3) (F 0)

set_option maxHeartbeats 1600000 in
theorem overlap (k : Mirror F G) (u : Normal F) (e : F 0=F 1) :
    Pattern F G arrows (oriented F).im := by
  intro p
  have y := lists (p 0) (p 1) (p 2) (p 3) (p.injective.ne (by omega))
    (p.injective.ne (by omega)) (p.injective.ne (by omega)) (p.injective.ne (by omega))
    (p.injective.ne (by omega)) (p.injective.ne (by omega))
  rw [PortAverage.loops,reflected k,difference,arrows,reduced,loopValue,Fin.prod_univ_four,
    duplicate e (p 0),duplicate e (p 1),duplicate e (p 2),duplicate e (p 3),← e]
  rcases y with ⟨a,b,c,d⟩|⟨a,b,c,d⟩|⟨a,b,c,d⟩|⟨a,b,c,d⟩|
    ⟨a,b,c,d⟩|⟨a,b,c,d⟩|⟨a,b,c,d⟩|⟨a,b,c,d⟩|
    ⟨a,b,c,d⟩|⟨a,b,c,d⟩|⟨a,b,c,d⟩|⟨a,b,c,d⟩
  all_goals
    rw [a,b,c,d]
    simp only [oriented,map_mul,dual,u _]
    norm_num [edge,hit]
    <;> ring

theorem relabel (k : Mirror F G) (u : Normal F) (v : Normal G) (e : F (σ 0)=F (σ 1)) :
    SparseCycle.Best F G (price (oriented (F ∘ σ)).im) := by
  have m : Mirror (F ∘ σ) (G ∘ σ) := fun i j => k _ _
  exact optimum (certificate.relabel (MulAut.conj σ).symm)
    (overlap m (fun _ => u _) e).relabel u v

end ClockNetwork.RepeatDate
end

-- ClockRepeatDateCopies.lean

/-!
The exact two-copy, one-copy, one-copy score depends only on the original three rays. It is unchanged by embeddings and permutations of the input ports.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.RepeatDate
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open UnitaryAverage (BasisChange)
open PortAverage (input)
open scoped ComplexConjugate Matrix
variable {X Y : Type} [Fintype X] [Fintype Y] {U : Mat X} {x : X → ℂ}
variable {F G : Fin 4 → X → ℂ} {p q σ : Equiv.Perm (Fin 4)}
variable {f g : ℕ → X → ℂ} {d t n i j k l s : ℕ}
open SignWindow (Orbit)
open LastWindow (Witness Delayed)
open FourDates (Covers center radius)
open DateLimit (Achieves Ceiling)
open UnitaryClock (Model total)
open ShellSign (Allowed outcome dates)
local instance (priority := 2000) (m : ℕ) : DecidableEq (Fin m) :=
  fun i j => Classical.propDecidable (i=j)
variable {r : Fin 4 → ℕ} {m : ℕ} {C : Model U}

theorem value_copies (k : Mirror F G) (u : Normal F) (v : Normal G) (h : F (σ 0)=F (σ 1)) :
    FourDates.Value F G (price (oriented (F ∘ σ)).im) := by
  intro Y _ E e
  have a : ShellSign.record E F (σ 0) = ShellSign.record E F (σ 1) := by
    unfold ShellSign.record
    rw [h]
  have b := relabel (FourDates.mirrored e k) (ShellSign.normal e u) (ShellSign.normal e v) a
  simp only [oriented,Function.comp_apply,ShellSign.record,ShellSign.inner e] at b
  exact b

theorem choose (h : ¬ Function.Injective r) : ∃ σ : Perm, r (σ 0)=r (σ 1) := by
  unfold Function.Injective at h
  push Not at h
  obtain ⟨i,j,c,e⟩ := h
  let a := Equiv.swap 0 i
  have u : a 0=i := Equiv.swap_apply_left _ _
  have v : a 0 ≠ a 1 := a.injective.ne (by omega)
  have w : a 0 ≠ j := by rwa [u]
  refine ⟨Equiv.swap (a 1) j * a,?_⟩
  exact (congrArg r ((Equiv.swap_apply_of_ne_of_ne v w).trans u)).trans
    (c.trans (congrArg r (Equiv.swap_apply_left (a 1) j)).symm)

theorem covers (a : r (σ 0)=r (σ 1)) :
    LastSignal.Covers s t (r (σ 0)) (r (σ 2)) (r (σ 3)) ↔ Covers r s t := by
  have b (j : ℕ) : j ∈ Set.range r ↔ r (σ 0)=j ∨ r (σ 2)=j ∨ r (σ 3)=j := by
    constructor
    · rintro ⟨i,rfl⟩
      obtain ⟨k,rfl⟩ := σ.surjective i
      fin_cases k
      exacts [Or.inl rfl,Or.inl a,Or.inr (Or.inl rfl),Or.inr (Or.inr rfl)]
    rintro (e|e|e) <;> exact ⟨_,e⟩
  simp only [FourDates.Covers,b,LastSignal.Covers]

theorem raw (u : Orbit f) (v : Orbit g) (k : Mirror f g)
    (a : r (σ 0)=r (σ 1)) :
    FourDates.Value (f ∘ r) (g ∘ r)
      (1/2 + Real.sqrt 2 * LastSignal.signal f (r (σ 0)) (r (σ 2)) (r (σ 3))/2) :=
  value_copies (σ:=σ) (F:=f ∘ r) (G:=g ∘ r) (fun _ _ => k _ _)
    (fun _ => u.normal _) (fun _ => v.normal _) (congrArg f a)

end ClockNetwork.RepeatDate
end

-- ClockRepeatDateCalendar.lean

/-!
With four ports supplied independently at freely chosen dates, there is a unique maximizing multiset up to the choice of which central date to repeat.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.RepeatDate
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open UnitaryAverage (BasisChange)
open PortAverage (input)
open scoped ComplexConjugate Matrix
variable {X Y : Type} [Fintype X] [Fintype Y] {U : Mat X} {x : X → ℂ}
variable {F G : Fin 4 → X → ℂ} {p q σ : Equiv.Perm (Fin 4)}
variable {f g : ℕ → X → ℂ} {d t n i j k l s : ℕ}
open SignWindow (Orbit)
open LastWindow (Witness Delayed)
open FourDates (Covers center radius)
open DateLimit (Achieves Ceiling)
open UnitaryClock (Model total)
open ShellSign (Allowed outcome dates)
local instance (priority := 2000) (m : ℕ) : DecidableEq (Fin m) :=
  fun i j => Classical.propDecidable (i=j)
variable {r : Fin 4 → ℕ} {m : ℕ} {C : Model U}

def high (f : ℕ → X → ℂ) (t : ℕ) := 1/2 + radius f t / Real.sqrt 2

def repeats (r : Fin 4 → ℕ) (s t : ℕ) := ¬ Function.Injective r ∧ Covers r s t

def forecast (f : ℕ → X → ℂ) (r : Fin 4 → ℕ) (s t : ℕ) :=
  if Function.Injective r then FourDates.prediction f r s t else
  if Covers r s t then high f t else 1/2

theorem normalize (x : ℝ) : Real.sqrt 2*x/2 = x / Real.sqrt 2 := by
  apply (eq_div_iff (by positivity : Real.sqrt 2 ≠ 0)).mpr
  linear_combination x/2 * Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)

theorem neutral (q : Witness f t) : 1/2 < center f t :=
  lt_add_of_pos_right _ (div_pos (abs_pos.mpr q.2) (by positivity))

theorem better (q : Witness f t) : center f t < high f t :=
  add_lt_add_left (div_lt_div_of_pos_left (abs_pos.mpr q.2)
    (by positivity : 0 < Real.sqrt 2) (Real.sqrt_lt_sqrt (by norm_num) (by norm_num : (2:ℝ)<3))) _

theorem repeated (u : Orbit f) (v : Orbit g) (k : Mirror f g) (q : Witness f t)
    (p : 0 < t) (h : ∀ i, r i ∈ Set.Icc s (s+2*t)) (y : ¬ Function.Injective r) :
    FourDates.Value (f ∘ r) (g ∘ r) (if Covers r s t then high f t else 1/2) := by
  obtain ⟨σ,a⟩ := choose y
  have w := raw u v k a
  rw [LastSignal.placement u q.1 p (h _) (h _) (h _),covers a,normalize] at w
  split
  next b => rw [if_pos b] at w; exact w
  next b => rw [if_neg b,zero_div,add_zero] at w; exact w

theorem schedules (u : Orbit f) (v : Orbit g) (k : Mirror f g)
    (p : 0 < t) (d₀ : Fintype.card X ≤ t+1) (q : Delayed f g t)
    (h : ∀ i, r i ∈ Set.Icc s (s+2*t)) :
    let w := forecast f r s t
    FourDates.Value (f ∘ r) (g ∘ r) w ∧ w ≤ high f t ∧
      (w = high f t ↔ repeats r s t) ∧ (center f t < w ↔ repeats r s t) := by
  have a := (LastWindow.classification u v k d₀ p).mp q
  dsimp only [forecast,repeats]
  by_cases b : Function.Injective r
  · have l := FourDates.all u v k p d₀ q (r:=r) (s:=s) ⟨b,h⟩
    have e := l.2.1.trans_lt (better a)
    rw [if_pos b]
    exact ⟨l.1,e.le,iff_of_false e.ne (fun y => y.1 b),
      iff_of_false (not_lt.mpr l.2.1) (fun y => y.1 b)⟩
  rw [if_neg b,and_iff_right b]
  refine ⟨repeated u v k a p h b,?_⟩
  split
  next c => exact ⟨le_rfl,iff_of_true rfl c,iff_of_true (better a) c⟩
  next c =>
    have x := (neutral a).trans (better a)
    exact ⟨x.le,iff_of_false x.ne c,iff_of_false (neutral a).not_gt c⟩

end ClockNetwork.RepeatDate
end

-- ClockRepeatDatePhysical.lean

/-!
Every four-input schedule has an exact minimax prediction for the logical clock and for independent stationary pairs with an unknown common origin.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.RepeatDate
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open UnitaryAverage (BasisChange)
open PortAverage (input)
open scoped ComplexConjugate Matrix
variable {X Y : Type} [Fintype X] [Fintype Y] {U : Mat X} {x : X → ℂ}
variable {F G : Fin 4 → X → ℂ} {p q σ : Equiv.Perm (Fin 4)}
variable {f g : ℕ → X → ℂ} {d t n i j k l s : ℕ}
open SignWindow (Orbit)
open LastWindow (Witness Delayed)
open FourDates (Covers center radius)
open DateLimit (Achieves Ceiling)
open UnitaryClock (Model total)
open ShellSign (Allowed outcome dates)
local instance (priority := 2000) (m : ℕ) : DecidableEq (Fin m) :=
  fun i j => Classical.propDecidable (i=j)
variable {r : Fin 4 → ℕ} {m : ℕ} {C : Model U}

theorem logical (u : BasisChange U) (e : dot x x=1)
    (d₀ : Fintype.card X=d) (p : 2 ≤ d)
    (q : ∀ m, SignWindow.Direction U x m ↔ 2*d-1 ≤ m)
    (h : ∀ i, r i ∈ Set.Icc s (s+2*(d-1))) :
    let f := SignWindow.run U x
    let g := SignWindow.run Uᴴ x
    let w := forecast f r s (d-1)
    FourDates.Value (f ∘ r) (g ∘ r) w ∧ w ≤ high f (d-1) ∧
      (w = high f (d-1) ↔ repeats r s (d-1)) ∧
      (center f (d-1) < w ↔ repeats r s (d-1)) := by
  have b := SignWindow.clock u e
  have a := SignWindow.opposite u e
  have l := (LastWindow.cutoff b a (t:=d-1)).mpr (by rw [show 2*(d-1)+1=2*d-1 by omega];exact q)
  exact schedules b a (SignWindow.mirror u e) (by omega) (by omega) l h

theorem shell (u : BasisChange U) (e : dot x x=1) (C : Model U)
    (d₀ : Fintype.card X=d) (p : 2 ≤ d)
    (q : ∀ m, ShellSign.window C x m ↔ 2*d-1 ≤ m)
    (h : ∀ i, r i ∈ Set.Icc s (s+2*(d-1))) :
    let f := SignWindow.run U x
    let w := forecast f r s (d-1)
    (Achieves C x r w ∧ Ceiling C x r w) ∧ w ≤ high f (d-1) ∧
      (w = high f (d-1) ↔ repeats r s (d-1)) ∧
      (center f (d-1) < w ↔ repeats r s (d-1)) := by
  have a := logical u e d₀ p (fun m => (ShellSign.integer C e m).symm.trans (q m)) h
  exact ⟨DateLimit.physical a.1 C,a.2⟩

def calendar (s t : ℕ) : Fin 4 → ℕ := ![s,s,s+t,s+2*t]

theorem inside (s t : ℕ) : ∀ i, calendar s t i ∈ Set.Icc s (s+2*t) := by
  intro i
  fin_cases i <;> simp [calendar]
  omega

theorem realizes (s t : ℕ) : repeats (calendar s t) s t :=
  ⟨fun h => (by omega : (0:Fin 4) ≠ 1) (h (show calendar s t 0 = calendar s t 1 from rfl)),
    ⟨0,rfl⟩,⟨2,rfl⟩,⟨3,rfl⟩⟩

theorem best_schedule (u : BasisChange U) (e : dot x x=1) (C : Model U)
    (d₀ : Fintype.card X=d) (p : 2 ≤ d)
    (q : ∀ m, ShellSign.window C x m ↔ 2*d-1 ≤ m) (s : ℕ) :
    let f := SignWindow.run U x
    Achieves C x (calendar s (d-1)) (high f (d-1)) ∧
    Ceiling C x (calendar s (d-1)) (high f (d-1)) := by
  have a := shell u e C d₀ p q (inside s (d-1))
  dsimp only
  rw [← a.2.2.1.mpr (realizes s _)]
  exact a.1

end ClockNetwork.RepeatDate
end

-- ClockRepeatDateMinimum.lean

/-!
If copies at a common date are permitted, the minimum number of independent inputs for strict improvement is four, including in dimension two.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.RepeatDate
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open UnitaryAverage (BasisChange)
open PortAverage (input)
open scoped ComplexConjugate Matrix
variable {X Y : Type} [Fintype X] [Fintype Y] {U : Mat X} {x : X → ℂ}
variable {F G : Fin 4 → X → ℂ} {p q σ : Equiv.Perm (Fin 4)}
variable {f g : ℕ → X → ℂ} {d t n i j k l s : ℕ}
open SignWindow (Orbit)
open LastWindow (Witness Delayed)
open FourDates (Covers center radius)
open DateLimit (Achieves Ceiling)
open UnitaryClock (Model total)
open ShellSign (Allowed outcome dates)
local instance (priority := 2000) (m : ℕ) : DecidableEq (Fin m) :=
  fun i j => Classical.propDecidable (i=j)
variable {r : Fin 4 → ℕ} {m : ℕ} {C : Model U}

def Improves (C : Model U) (x : X → ℂ) (t m : ℕ) : Prop :=
  ∃ (s : ℕ) (r : Fin m → ℕ), (∀ i, r i ∈ Set.Icc s (s+2*t)) ∧ ∃ M, Fits M ∧
    ∀ τ W, Allowed (UnitaryClock.total C) W →
      center (SignWindow.run U x) t < outcome C x (dates r) (-dates r) M τ W

theorem short (u : BasisChange U) (e : dot x x=1) (C : Model U)
    (d₀ : Fintype.card X=d) (p : 2 ≤ d)
    (q : ∀ m, ShellSign.window C x m ↔ 2*d-1 ≤ m)
    {r : Fin m → ℕ} (h : ∀ i, r i ∈ Set.Icc s (s+2*(d-1))) (l : m < 4) :
    Ceiling C x r (center (SignWindow.run U x) (d-1)) := by
  have w := (LastWindow.shell u e C d₀ p).mp q
  rcases (by omega : m ≤ 2 ∨ m=3) with y|rfl
  · exact (DateLimit.few u e C r y).weaken (neutral w).le
  apply (DateLimit.three C e r).2.weaken
  rw [LastSignal.success,LastSignal.placement (SignWindow.clock u e) w.1 (by omega)
    (h 0) (h 1) (h 2)]
  split
  · exact le_rfl
  rw [zero_div,add_zero]
  exact (neutral w).le

theorem minimum (u : BasisChange U) (e : dot x x=1) (C : Model U)
    (d₀ : Fintype.card X=d) (p : 2 ≤ d)
    (q : ∀ m, ShellSign.window C x m ↔ 2*d-1 ≤ m) :
    IsLeast {m | Improves C x (d-1) m} 4 := by
  constructor
  · obtain ⟨M,k,y⟩ := (best_schedule u e C d₀ p q 0).1
    refine ⟨_,_,inside 0 (d-1),M,k,?_⟩
    intro τ W h
    rw [y τ W h.1]
    exact better ((LastWindow.shell u e C d₀ p).mp q)
  rintro m ⟨s,r,g,M,k,y⟩
  by_contra! a
  obtain ⟨W,b,z⟩ := short u e C d₀ p q g a _ k.1 0
  exact (y 0 W b).not_ge z

end ClockNetwork.RepeatDate
end

-- ClockRepeatDatePeak.lean

/-!
Sharp four-input bound across clocks and schedules, including the equality case and the six-dimensional value.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.RepeatDate
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open UnitaryAverage (BasisChange)
open PortAverage (input)
open scoped ComplexConjugate Matrix
variable {X Y : Type} [Fintype X] [Fintype Y] {U : Mat X} {x : X → ℂ}
variable {F G : Fin 4 → X → ℂ} {p q σ : Equiv.Perm (Fin 4)}
variable {f g : ℕ → X → ℂ} {d t n i j k l s : ℕ}
open SignWindow (Orbit)
open LastWindow (Witness Delayed)
open FourDates (Covers center radius)
open DateLimit (Achieves Ceiling)
open UnitaryClock (Model total)
open ShellSign (Allowed outcome dates)
local instance (priority := 2000) (m : ℕ) : DecidableEq (Fin m) :=
  fun i j => Classical.propDecidable (i=j)
variable {r : Fin 4 → ℕ} {m : ℕ} {C : Model U}

def best (d : ℕ) := 1/2 + LateSign.peak d / Real.sqrt 2

theorem fixed (u : Orbit f) (q : Witness f t) (p : 0 < t) (k : Fintype.card X ≤ t+1) :
    high f t ≤ best (t+1) ∧ (high f t = best (t+1) ↔ LastSignal.OptimalShape f t) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero p.ne'
  obtain ⟨_,_,_,_,c⟩ := LastWindow.model u k q.1
  have h : 0 < Real.sqrt 2 := by positivity
  rw [high,best,add_le_add_iff_left,div_le_div_iff_of_pos_right h,add_right_inj,
    div_left_inj' h.ne']
  exact ⟨LastSignal.maximum c,LastSignal.observable c⟩

theorem universal (u : BasisChange U) (e : dot x x=1) (C : Model U)
    (d₀ : Fintype.card X=d) (p : 2 ≤ d)
    (q : ∀ m, ShellSign.window C x m ↔ 2*d-1 ≤ m)
    (h : ∀ i, r i ∈ Set.Icc s (s+2*(d-1))) :
    let f := SignWindow.run U x
    let w := forecast f r s (d-1)
    (Achieves C x r w ∧ Ceiling C x r w) ∧ w ≤ best d ∧
      (w = best d ↔ repeats r s (d-1) ∧ LastSignal.OptimalShape f (d-1)) := by
  have y := (LastWindow.shell u e C d₀ p).mp q
  have a := fixed (SignWindow.clock u e) y (by omega) (by omega)
  rw [show d-1+1=d by omega] at a
  have k := shell u e C d₀ p q h
  refine ⟨k.1,k.2.1.trans a.1,?_⟩
  dsimp only
  rw [← k.2.2.1,← a.2]
  exact ⟨fun z => ⟨k.2.1.antisymm (a.1.trans z.ge),a.1.antisymm (z.ge.trans k.2.1)⟩,
    fun j => j.1.trans j.2⟩

theorem attain (d : ℕ) (p : 2 ≤ d) :
    ∃ (X : Type) (_ : Fintype X) (U : Mat X) (x : X → ℂ) (C : Model U),
      Fintype.card X = d ∧ BasisChange U ∧ dot x x = 1 ∧
      (∀ m, SignWindow.Direction U x m ↔ 2*d-1 ≤ m) ∧
      (∀ m, ShellSign.window C x m ↔ 2*d-1 ≤ m) ∧
      ∀ s, Achieves C x (calendar s (d-1)) (best d) ∧ Ceiling C x (calendar s (d-1)) (best d) := by
  obtain ⟨n,hn⟩ := Nat.exists_eq_add_of_le p
  rw [show d=n+2 by omega]
  obtain ⟨b,_,h,_⟩ := LateSign.tuning (show 0 < n+2 by omega)
  have u := LateSign.valid n h (LateSign.turn_unit n)
  obtain ⟨C⟩ := UnitaryClock.realize u
  have e := LateSign.ready n
  have y := (LateSign.attain n).1
  have z := fun m => (ShellSign.integer C e m).trans (y m)
  refine ⟨_,_,_,_,C,LateSign.size n,u,e,y,z,fun s => ?_⟩
  have a := best_schedule u e C (LateSign.size n) (by omega) z s
  have w : high (LateSign.orbit n (LateSign.stay (n+2)) (LateSign.leak (n+2))
      (LateSign.turn n)) (n+1) = best (n+2) := by
    rw [high,FourDates.radius,LateSign.strength n h b]
    rfl
  rw [← w]
  exact a

theorem six : best 6 = 1/2+27*Real.sqrt 2/512 ∧
    0.57457766832 < best 6 ∧ best 6 < 0.57457766833 := by
  have h := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  have y : best 6 = 1/2+27*Real.sqrt 2/512 := by
    rw [best,LateSign.six,add_right_inj]
    field_simp
    nlinarith
  rw [y]
  have p := Real.sqrt_nonneg 2
  refine ⟨rfl,?_,?_⟩ <;> nlinarith

end ClockNetwork.RepeatDate
end
