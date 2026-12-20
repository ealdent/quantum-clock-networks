import Direction.Uniqueness

-- ClockFiveDatesSector.lean

/-!
Fourier projectors for any third-order unitary on the input space. They allow a second test following the phase-one outcome.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.FiveDates
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open BinarySign (op mat)
open CycleProbe (omega)
open UnitaryAverage (BasisChange)
open scoped ComplexConjugate Matrix
variable {X Y : Type} [Fintype X] [Fintype Y]
variable {U V : Mat X} {x y : X → ℂ} {z w : ℂ}
variable {f g : ℕ → X → ℂ} {a b : ℝ} {n m i j k t d : ℕ}

structure Third (U : Mat X) : Prop where
  cube : U*U*U = 1
  adj : Uᴴ = U*U

def sector (U : Mat X) (z : ℂ) :=
  (3:ℂ)⁻¹ • ((1 : Mat X) + z • U + conj z • (U*U))

theorem hermitian (h : Third U) (z : ℂ) : (sector U z).IsHermitian := by
  have b : (U*U)ᴴ = U := by rw [← h.adj,Matrix.conjTranspose_conjTranspose]
  unfold Matrix.IsHermitian sector
  rw [Matrix.conjTranspose_smul,Matrix.conjTranspose_add,Matrix.conjTranspose_add,
    Matrix.conjTranspose_one,Matrix.conjTranspose_smul,Matrix.conjTranspose_smul,b,h.adj]
  simp only [Complex.star_def,map_inv₀,map_ofNat,starRingEnd_self_apply]
  rw [add_right_comm]

theorem eigen (h : Third U) (p : CycleProbe.Root z) : U * sector U z = conj z • sector U z := by
  rw [sector,Matrix.mul_smul,mul_add,mul_add,mul_one,Matrix.mul_smul,Matrix.mul_smul,
    ← mul_assoc,h.cube,smul_comm (conj z),smul_add (conj z),smul_add (conj z),
    smul_smul (conj z),smul_smul (conj z),p.2,mul_comm (conj z) z,p.1,one_smul]
  module

theorem projects (h : Third U) (p : CycleProbe.Root z) : sector U z * sector U z = sector U z := by
  conv_lhs => lhs; rw [sector]
  rw [Matrix.smul_mul,add_mul,add_mul,one_mul,Matrix.smul_mul,Matrix.smul_mul,
    mul_assoc,eigen h p,Matrix.mul_smul,eigen h p,smul_smul,smul_smul,p.1,p.2,
    one_smul,smul_smul,p.1,one_smul]
  module

theorem complete (U : Mat X) :
    sector U 1 + sector U omega + sector U (conj omega) = 1 := by
  simp only [sector,map_one,starRingEnd_self_apply]
  rw [CycleMaximum.combine]
  module

theorem nonnegative (h : Third U) (p : CycleProbe.Root z) : Effect (op (sector U z)) :=
  Storage.yes_effect (CycleProbe.projection (hermitian h _) (projects h p))

theorem conserved {A : Mat X} (h : Commute A U) (z : ℂ) : Commute A (sector U z) :=
  (((Commute.one_right _).add_right (h.smul_right _)).add_right
    ((h.mul_right h).smul_right _)).smul_right _

end ClockNetwork.FiveDates
end

-- ClockFiveDatesSequel.lean

/-!
On the neutral outcome of the first rotation, retain the projected vector and measure a different rotation. This produces a single effect without conditioning the reported score.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.FiveDates
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open BinarySign (op mat)
open CycleProbe (omega)
open UnitaryAverage (BasisChange)
open scoped ComplexConjugate Matrix
variable {X Y : Type} [Fintype X] [Fintype Y]
variable {U V : Mat X} {x y : X → ℂ} {z w : ℂ}
variable {f g : ℕ → X → ℂ} {a b : ℝ} {n m i j k t d : ℕ}

def sequel (U V : Mat X) :=
  sector U (conj omega) + sector U 1 * sector V omega * sector U 1

def neutral (U : Mat X) (x : X → ℂ) := sector U 1 *ᵥ x

theorem lawful {A : Mat X} (h : Commute A U) (k : Commute A V) :
    Commute A (sequel U V) :=
  (conserved h _).add_right (((conserved h _).mul_right (conserved k _)).mul_right (conserved h _))

theorem herm (h : Third U) (k : Third V) : (sequel U V).IsHermitian := by
  unfold Matrix.IsHermitian sequel
  rw [Matrix.conjTranspose_add,Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,
    (hermitian h _).eq,(hermitian h _).eq,(hermitian k _).eq,mul_assoc]

theorem split (h : Third U) (V : Mat X) (x : X → ℂ) :
    mean (op (sequel U V)) x = mean (op (sector U (conj omega))) x +
      mean (op (sector V omega)) (neutral U x) := by
  have l : ∀ y, dot x (sector U 1 *ᵥ y) = dot (neutral U x) y :=
    fun y => BinarySign.symmetric (hermitian h 1) x y
  change (dot x (sequel U V *ᵥ x)).re = _
  rw [sequel,Matrix.add_mulVec,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,
    dot_add_r,Complex.add_re,l]
  rfl

theorem mass (h : Third U) (x : X → ℂ) :
    weight (neutral U x) + mean (op (sector U omega)) x +
      mean (op (sector U (conj omega))) x = weight x := by
  have p := CycleProbe.projection (hermitian h 1) (projects h CycleProbe.plain)
  have r := congrArg (fun A => (dot x (A *ᵥ x)).re) (complete U)
  dsimp only at r
  rw [Matrix.add_mulVec,Matrix.add_mulVec,Matrix.one_mulVec,dot_add_r,dot_add_r,
    Complex.add_re,Complex.add_re,dot_self,Complex.ofReal_re] at r
  change weight (op (sector U 1) x) + _ + _ = _
  rw [← p.probability]
  exact r

theorem valid (h : Third U) (k : Third V) : Effect (op (sequel U V)) := by
  have r := nonnegative h CycleProbe.other
  have p := nonnegative h CycleProbe.primitive
  have s := nonnegative k CycleProbe.primitive
  refine ⟨BinarySign.symmetric (herm h k),fun x => ?_,fun x => ?_⟩
  · rw [split h]
    exact add_nonneg (r.lower x) (s.lower _)
  rw [split h]
  linarith only [p.lower x,mass h x,s.upper (neutral U x)]

end ClockNetwork.FiveDates
end

-- ClockFiveDatesResponse.lean

/-!
For mirror products the two rotation expectations change by conjugation. Their imaginary parts contribute with opposite signs to the equal-prior advantage.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.FiveDates
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open BinarySign (op mat)
open CycleProbe (omega)
open UnitaryAverage (BasisChange)
open scoped ComplexConjugate Matrix
variable {X Y : Type} [Fintype X] [Fintype Y]
variable {U V : Mat X} {x y : X → ℂ} {z w : ℂ}
variable {f g : ℕ → X → ℂ} {a b : ℝ} {n m i j k t d : ℕ}

def phase (U : Mat X) (x : X → ℂ) := dot x (U *ᵥ x)
def bonus (U V : Mat X) (x : X → ℂ) := phase V (neutral U x)

theorem response (h : Third U) (z : ℂ) (x : X → ℂ) :
    mean (op (sector U z)) x = (weight x + 2*(z * phase U x).re)/3 := by
  change (dot x (sector U z *ᵥ x)).re = _
  rw [sector,← h.adj,Matrix.smul_mulVec,Matrix.add_mulVec,Matrix.add_mulVec,Matrix.one_mulVec,
    Matrix.smul_mulVec,Matrix.smul_mulVec,dot_scale_r,dot_add_r,dot_add_r,dot_scale_r,dot_scale_r,
    dot_self,RayFrame.adjoint,← map_mul,phase]
  generalize z * dot x (U *ᵥ x) = r
  norm_num [Complex.mul_re,Complex.mul_im]
  ring

theorem remaining (h : Third U) (x : X → ℂ) :
    weight (neutral U x) = (weight x + 2 * (phase U x).re)/3 := by
  have p := CycleProbe.projection (hermitian h 1) (projects h CycleProbe.plain)
  change weight (op (sector U 1) x) = _
  rw [← p.probability,response h,one_mul]

theorem gain (h : Third U) (k : Third V) (u : weight x = weight y)
    (r : phase U y = conj (phase U x)) (s : bonus U V y = conj (bonus U V x)) :
    (mean (op (sequel U V)) x + 1 - mean (op (sequel U V)) y)/2 =
      1/2 + ((phase U x).im - (bonus U V x).im) / Real.sqrt 3 := by
  rw [split h,split h,response h,response k,response h,response k,remaining h,remaining h,
    ← bonus,← bonus,u,r,s]
  simp only [Complex.mul_re,Complex.conj_re,Complex.conj_im,CycleProbe.omega]
  have l := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  field_simp
  linear_combination 6 * ((phase U x).im - (bonus U V x).im) * l

end ClockNetwork.FiveDates
end

-- ClockFiveDatesRotations.lean

/-!
Two overlapping three-cycles on five ports. The first touches 0,1,2 and the second 2,3,4. Both conserve the sum of any common single-port energy.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.FiveDates
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open BinarySign (op mat)
open CycleProbe (omega)
open UnitaryAverage (BasisChange)
open scoped ComplexConjugate Matrix
variable {X Y : Type} [Fintype X] [Fintype Y]
variable {U V : Mat X} {x y : X → ℂ} {z w : ℂ}
variable {f g : ℕ → X → ℂ} {a b : ℝ} {n m i j k t d : ℕ}
variable {r s : Fin 5 → X → ℂ}
variable {M : Operator (Fin 5 → X)}

local instance (priority := 2000) (Y X : Type) : DecidableEq (Y → X) :=
  fun i j => Classical.propDecidable (i=j)

theorem third (X : Type) [Fintype X] {p : Equiv.Perm Y} (k : ∀ i, p (p (p i)) = i) :
    Third (shuffle X p) := by
  have r : shuffle X p * shuffle X p * shuffle X p = 1 := by
    ext a b
    have w : ((a ∘ p) ∘ p) ∘ p = a := by funext i; simp only [Function.comp_apply,k]
    rw [mul_assoc,RayFrame.shuffle,UnitaryAverage.row,UnitaryAverage.row,Matrix.one_apply]
    simp only [UnitaryAverage.relabel,w]
  have e : shuffle X p * (shuffle X p)ᴴ = 1 := Matrix.mul_eq_one_comm.mp (RayFrame.moves X p)
  exact ⟨r,by
    calc
      _ = (shuffle X p * shuffle X p * shuffle X p) * (shuffle X p)ᴴ := by rw [r,one_mul]
      _ = _ := by rw [mul_assoc,e,mul_one]⟩

def first : Equiv.Perm (Fin 5) where
  toFun := ![2,0,1,3,4]
  invFun := ![1,2,0,3,4]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

def second : Equiv.Perm (Fin 5) where
  toFun := ![0,1,4,2,3]
  invFun := ![0,1,3,4,2]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

local instance (priority := 2000) : DecidableEq (Fin 5) :=
  fun i j => Classical.propDecidable (i=j)

def initial (X : Type) := shuffle X first
def follow (X : Type) := shuffle X second

theorem left_cycle (X : Type) [Fintype X] : Third (initial X) :=
  third X (p:=first) (by intro i; fin_cases i <;> rfl)

theorem right_cycle (X : Type) [Fintype X] : Third (follow X) :=
  third X (p:=second) (by intro i; fin_cases i <;> rfl)

def test (X : Type) [Fintype X] := op (sequel (initial X) (follow X))

theorem allowed (X : Type) [Fintype X] : Fits (test X) := by
  refine ⟨valid (left_cycle X) (right_cycle X),fun F => ?_⟩
  rw [test,BinarySign.matrix]
  exact lawful (Epoch.diagonal_law (RayFrame.fixed F first)) (Epoch.diagonal_law (RayFrame.fixed F second))

end ClockNetwork.FiveDates
end

-- ClockFiveDatesExpansion.lean

/-!
Expand the second rotation between the two neutral projectors. This formula uses unnormalized vectors so that all trials count.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.FiveDates
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open BinarySign (op mat)
open CycleProbe (omega)
open UnitaryAverage (BasisChange)
open scoped ComplexConjugate Matrix
variable {X Y : Type} [Fintype X] [Fintype Y]
variable {U V : Mat X} {x y : X → ℂ} {z w : ℂ}
variable {f g : ℕ → X → ℂ} {a b : ℝ} {n m i j k t d : ℕ}
local instance (priority := 2000) : DecidableEq (Fin 5) :=
  fun i j => Classical.propDecidable (i=j)
variable {r s : Fin 5 → X → ℂ}
variable {M : Operator (Fin 5 → X)}

def entry (V : Mat X) (x y : X → ℂ) := dot x (V *ᵥ y)

theorem expand (U V : Mat X) (x : X → ℂ) :
    let y := U *ᵥ x
    let z := U *ᵥ y
    bonus U V x = (entry V x x + entry V x y + entry V x z +
      (entry V y x + entry V y y + entry V y z) +
      (entry V z x + entry V z y + entry V z z))/9 := by
  dsimp only
  rw [bonus,phase,neutral,sector,Matrix.smul_mulVec,Matrix.add_mulVec,Matrix.add_mulVec,
    Matrix.one_mulVec,map_one,one_smul,one_smul,← Matrix.mulVec_mulVec,
    Matrix.mulVec_smul,Matrix.mulVec_add,Matrix.mulVec_add,dot_scale_l,dot_scale_r]
  simp only [LateSign.dot_plus,dot_add_r,entry,map_inv₀,map_ofNat]
  ring

def middle (r s : Fin 5 → X → ℂ) := dot (r 0) (s 0) * dot (r 1) (s 1) *
  dot (r 2) (s 3) * dot (r 3) (s 4) * dot (r 4) (s 2)

def rotated (r : Fin 5 → X → ℂ) := fun i => r (first.symm i)

theorem action (r : Fin 5 → X → ℂ) : initial X *ᵥ tensor r = tensor (rotated r) :=
  RayFrame.permutation _ first

theorem middle_value (r s : Fin 5 → X → ℂ) :
    entry (follow X) (tensor r) (tensor s) = middle r s := by
  rw [entry,follow,RayFrame.permutation,tensor_dot,Fin.prod_univ_five]
  rfl

theorem first_value (u : Normal r) : phase (initial X) (tensor r) =
    dot (r 0) (r 1) * dot (r 1) (r 2) * dot (r 2) (r 0) := by
  rw [phase,action,tensor_dot,Fin.prod_univ_five]
  change _ * _ * _ * dot (r 3) (r 3) * dot (r 4) (r 4) = _
  rw [u 3,u 4,mul_one,mul_one]
  rfl

end ClockNetwork.FiveDates
end

-- ClockFiveDatesChain.lean

/-!
Eight of the nine matrix elements in the neutral branch vanish by four short-lag zeros. The survivor is a single five-cycle.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.FiveDates
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open BinarySign (op mat)
open CycleProbe (omega)
open UnitaryAverage (BasisChange)
open scoped ComplexConjugate Matrix
variable {X Y : Type} [Fintype X] [Fintype Y]
variable {U V : Mat X} {x y : X → ℂ} {z w : ℂ}
variable {f g : ℕ → X → ℂ} {a b : ℝ} {n m i j k t d : ℕ}
local instance (priority := 2000) : DecidableEq (Fin 5) :=
  fun i j => Classical.propDecidable (i=j)
variable {r s : Fin 5 → X → ℂ}
variable {M : Operator (Fin 5 → X)}

structure Sparse (r : Fin 5 → X → ℂ) : Prop where
  a : dot (r 0) (r 3) = 0
  b : dot (r 1) (r 3) = 0
  c : dot (r 4) (r 2) = 0
  d : dot (r 4) (r 1) = 0

def triangle (r : Fin 5 → X → ℂ) :=
  dot (r 0) (r 1) * dot (r 1) (r 2) * dot (r 2) (r 0)

def chain (r : Fin 5 → X → ℂ) :=
  dot (r 0) (r 1) * dot (r 1) (r 2) * dot (r 2) (r 3) *
    dot (r 3) (r 4) * dot (r 4) (r 0)

theorem distinct (p : Sparse r) :
    bonus (initial X) (follow X) (tensor r) = chain r / 9 := by
  have h (s : Fin 5 → X → ℂ) (e : s 3 = r 3) :
      middle (rotated r) s = 0 ∧ middle (rotated (rotated r)) s = 0 := by
    have j : rotated r 2 = r 0 := rfl
    have k : rotated (rotated r) 2 = r 1 := rfl
    simp only [middle,e,j,k,p.a,p.b,mul_zero,zero_mul,and_self]
  have q := h r rfl
  have u := h (rotated r) rfl
  have v := h (rotated (rotated r)) rfl
  have l : middle r r = 0 := by rw [middle,p.c,mul_zero]
  have m : middle r (rotated (rotated r)) = 0 := by
    rw [middle,show rotated (rotated r) 2 = r 1 from rfl,p.d,mul_zero]
  rw [expand]
  simp only [action,middle_value,q.1,q.2,u.1,u.2,v.1,v.2,l,m,zero_add,add_zero]
  rfl

theorem reflected (p : Sparse r) (v : Mirror r s) : Sparse s := by
  constructor <;> rw [v] <;> simp only [p.a,p.b,p.c,p.d,map_zero]

theorem chain_reflected (v : Mirror r s) :
    triangle s = conj (triangle r) ∧ chain s = conj (chain r) := by
  simp only [triangle,chain,v _ _,map_mul,and_self]

end ClockNetwork.FiveDates
end

-- ClockOddScoreLimit.lean

/-!
The first nonzero odd central moment controls the exact order and coefficient of the best three-port advantage. The statement is for every fixed pair of positive offsets.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.OddScore
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open CycleProbe (Three copies changeBasis)
open UnitaryAverage (BasisChange)
open ShellSign (Allowed record)
open FrameShell (Iso)
open BinarySign (mat)
open scoped ComplexConjugate Matrix
open Filter Topology
local instance (priority := 2000) : DecidableEq (Fin 3) := fun a b => Classical.propDecidable (a=b)
variable {X Y : Type} [Fintype X] [Fintype Y]
variable {U V : Mat X} {W : Mat Y} {E : Matrix Y X ℂ}
variable {f g : Fin 3 → X → ℂ} {d l : Fin 3 → ℝ}
variable {u v a b t s : ℝ} {m k : ℕ}
variable {M : Operator (Fin 3 → X)} {T : Operator (Three X)}
open UnitaryClock (Model embed)
variable {C : Model U} {x : X → ℂ}
open OddPower (three dates triangle scale)
open OddLag (First center)

def gain (C : Model U) (x : X → ℂ) (k : ℕ) :=
  |scale (OddLag.weight C x) (center (OddLag.weight C x) C.F) k| / Real.sqrt 3

def shape (m : ℕ) (u v : ℝ) := (u+v)^m - (u^m+v^m)

theorem positive (h : First (OddLag.weight C x) (center (OddLag.weight C x) C.F) k) :
    0 < gain C x k := div_pos (abs_pos.mpr (OddPower.live h)) (by positivity)

theorem limit (e : dot x x = 1)
    (h : First (OddLag.weight C x) (center (OddLag.weight C x) C.F) k) (r : 0 < u) (s : 0 < v) :
    Tendsto (fun t : ℝ => (score C x u v t - 1/2) / t^(2*k+1)) (𝓝[>] 0)
      (𝓝 (gain C x k * shape (2*k+1) u v)) := by
  have b := (OddLag.range h (OddLag.centered C.F (OddLag.normalized C e))).1
  have w := (OddPower.triangle_limit e h u v).value.abs.div_const (Real.sqrt 3)
  rw [abs_mul,abs_of_neg (sub_neg.mpr (OddPower.strict b r s)),neg_sub,
    ← div_mul_eq_mul_div] at w
  refine w.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t y
  have tpos : 0 < t := y
  rw [abs_div,abs_of_pos (pow_pos tpos _),score,points,add_sub_cancel_left,div_right_comm]

theorem cubic (e : dot x x = 1)
    (h : First (OddLag.weight C x) (center (OddLag.weight C x) C.F) 1) :
    Tendsto (fun t : ℝ => (score C x 1 1 t - 1/2) / t^3) (𝓝[>] 0)
      (𝓝 (|OddLag.moment (OddLag.weight C x) (center (OddLag.weight C x) C.F) 3| /
        Real.sqrt 3)) := by
  have w := limit e h zero_lt_one zero_lt_one
  convert w using 2
  norm_num [gain,shape,OddPower.scale,Nat.factorial,abs_div,abs_mul]
  ring

end ClockNetwork.OddScore
end

-- ClockOddScoreMidpoint.lean

/-!
For a fixed time span equal gaps uniquely maximize the leading coefficient. Against each fixed unequal split this yields a strict operational comparison at sufficiently small scale.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.OddScore
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open CycleProbe (Three copies changeBasis)
open UnitaryAverage (BasisChange)
open ShellSign (Allowed record)
open FrameShell (Iso)
open BinarySign (mat)
open scoped ComplexConjugate Matrix
open Filter Topology
local instance (priority := 2000) : DecidableEq (Fin 3) := fun a b => Classical.propDecidable (a=b)
variable {X Y : Type} [Fintype X] [Fintype Y]
variable {U V : Mat X} {W : Mat Y} {E : Matrix Y X ℂ}
variable {f g : Fin 3 → X → ℂ} {d l : Fin 3 → ℝ}
variable {u v a b t s : ℝ} {m k : ℕ}
variable {M : Operator (Fin 3 → X)} {T : Operator (Three X)}
open UnitaryClock (Model embed)
variable {C : Model U} {x : X → ℂ}
open OddPower (three dates triangle scale)
open OddLag (First center)

theorem strict (b : 2 ≤ m) (r : 0 ≤ u) (s : 0 ≤ v) (w : u ≠ v) :
    shape m u v < shape m ((u+v)/2) ((u+v)/2) := by
  have p := (strictConvexOn_pow b).2 (show u ∈ Set.Ici (0:ℝ) from r)
    (show v ∈ Set.Ici (0:ℝ) from s) w
    (show (0:ℝ)<1/2 by norm_num) (show (0:ℝ)<1/2 by norm_num)
    (by norm_num)
  simp only [smul_eq_mul,show (1:ℝ)/2*u+1/2*v = (u+v)/2 by ring] at p
  rw [shape,shape,add_halves]
  linarith

theorem unequal (e : dot x x = 1) (a : ¬ OddLag.Balanced C x) (r : 0 < u) (s : 0 < v)
    (w : u ≠ v) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), score C x u v t < score C x ((u+v)/2) ((u+v)/2) t := by
  obtain ⟨k,h⟩ := OddLag.first.mp a
  have b := (OddLag.range h (OddLag.centered C.F (OddLag.normalized C e))).1
  have y : 0 < (u+v)/2 := by positivity
  have j := mul_lt_mul_of_pos_left (strict (m:=2*k+1) (by omega) r.le s.le w) (positive h)
  have g := (limit e h r s).eventually_lt (limit e h y y) j
  filter_upwards [g,self_mem_nhdsWithin] with t q p
  exact (sub_lt_sub_iff_right _).mp ((div_lt_div_iff_of_pos_right
    (pow_pos (show 0 < t from p) (2*k+1))).mp q)

end ClockNetwork.OddScore
end

-- ClockOddMeterPhysical.lean
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.OddMeter
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open CycleProbe (Three copies changeBasis)
open UnitaryAverage (BasisChange)
open ShellSign (Allowed record)
open FrameShell (Iso)
open BinarySign (mat)
open scoped ComplexConjugate Matrix
open Filter Topology
variable {X Y : Type} [Fintype X] [Fintype Y]
variable {U V : Mat X} {W : Mat Y} {E : Matrix Y X ℂ}
variable {f g : Fin 3 → X → ℂ} {d l : Fin 3 → ℝ}
variable {u v a b t s : ℝ} {m k : ℕ}
variable {M : Operator (Fin 3 → X)} {T : Operator (Three X)}
open UnitaryClock (Model embed)
variable {C : Model U} {x : X → ℂ}
open OddPower (three dates triangle scale)
open OddLag (First center)
open CycleProbe (omega)
open OddScore (link edge)
variable {Z : Type} [Fintype Z] {P Q : Operator Z} {ρ : Mat Z} {z : ℂ}

theorem negative {D : Mat Z} (q : Commute D (mat P)) : Commute D (mat (1-P)) := by
  rw [BinarySign.mat,map_sub,LinearMap.toMatrix'_one]
  exact (Commute.one_right _).sub_right q

end ClockNetwork.OddMeter
end

-- ClockFiveDatesPayoff.lean

/-!
The fixed two-stage decision gains the signed difference between the triangle and one ninth of the five-cycle. A binary relabelling makes this an absolute value.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.FiveDates
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open BinarySign (op mat)
open CycleProbe (omega)
open UnitaryAverage (BasisChange)
open scoped ComplexConjugate Matrix
variable {X Y : Type} [Fintype X] [Fintype Y]
variable {U V : Mat X} {x y : X → ℂ} {z w : ℂ}
variable {f g : ℕ → X → ℂ} {a b : ℝ} {n m i j k t d : ℕ}
local instance (priority := 2000) : DecidableEq (Fin 5) :=
  fun i j => Classical.propDecidable (i=j)
variable {r s : Fin 5 → X → ℂ}
variable {M : Operator (Fin 5 → X)}

def signed (r : Fin 5 → X → ℂ) := (triangle r).im - (chain r / 9).im

theorem value (u : Normal r) (v : Normal s) (k : Mirror r s) (p : Sparse r) :
    (mean (test X) (tensor r) + 1 - mean (test X) (tensor s))/2 =
      1/2 + signed r / Real.sqrt 3 := by
  have e : phase (initial X) (tensor s) = conj (phase (initial X) (tensor r)) := by
    rw [first_value u,first_value v]
    exact (chain_reflected k).1
  have a : bonus (initial X) (follow X) (tensor s) =
      conj (bonus (initial X) (follow X) (tensor r)) := by
    rw [distinct p,distinct (reflected p k),(chain_reflected k).2,map_div₀,map_ofNat]
  have h := gain (left_cycle X) (right_cycle X) ((tensor_weight u).trans (tensor_weight v).symm) e a
  rw [first_value u,distinct p] at h
  exact h

theorem constant (u : Normal r) (v : Normal s) (k : Mirror r s) (p : Sparse r)
    (e : BasisChange U) :
    RayFrame.chance (test X) r s U = 1/2 + signed r / Real.sqrt 3 := by
  let r' := fun i => U *ᵥ r i
  let s' := fun i => U *ᵥ s i
  have l : Mirror r' s' := fun i j => by simp only [r',s',preserve e,k _ _]
  have a : Sparse r' := by
    constructor <;> simp only [r',preserve e,p.a,p.b,p.c,p.d]
  have h : signed r' = signed r := by simp only [signed,r',triangle,chain,preserve e]
  rw [RayFrame.chance,RayFrame.rate,RayFrame.read,RayFrame.read,RayFrame.combine,RayFrame.combine,prob_ray,prob_ray]
  exact (value (still u e) (still v e) l a).trans (by rw [h])

theorem reverse (u : Normal r) (v : Normal s) (e : BasisChange U) :
    RayFrame.chance (1-M) r s U = 1 - RayFrame.chance M r s U := by
  unfold RayFrame.chance RayFrame.rate RayFrame.read
  rw [Epoch.other (RayFrame.prepared u e),Epoch.other (RayFrame.prepared v e)]
  ring

theorem reader (u : Normal r) (v : Normal s) (k : Mirror r s) (p : Sparse r) :
    ∃ M, Fits M ∧ ∀ U, BasisChange U →
      RayFrame.chance M r s U = 1/2 + |signed r|/Real.sqrt 3 := by
  rcases le_total 0 (signed r) with h|h
  · refine ⟨_,allowed X,fun _ e => ?_⟩
    rw [constant u v k p e,abs_of_nonneg h]
  refine ⟨1-test X,⟨Abstain.complement (allowed X).1,
    fun F => OddMeter.negative ((allowed X).2 F)⟩,fun _ e => ?_⟩
  rw [reverse u v e,constant u v k p e,abs_of_nonpos h]
  ring

end ClockNetwork.FiveDates
end

-- ClockFiveDatesPlan.lean

/-!
Take five distinct dates within the first informative window. Both extra dates are internal, separated by one return period.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.FiveDates
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open BinarySign (op mat)
open CycleProbe (omega)
open UnitaryAverage (BasisChange)
open scoped ComplexConjugate Matrix
variable {X Y : Type} [Fintype X] [Fintype Y]
variable {U V : Mat X} {x y : X → ℂ} {z w : ℂ}
variable {f g : ℕ → X → ℂ} {a b : ℝ} {n m i j k t d : ℕ}

variable {r s : Fin 5 → X → ℂ}
variable {M : Operator (Fin 5 → X)}
open SignWindow (Orbit lag)
open LastWindow (Coordinates Witness Gap)
open LateSign (echo)
variable {l : ℕ}

def plan (t j : ℕ) : Fin 5 → ℕ := ![0,t,2*t,j,j+t]
def list (f : ℕ → X → ℂ) (t j : ℕ) := f ∘ plan t j

theorem inside (p : 0 < j) (e : j < t) :
    Function.Injective (plan t j) ∧ ∀ i, plan t j i ≤ 2*t := by
  constructor
  · intro i k h
    fin_cases i <;> fin_cases k <;> simp [plan] at * <;> omega
  intro i
  fin_cases i <;> simp [plan] <;> omega

local instance (priority := 2000) : DecidableEq (Fin 5) :=
  fun i j => Classical.propDecidable (i=j)

theorem sparse (u : Orbit f) (q : Gap f t) (p : 0 < j) (e : j < t) :
    Sparse (list f t j) := by
  constructor
  · exact LastWindow.quiet u q (i:=0) (j:=j) p (by omega)
  · change dot (f t) (f j) = 0
    rw [← dual,LastWindow.quiet u q e (by omega),map_zero]
  · change dot (f (j+t)) (f (2*t)) = 0
    exact LastWindow.quiet u q (by omega) (by omega)
  change dot (f (j+t)) (f t) = 0
  rw [← dual,LastWindow.quiet u q (by omega) (by omega),map_zero]

theorem normal (u : Orbit f) (t j : ℕ) : Normal (list f t j) := fun _ => u.normal _

theorem mirror (h : Mirror f g) (t j : ℕ) : Mirror (list f t j) (list g t j) :=
  fun _ _ => h _ _

theorem product (u : Orbit f) (t j : ℕ) : triangle (list f t j) = LateSign.triangle f t t := by
  change dot (f 0) (f t) * dot (f t) (f (2*t)) * dot (f (2*t)) (f 0) = _
  rw [two_mul,LateSign.edges u]

theorem long (u : Orbit f) (e : j < t) :
    chain (list f t j) = SignWindow.lag f t ^ 3 * conj (SignWindow.lag f (2*t-j) * SignWindow.lag f (j+t)) := by
  change dot (f 0) (f t) * dot (f t) (f (2*t)) * dot (f (2*t)) (f j) *
    dot (f j) (f (j+t)) * dot (f (j+t)) (f 0) = _
  have h : dot (f (2*t)) (f j) = conj (SignWindow.lag f (2*t-j)) := by
    rw [← SignWindow.stationary u j (2*t-j),show j+(2*t-j)=2*t by omega,dual]
  rw [h,two_mul,SignWindow.stationary u,SignWindow.stationary u,
    show dot (f (j+t)) (f 0) = conj (SignWindow.lag f (j+t)) from (dual ..).symm,
    show dot (f 0) (f t) = SignWindow.lag f t from rfl,map_mul]
  ring

end ClockNetwork.FiveDates
end

-- ClockFiveDatesReturns.lean

/-!
The two long return amplitudes have the same total lag as three primary returns. Their product has a particularly simple form independent of the internal date.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.FiveDates
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open BinarySign (op mat)
open CycleProbe (omega)
open UnitaryAverage (BasisChange)
open scoped ComplexConjugate Matrix
variable {X Y : Type} [Fintype X] [Fintype Y]
variable {U V : Mat X} {x y : X → ℂ} {z w : ℂ}
variable {f g : ℕ → X → ℂ} {a b : ℝ} {n m i j k t d : ℕ}
local instance (priority := 2000) : DecidableEq (Fin 5) :=
  fun i j => Classical.propDecidable (i=j)
variable {r s : Fin 5 → X → ℂ}
variable {M : Operator (Fin 5 → X)}
open SignWindow (Orbit lag)
open LastWindow (Coordinates Witness Gap)
open LateSign (echo)
variable {l : ℕ}

theorem coordinates (c : Coordinates f n w a b z) (e : j < n+1) :
    chain (list f (n+1) j) = echo n a b z (n+1) ^ 3 *
      conj (echo n a b z (2*(n+1)-j) * echo n a b z (j+(n+1))) := by
  rw [long c.source e,← c.lags,← c.lags,← c.lags,mul_pow,
    mul_mul_mul_comm (w^(2*(n+1)-j)),← pow_add,← pow_mul,
    show 2*(n+1)-j+(j+(n+1))=(n+1)*3 by omega,map_mul _ (w^((n+1)*3))]
  linear_combination -(SignWindow.lag f (n+1))^3 *
    conj (SignWindow.lag f (2*(n+1)-j)*SignWindow.lag f (j+(n+1))) * LastWindow.cancel c.phase ((n+1)*3)

theorem internal (h : a^2+b^2=1) (z : ℂ) (p : 0 < i) (e : i < n+1) :
    echo n a b z (n+1+i) = (b:ℂ)^2 * (-(a:ℂ))^(i-1) * z^i := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero p.ne'
  rw [LateSign.second h z (show l ≤ n by omega),LateSign.empty (by omega : 0 < l+1)
    (by omega),mul_zero,zero_add,Nat.succ_sub_one]

theorem pair (h : a^2+b^2=1) (z : ℂ) (p : 0 < j) (e : j < n+1) :
    echo n a b z (2*(n+1)-j) * echo n a b z (j+(n+1)) =
      (b:ℂ)^4 * (-(a:ℂ))^(n-1) * z^(n+1) := by
  rw [show 2*(n+1)-j=n+1+(n+1-j) by omega,add_comm j,internal h z (by omega : 0 < n+1-j)
    (by omega),internal h z p e,mul_mul_mul_comm (_ * _) (z^(n+1-j)),← pow_add,
    show n+1-j+j=n+1 by omega,mul_mul_mul_comm ((b:ℂ)^2),← pow_add,← pow_add,
    show n+1-j-1+(j-1)=n-1 by omega]

end ClockNetwork.FiveDates
end

-- ClockFiveDatesSignal.lean

/-!
The five-cycle equals minus the leakage probability times the displacement from the center of the triangle circle. It adds a strictly positive correction to the three-port advantage.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.FiveDates
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open BinarySign (op mat)
open CycleProbe (omega)
open UnitaryAverage (BasisChange)
open scoped ComplexConjugate Matrix
variable {X Y : Type} [Fintype X] [Fintype Y]
variable {U V : Mat X} {x y : X → ℂ} {z w : ℂ}
variable {f g : ℕ → X → ℂ} {a b : ℝ} {n m i j k t d : ℕ}
local instance (priority := 2000) : DecidableEq (Fin 5) :=
  fun i j => Classical.propDecidable (i=j)
variable {r s : Fin 5 → X → ℂ}
variable {M : Operator (Fin 5 → X)}
open SignWindow (Orbit lag)
open LastWindow (Coordinates Witness Gap)
open LateSign (echo)
variable {l : ℕ}

theorem displacement (c : Coordinates f n w a b z) (p : 0 < j) (e : j < n+1) :
    chain (list f (n+1) j) =
      -((b^2:ℝ):ℂ) * (LateSign.triangle f (n+1) (n+1) - ((a^4:ℝ):ℂ)) := by
  have h : LateSign.triangle f (n+1) (n+1) =
      echo n a b z (n+1) * echo n a b z (n+1) * conj (echo n a b z (2*(n+1))) := by
    rw [c.triangles,two_mul]
    rfl
  have y : (-(a:ℂ))^n = (-(a:ℂ))^(n-1) * (-(a:ℂ)) := by
    rw [← pow_succ,Nat.sub_add_cancel (show 1 ≤ n by omega)]
  rw [coordinates c e,pair c.law.norm z p e,h,LateSign.return_value,
    LateSign.final_echo n c.law.norm,y]
  simp only [map_add,map_mul,map_pow,map_neg,Complex.conj_ofReal,Complex.ofReal_pow]
  ring

theorem correction (c : Coordinates f n w a b z) (p : 0 < j) (e : j < n+1) :
    signed (list f (n+1) j) =
      (1+b^2/9)*(LateSign.triangle f (n+1) (n+1)).im := by
  rw [signed,product c.source,displacement c p e]
  rw [Complex.div_im,Complex.mul_im,Complex.neg_im,Complex.neg_re,
    Complex.ofReal_re,Complex.ofReal_im,Complex.sub_im,Complex.ofReal_im]
  norm_num
  ring

def boost (f : ℕ → X → ℂ) (t : ℕ) := 1 + (1-‖SignWindow.lag f t‖^2)/9
def score (f : ℕ → X → ℂ) (t : ℕ) :=
  1/2 + boost f t * |(LateSign.triangle f t t).im| / Real.sqrt 3

theorem formula (c : Coordinates f n w a b z) (p : 0 < j) (e : j < n+1) :
    1/2 + |signed (list f (n+1) j)|/Real.sqrt 3 = score f (n+1) := by
  rw [score,boost,← c.first,show 1-a^2 = b^2 by linarith [c.law.norm],correction c p e,
    abs_mul,abs_of_nonneg (by positivity : (0:ℝ) ≤ 1+b^2/9)]

theorem better (c : Coordinates f n w a b z) (q : Witness f (n+1)) :
    1/2 + |(LateSign.triangle f (n+1) (n+1)).im|/Real.sqrt 3 < score f (n+1) := by
  have k := (LastForm.interior c q.2).2.1
  rw [score,boost,← c.first,show 1-a^2=b^2 by linarith [c.law.norm]]
  rw [add_lt_add_iff_left,div_lt_div_iff_of_pos_right (by positivity : 0 < Real.sqrt 3)]
  exact lt_mul_of_one_lt_left (abs_pos.mpr q.2) (lt_add_of_pos_right _ (by positivity))

end ClockNetwork.FiveDates
end

-- ClockFiveDatesSeparation.lean

/-!
For every maximally delayed pure clock in dimension at least three a single conserved five-port effect strictly outperforms every triple in the first window.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.FiveDates
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open BinarySign (op mat)
open CycleProbe (omega)
open UnitaryAverage (BasisChange)
open scoped ComplexConjugate Matrix
variable {X Y : Type} [Fintype X] [Fintype Y]
variable {U V : Mat X} {x y : X → ℂ} {z w : ℂ}
variable {f g : ℕ → X → ℂ} {a b : ℝ} {n m i j k t d : ℕ}
local instance (priority := 2000) : DecidableEq (Fin 5) :=
  fun i j => Classical.propDecidable (i=j)
variable {r s : Fin 5 → X → ℂ}
variable {M : Operator (Fin 5 → X)}
open SignWindow (Orbit lag)
open LastWindow (Coordinates Witness Gap)
open LateSign (echo)
variable {l : ℕ}

def Dominates (f : ℕ → X → ℂ) (t : ℕ) :=
  ∀ l i j k, i ∈ Set.Icc l (l+2*t) → j ∈ Set.Icc l (l+2*t) → k ∈ Set.Icc l (l+2*t) →
    LastSignal.success f i j k < score f t

theorem dominates (c : Coordinates f n w a b z) (q : Witness f (n+1)) :
    Dominates f (n+1) := by
  intro l i j k hi hj hk
  apply lt_of_le_of_lt _ (better c q)
  rw [LastSignal.success,LastSignal.placement c.source q.1 (by omega) hi hj hk]
  split
  · exact le_rfl
  exact add_le_add le_rfl (div_le_div_of_nonneg_right (abs_nonneg _) (by positivity))

theorem five (u : Orbit f) (v : Orbit g) (h : Mirror f g) (d : Fintype.card X = t+1)
    (q : Witness f t) (p : 0 < j) (e : j < t) :
    Dominates f t ∧ ∃ M, Fits M ∧ ∀ U, BasisChange U →
      RayFrame.chance M (list f t j) (list g t j) U = score f t := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show t ≠ 0 by omega)
  obtain ⟨_,_,_,_,c⟩ := LastWindow.model u d.le q.1
  refine ⟨dominates c q,?_⟩
  rw [← formula c p e]
  exact reader (normal u _ _) (normal v _ _) (mirror h _ _) (sparse u q.1 p e)

theorem clock (h : BasisChange U) (e : dot x x = 1) (d₀ : Fintype.card X = d) (p : 3 ≤ d)
    (q : ∀ m, SignWindow.Direction U x m ↔ 2*d-1 ≤ m) (w : 0 < j) (y : j < d-1) :
    let t := d-1
    let f := SignWindow.run U x
    let g := SignWindow.run Uᴴ x
    (Function.Injective (plan t j) ∧ ∀ i, plan t j i ≤ 2*t) ∧ Dominates f t ∧
      ∃ M, Fits M ∧ ∀ V, BasisChange V →
        RayFrame.chance M (list f t j) (list g t j) V = score f t :=
  ⟨inside w y,five (SignWindow.clock h e) (SignWindow.opposite h e) (SignWindow.mirror h e)
    (by omega) ((LastWindow.threshold h e d₀ (by omega)).mp q) w y⟩

end ClockNetwork.FiveDates
end

-- ClockFiveDatesShell.lean

/-!
On independent stationary pairs the advantage survives any common real start. At each start every unrestricted triple test has a strictly worse permitted frame.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.FiveDates
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open BinarySign (op mat)
open CycleProbe (omega)
open UnitaryAverage (BasisChange)
open scoped ComplexConjugate Matrix
variable {X Y : Type} [Fintype X] [Fintype Y]
variable {U V : Mat X} {x y : X → ℂ} {z w : ℂ}
variable {f g : ℕ → X → ℂ} {a b : ℝ} {n m i j k t d : ℕ}
local instance (priority := 2000) : DecidableEq (Fin 5) :=
  fun i j => Classical.propDecidable (i=j)
variable {r s : Fin 5 → X → ℂ}
variable {M : Operator (Fin 5 → X)}
open SignWindow (Orbit lag)
open LastWindow (Coordinates Witness Gap)
open LateSign (echo)
variable {l : ℕ}

open ShellSign (record dates outcome)
open UnitaryClock (Model total)

theorem encoded {B : Matrix Y X ℂ} (h : FrameShell.Iso B)
    (u : Normal r) (v : Normal s) (k : Mirror r s) (p : Sparse r) :
    ∃ M, Fits M ∧ ∀ V, BasisChange V →
      RayFrame.chance M (record B r) (record B s) V = 1/2 + |signed r|/Real.sqrt 3 := by
  have a : Sparse (record B r) := by
    constructor <;> simp only [ShellSign.record,ShellSign.inner h,p.a,p.b,p.c,p.d]
  have b : Mirror (record B r) (record B s) := fun i j => by
    simp only [ShellSign.record,ShellSign.inner h,k _ _]
  have l : signed (record B r) = signed r := by
    simp only [signed,triangle,chain,ShellSign.record,ShellSign.inner h]
  rw [← l]
  exact reader (ShellSign.normal h u) (ShellSign.normal h v) b a

def Achievable (C : Model U) (x : X → ℂ) (t j : ℕ) (v : ℝ) :=
  let D := dates (plan t j)
  ∃ M, Fits M ∧ ∀ τ W, BasisChange W → outcome C x D (-D) M τ W = v

theorem physical (u : BasisChange U) (e : dot x x = 1) (C : Model U)
    (c : Coordinates (SignWindow.run U x) n w a b z) (q : Gap (SignWindow.run U x) (n+1))
    (p : 0 < j) (h : j < n+1) :
    Achievable C x (n+1) j (score (SignWindow.run U x) (n+1)) := by
  have r := SignWindow.clock u e
  obtain ⟨M,k,m⟩ := encoded (UnitaryClock.encoded C)
    (normal r (n+1) j) (normal (SignWindow.opposite u e) _ _)
    (mirror (SignWindow.mirror u e) _ _) (sparse r q p h)
  refine ⟨M,k,fun τ W y => ?_⟩
  rw [ShellSign.actual,ShellSign.positive,ShellSign.negative,ShellSign.score,← formula c p h]
  exact m _ (UnitaryAverage.compose y (UnitaryClock.shift _ τ))

local instance (priority := 2000) : DecidableEq (Fin 3) :=
  fun i j => Classical.propDecidable (i=j)

def DefeatsTriples (C : Model U) (x : X → ℂ) (t : ℕ) (v : ℝ) :=
  ∀ l i j k, i ∈ Set.Icc l (l+2*t) → j ∈ Set.Icc l (l+2*t) → k ∈ Set.Icc l (l+2*t) →
    let D := dates (LastSignal.calendar i j k)
    ∀ M, Effect M → ∀ τ, ∃ W, ShellSign.Allowed (total C) W ∧ outcome C x D (-D) M τ W < v

theorem separation (u : BasisChange U) (e : dot x x = 1) (C : Model U)
    (d₀ : Fintype.card X = d) (p : 3 ≤ d)
    (q : ∀ m, ShellSign.window C x m ↔ 2*d-1 ≤ m) :
    let t := d-1
    let v := score (SignWindow.run U x) t
    DefeatsTriples C x t v ∧ ∀ j, 0 < j → j < t → Achievable C x t j v := by
  have r := (LastWindow.shell u e C d₀ (by omega)).mp q
  obtain ⟨n,k⟩ := Nat.exists_eq_succ_of_ne_zero (show d-1 ≠ 0 by omega)
  rw [k] at r
  dsimp only
  rw [k]
  obtain ⟨_,_,_,_,c⟩ := LastWindow.model (SignWindow.clock u e) (by omega) r.1
  refine ⟨?_,fun _ a b => physical u e C c r.1 a b⟩
  intro l i j y a b g D M m τ
  obtain ⟨W,x,t⟩ := (LastSignal.physical C e i j y).2 M m τ
  exact ⟨W,x,t.trans_lt (dominates c r l i j y a b g)⟩

end ClockNetwork.FiveDates
end

-- ClockFiveDatesBenchmark.lean

/-!
At either optimum for the three-port problem the extra two dates beat the universal three-port ceiling. The six-dimensional separation is exact.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.FiveDates
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open BinarySign (op mat)
open CycleProbe (omega)
open UnitaryAverage (BasisChange)
open scoped ComplexConjugate Matrix
variable {X Y : Type} [Fintype X] [Fintype Y]
variable {U V : Mat X} {x y : X → ℂ} {z w : ℂ}
variable {f g : ℕ → X → ℂ} {a b : ℝ} {n m i j k t d : ℕ}
local instance (priority := 2000) : DecidableEq (Fin 5) :=
  fun i j => Classical.propDecidable (i=j)
variable {r s : Fin 5 → X → ℂ}
variable {M : Operator (Fin 5 → X)}
open SignWindow (Orbit lag)
open LastWindow (Coordinates Witness Gap)
open LateSign (echo)
variable {l : ℕ}

def benchmark (d : ℕ) := 1/2 + (1+2/((d:ℝ)+2)/9)*LateSign.peak d / Real.sqrt 3

theorem benchmark_value (u : BasisChange U) (e : dot x x = 1)
    (k : Fintype.card X = n+2) (h : LastForm.Top U x n) :
    score (SignWindow.run U x) (n+1) = benchmark (n+2) := by
  rw [score,boost,h.2,(h.shape u e k).1,benchmark,LateSign.stay,
    Real.sq_sqrt (by positivity)]
  have y : 1-((n+2:ℕ):ℝ)/(((n+2:ℕ):ℝ)+2)=2/(((n+2:ℕ):ℝ)+2) := by
    field_simp
    ring
  rw [y]

theorem above (p : 0 < d) : LastSignal.best d < benchmark d := by
  rw [LastSignal.best,benchmark,add_lt_add_iff_left,
    div_lt_div_iff_of_pos_right (by positivity : 0 < Real.sqrt 3)]
  exact lt_mul_of_one_lt_left (LastSignal.positive p) (lt_add_of_pos_right _ (by positivity))

theorem attained (d : ℕ) (p : 3 ≤ d) :
    ∃ (X : Type) (_ : Fintype X) (U : Mat X) (x : X → ℂ) (C : UnitaryClock.Model U),
      Fintype.card X = d ∧ BasisChange U ∧ dot x x = 1 ∧
      (∀ m, ShellSign.window C x m ↔ 2*d-1 ≤ m) ∧ LastSignal.best d < benchmark d ∧
      (∀ j, 0 < j → j < d-1 → Achievable C x (d-1) j (benchmark d)) := by
  obtain ⟨n,y⟩ := Nat.exists_eq_add_of_le (show 2 ≤ d by omega)
  have dn : d = n+2 := by omega
  rw [dn] at p ⊢
  obtain ⟨u,r,_⟩ := LastForm.representatives n
  obtain ⟨C⟩ := UnitaryClock.realize u
  have k := LateSign.size n
  have e := LateSign.ready n
  have h : ∀ m, ShellSign.window C (LateSign.start n) m ↔ 2*(n+2)-1 ≤ m := by
    intro m
    rw [ShellSign.integer C e]
    exact r.threshold u e k m
  refine ⟨_,_,_,_,C,k,u,e,h,above (by omega),?_⟩
  rw [← benchmark_value u e k r]
  exact (separation u e C k p h).2

theorem six : benchmark 6 = 1/2 + 37 * Real.sqrt 3 / 1024 ∧
    0.56258386707 < benchmark 6 ∧ benchmark 6 < 0.56258386708 := by
  have e := Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
  have h : benchmark 6 = 1/2 + 37 * Real.sqrt 3 / 1024 := by
    rw [benchmark,LateSign.six,add_right_inj]
    push_cast
    field_simp
    nlinarith
  rw [h]
  have p : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg _
  exact ⟨rfl,by nlinarith,by nlinarith⟩

end ClockNetwork.FiveDates
end

-- ClockBatchReadEffect.lean
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.BatchRead
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open BinarySign (mat op)
open scoped ComplexOrder MatrixOrder Matrix Kronecker ComplexConjugate
variable {X Y I J : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype J]
variable {T : Operator X} {M N : Operator Y} {A ρ : Mat X} {B σ : Mat Y}
variable {F : X → ℝ} {G : Y → ℝ}

theorem positive (g : Effect T) : (mat T).PosSemidef := by
  constructor
  · ext i j
    exact (Abstain.herm g j i).symm
  intro x
  change 0 ≤ dot x (op (mat T) x)
  rw [BinarySign.recover,Complex.nonneg_iff]
  refine ⟨g.lower x,Eq.symm (Complex.conj_eq_iff_im.mp ?_)⟩
  rw [dual,← g.herm]

end ClockNetwork.BatchRead
end

-- ClockParityReadMean.lean
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.ParityRead
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection
open BinarySign (op mat)
open CycleProbe (changeBasis)
open UnitaryAverage (BasisChange Actions Fixed mixes)
open scoped Matrix ComplexOrder MatrixOrder Kronecker ComplexConjugate Matrix.Norms.Frobenius
variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
variable {A B C D U : Mat X} {K L M N V : Mat Y}
variable {E P : Operator X} {Q : Operator Y} {T : Operator (X × Y)}
variable {G : Set (Mat X)} {H : Set (Mat Y)} {a b : ℝ}

theorem hermitian (h : D.IsHermitian) (m : A ∈ mixes G D) : A.IsHermitian := by
  let S := {R : Mat X | Rᴴ = R}
  have c : IsClosed S := isClosed_eq continuous_id.matrix_conjTranspose continuous_id
  change A ∈ S
  apply closure_minimal _ c m
  apply convexHull_min
  · rintro _ ⟨U,_,rfl⟩
    change (changeBasis U D)ᴴ = changeBasis U D
    rw [changeBasis,Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose,h.eq,mul_assoc]
  intro R p B q u v _ _ _
  change (_ + _ : Mat X)ᴴ = _
  rw [Matrix.conjTranspose_add,Matrix.conjTranspose_smul,Matrix.conjTranspose_smul,
    star_trivial,star_trivial,show Rᴴ = R from p,show Bᴴ = B from q]

end ClockNetwork.ParityRead
end
