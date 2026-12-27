import Direction.Vectors

-- ClockApparatusEffect.lean
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Apparatus
open Readout Resonance Register

variable {X Y : Type} [Fintype X] [Fintype Y]

def mean (M : Operator X) (u : X → ℂ) := (dot u (M u)).re

structure Effect (M : Operator X) : Prop where
  herm : SymmetricOp M
  lower : ∀ u, 0 ≤ mean M u
  upper : ∀ u, mean M u ≤ weight u

variable {M : Operator X} (f : Effect M) (u : X → ℂ)

omit f in
theorem re_sq (v : X → ℂ) : (dot u v).re ^ 2 ≤ weight u * weight v := by
  have a := Readout.cauchy u v
  rw [Complex.normSq_apply] at a
  nlinarith only [a,sq_nonneg (dot u v).im]

end ClockNetwork.Apparatus
end

-- ClockApparatusProduct.lean
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Apparatus
open Readout Resonance Register

variable {X Y : Type} [Fintype X] [Fintype Y]

open Selection
open scoped ComplexConjugate

def product (u : X → ℂ) (r : Y → ℂ) (z : X × Y) := u z.1*r z.2

variable (u v : X → ℂ) (r w : Y → ℂ)

variable (H : Operator X) (R : Operator Y) (e f : ℝ)

end ClockNetwork.Apparatus
end

-- ClockApparatusCompression.lean
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Apparatus
open Readout Resonance Register

variable {X Y : Type} [Fintype X] [Fintype Y]

open Selection

theorem equal (u v : X → ℂ) (h : ∀ w, (dot w u).re = (dot w v).re) : u = v := by
  apply sub_eq_zero.mp
  apply (weight_zero (u-v)).mp
  rw [← Complex.ofReal_re (weight _),← dot_self,dot_sub_r,Complex.sub_re,h,sub_self]

end ClockNetwork.Apparatus
end

-- ClockApparatusPullback.lean
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Apparatus
open Readout Resonance Register

variable {X Y : Type} [Fintype X] [Fintype Y]

open Offset
variable (V : Offset.Map X Y) (T : Operator Y)

def pullback : Operator X := (back V).comp (T.comp V)

theorem pull_form (u v : X → ℂ) : dot u (pullback V T v) = dot (V u) (T (V v)) :=
  pairing ..

theorem pulled_effect (v : ∀ u, weight (V u) = weight u) (h : Effect T) :
    Effect (pullback V T) := by
  constructor
  · intro u w
    rw [pull_form,← dual w (pullback V T u),pull_form,dual,h.herm]
  · intro u
    rw [mean,pull_form]
    exact h.lower _
  intro u
  rw [mean,pull_form,← v u]
  exact h.upper _

end ClockNetwork.Apparatus
end

-- ClockReservoirBasis.lean
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Reservoir
open Readout Resonance Register Offset Apparatus

variable {X I Y Z : Type} [Fintype X] [Fintype I] [Fintype Y] [Fintype Z] [DecidableEq I]

structure Basis (H : Operator X) (I : Type) [Fintype I] [DecidableEq I]
    extends Family I X where
  energy : I → ℝ
  eigen : ∀ i, Eigen H (energy i) (vec i)
  full : ∀ u, expand vec (toFamily.coefficients u) = u

variable {H : Operator X} (B : Basis H I)
def component (u : X → ℂ) := B.toFamily.coefficients u
def synth : Offset.Map I X where
  toFun := expand B.vec
  map_add' u v := funext fun x => by simp [expand,add_mul,sum_add_distrib]
  map_smul' a u := funext fun x => by simp [expand,mul_sum,mul_assoc]

theorem decode (u : X → ℂ) : synth B (component B u) = u := B.full u
theorem unitary (u v : I → ℂ) : dot (synth B u) (synth B v) = dot u v :=
  B.toFamily.coordinates v u
theorem parseval (u v : X → ℂ) : dot (component B u) (component B v) = dot u v := by
  rw [← unitary B,decode,decode]

theorem diagonalize (u : X → ℂ) (i : I) :
    component B (H u) i = (B.energy i:ℂ) * component B u i := by
  have c : H u = expand B.vec (fun i => component B u i * B.energy i) := by
    rw [← apply_expansion _ _ H B.energy B.eigen,show expand B.vec (component B u) = u from B.full u]
  rw [c,mul_comm]
  exact B.toFamily.component _ i

theorem norm_synth (u : I → ℂ) : weight (synth B u) = weight u := by
  apply Complex.ofReal_injective
  rw [← dot_self,unitary,dot_self]

end ClockNetwork.Reservoir
end

-- ClockReservoirSpectrum.lean
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Reservoir
open Readout Resonance Register Offset Apparatus

variable {X I Y Z : Type} [Fintype X] [Fintype I] [Fintype Y] [Fintype Z] [DecidableEq I]

open scoped InnerProductSpace ComplexConjugate
def pack (X : Type) := WithLp.linearEquiv 2 ℂ (X → ℂ)

theorem inner_dot (u v : EuclideanSpace ℂ X) :
    ⟪u,v⟫_ℂ = dot (pack X u) (pack X v) := by
  rw [PiLp.inner_apply,dot]
  refine sum_congr rfl fun i _ => ?_
  change v i * conj (u i) = conj (u i) * v i
  rw [mul_comm]

def represent (H : Operator X) :=
  (pack X).symm.toLinearMap.comp (H.comp (pack X).toLinearMap)

theorem represent_eq (H : Operator X) (u : EuclideanSpace ℂ X) :
    pack X (represent H u) = H (pack X u) := (pack X).apply_symm_apply _

theorem symmetric {H : Operator X} (s : SymmetricOp H) :
    LinearMap.IsSymmetric (represent H) := by
  intro u v
  rw [inner_dot,inner_dot,represent_eq,represent_eq,s]

def energyBasis {H : Operator X} (s : SymmetricOp H) : Basis H (Fin (Fintype.card X)) where
  vec i := pack X ((symmetric s).eigenvectorBasis finrank_euclideanSpace i)
  orth i j := (inner_dot _ _).symm.trans
    (orthonormal_iff_ite.mp ((symmetric s).eigenvectorBasis finrank_euclideanSpace).orthonormal i j)
  energy := (symmetric s).eigenvalues finrank_euclideanSpace
  eigen i := by
    rw [Eigen,← represent_eq,(symmetric s).apply_eigenvectorBasis,map_smul]
    rfl
  full u := by
    let F := (symmetric s).eigenvectorBasis finrank_euclideanSpace
    have z := congrArg (pack X) (F.sum_repr ((pack X).symm u))
    simp only [map_sum,map_smul,F.repr_apply_apply,inner_dot,LinearEquiv.apply_symm_apply] at z
    rw [expand_eq]
    exact z

end ClockNetwork.Reservoir
end

-- ClockGroupedProject.lean
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Grouped
open Readout Resonance Register Offset Apparatus

variable {X I Y Z : Type} [Fintype X] [Fintype I] [Fintype Y] [Fintype Z] [DecidableEq I]

open Reservoir Selection
variable {K : Operator X} (B : Reservoir.Basis K I)

theorem coeff_eq {u v : X → ℂ} (h : ∀ i, component B u i = component B v i) : u=v := by
  rw [← Reservoir.decode B u,← Reservoir.decode B v,funext h]

variable (t : ℝ) (u : X → ℂ)

end ClockNetwork.Grouped
end

-- ClockGroupedTensor.lean
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Grouped
open Readout Resonance Register Offset Apparatus

variable {X I Y Z : Type} [Fintype X] [Fintype I] [Fintype Y] [Fintype Z]

open Selection

theorem dot_sum_left (f : I → X → ℂ) (v : X → ℂ) :
    dot (∑ i, f i) v = ∑ i, dot (f i) v := by
  rw [← dual,dot_sum_r,map_sum]
  simp only [dual]

end ClockNetwork.Grouped
end

-- ClockGroupedInner.lean
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Grouped
open Readout Resonance Register Offset Apparatus

variable {X I Y Z : Type} [Fintype X] [Fintype I] [Fintype Y] [Fintype Z]

open Selection

omit [Fintype I] in
theorem mixed_form (V : Offset.Map Y Z) (h : ∀ u, weight (V u) = weight u)
    (u v : Y → ℂ) : dot (V u) (V v) = dot u v := by
  have f (c : ℂ) :
      c*dot (V u) (V v)+starRingEnd ℂ c*dot (V v) (V u) =
      c*dot u v+starRingEnd ℂ c*dot v u := by
    have g : dot (V (u-c • v)) (V (u-c • v)) = dot (u-c • v) (u-c • v) := by
      rw [dot_self,dot_self,h]
    simp only [map_sub,map_smul,dot_sub_r,dot_sub_l,dot_scale_r,dot_scale_l] at g
    simp only [dot_self,h u,h v] at g
    linear_combination -g
  have a := f 1
  have b := f Complex.I
  rw [map_one] at a
  rw [Complex.conj_I] at b
  linear_combination (norm := ring_nf) a / 2 - Complex.I * b / 2
  rw [Complex.I_sq]
  ring

end ClockNetwork.Grouped
end

-- ClockStorageQuestion.lean
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Storage
open Readout Resonance Register Offset Apparatus

variable {X I Y Z : Type} [Fintype X] [Fintype I] [Fintype Y] [Fintype Z]

open Selection
structure Sharp (P : Operator X) : Prop where
  herm : SymmetricOp P
  twice : ∀ u, P (P u) = P u

theorem diff (x y : X → ℂ) :
    weight (x-y) = weight x - 2*(dot y x).re + weight y := by
  have e := congrArg Complex.re (dot_self (x-y))
  rw [dot_sub_r,dot_sub_l,dot_sub_l,dot_self,dot_self,← dual y x] at e
  simp only [Complex.sub_re,Complex.ofReal_re,Complex.conj_re] at e
  linarith only [e]

namespace Sharp
variable {P : Operator X} (h : Sharp P) (u : X → ℂ)
include h
theorem form : dot u (P u) = (weight (P u):ℂ) := by
  rw [← dot_self,← h.herm,h.twice]

theorem probability : mean P u = weight (P u) := by rw [mean,h.form,Complex.ofReal_re]
theorem split : weight (P u) + weight (u-P u) = weight u := by
  rw [diff,← h.herm,h.form,Complex.ofReal_re]
  ring

end Sharp

end ClockNetwork.Storage
end

-- ClockStorageBinary.lean
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Storage
open Readout Resonance Register Offset Apparatus

variable {X I Y Z : Type} [Fintype X] [Fintype I] [Fintype Y] [Fintype Z]

open Reservoir Selection
variable {P F : Operator X} (b : Sharp P)

include b
theorem yes_effect : Effect P := by
  refine ⟨b.herm,fun u => ?_,fun u => ?_⟩
  · rw [b.probability]
    exact weight_nn _
  rw [b.probability]
  exact (le_add_of_nonneg_right (weight_nn _)).trans_eq (b.split u)

end ClockNetwork.Storage
end

-- ClockStationaryIsometry.lean
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Stationary
open Readout Resonance Register Offset Apparatus Grouped

variable {X I Y Z : Type} [Fintype X] [Fintype I] [Fintype Y] [Fintype Z]
variable {H P : Operator X}

open Selection
variable (V : Offset.Map X Y) (h : ∀ u, weight (V u) = weight u)

theorem reverse (v : Y → ℂ) (u : X → ℂ) :
    dot (back V v) u = dot v (V u) := by
  rw [← dual,Offset.pairing,dual]

include h
theorem decode (u : X → ℂ) : back V (V u) = u := by
  apply Apparatus.equal
  intro w
  rw [Offset.pairing,mixed_form V h]

theorem contraction (v : Y → ℂ) : weight (back V v) ≤ weight v := by
  have e := Apparatus.re_sq (V (back V v)) v
  rw [← Offset.pairing,dot_self,Complex.ofReal_re,h,sq] at e
  rcases (weight_nn (back V v)).eq_or_lt with m|m
  · rw [← m]; exact weight_nn _
  exact le_of_mul_le_mul_left e m

omit h in
def lift (M : Operator X) : Operator Y := V.comp (M.comp (back V))

omit h in
theorem lifted_form (M : Operator X) (u v : Y → ℂ) :
    dot u (lift V M v) = dot (back V u) (M (back V v)) := (reverse V _ _).symm

theorem lifted_effect {M : Operator X} (m : Effect M) : Effect (lift V M) := by
  constructor
  · intro u v
    rw [lifted_form,← dual v (lift V M u),lifted_form,m.herm,dual]
  · intro u
    rw [mean,lifted_form]
    exact m.lower _
  intro u
  rw [mean,lifted_form]
  exact (m.upper _).trans (contraction V h _)

end ClockNetwork.Stationary
end

-- ClockDensityCharacters.lean
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Density
open Readout Resonance Register Offset Apparatus Grouped

open Storage

variable {Y : Type} [Fintype Y] {ω : Y → ℝ}
open scoped ComplexConjugate

theorem mod_one (x t : ℝ) : ‖rotation x t‖ = 1 := Complex.norm_exp_ofReal_mul_I _

theorem add (x y t : ℝ) : rotation (x+y) t = rotation x t * rotation y t := by
  simp only [rotation,add_mul,Complex.ofReal_add,Complex.exp_add]

theorem power (x t : ℝ) (n : ℕ) : rotation x t ^ n = rotation (n*x) t := by
  rw [rotation,rotation,← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

end ClockNetwork.Density
end

-- ClockToneReadSpin.lean
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.ToneRead
open Readout Resonance Register Offset Apparatus Grouped

open Real
open scoped ComplexConjugate
variable {x y r β t δ ε : ℝ} {p q n : ℕ} {z : ℂ} {f j : Bool}

def spin (x : ℝ) := rotation x 1

theorem unit (x : ℝ) : ‖spin x‖ = 1 := Density.mod_one _ _
theorem add (x y : ℝ) : spin (x+y) = spin x * spin y := Density.add ..
theorem conj_spin (x : ℝ) : conj (spin x) = spin (-x) := flip_time ..
theorem power (x : ℝ) (n : ℕ) : spin x ^ n = spin (n*x) := Density.power ..
theorem components (x : ℝ) : (spin x).re = cos x ∧ (spin x).im = sin x := by
  simp only [spin,rotation,mul_one,Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im,
    and_self]

end ClockNetwork.ToneRead
end

-- ClockToneReadDisk.lean
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.ToneRead
open Readout Resonance Register Offset Apparatus Grouped

open Real
open scoped ComplexConjugate
variable {x y r β t δ ε : ℝ} {p q n : ℕ} {z : ℂ} {f j : Bool}

theorem polar (z : ℂ) : (‖z‖:ℂ) * spin z.arg = z := by
  simpa only [spin,rotation,mul_one] using Complex.norm_mul_exp_arg_mul_I z

end ClockNetwork.ToneRead
end
