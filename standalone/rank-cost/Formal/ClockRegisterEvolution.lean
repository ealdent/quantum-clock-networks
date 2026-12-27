import Formal.ClockRegisterRead
import Formal.ClockMirrorOrbit

/-!
An explicit solution of the Schrödinger equation for any
superposition of energy eigenstates. Norm preservation can
also be checked directly for the clock families.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Register
open Readout Resonance

variable {X : Type} [Fintype X] {d : ℕ} [NeZero d]

open scoped ComplexConjugate
open Complex (I)
variable {K : Type} [Fintype K]
def run (v : K → X → ℂ) (r : K → ℝ) (c : K → ℂ) (τ : ℝ) :=
  expand v (fun k => c k * rotation (-(r k)) τ)

def Schrodinger (G : Operator X) (u : ℝ → X → ℂ) :=
  ∀ τ x, HasDerivAt (fun s => u s x) (-I * G (u τ) x) τ

variable (v : K → X → ℂ) (r : K → ℝ) (c : K → ℂ)

omit [Fintype X] in
theorem at_zero : run v r c 0 = expand v c := by
  simp [run,rotation]

omit [Fintype X] in
theorem solves (G : Operator X) (h : ∀ k, Eigen G (r k) (v k)) :
    Schrodinger G (run v r c) := by
  intro τ x
  have p (k : K) : HasDerivAt (fun t => c k * rotation (-r k) t * v k x)
      (-I * (c k * rotation (-r k) τ * (r k:ℂ) * v k x)) τ := by
    convert ((rotate_derivative (-r k) τ).const_mul (c k)).mul_const (v k x) using 1
    rw [Complex.ofReal_neg]; ring
  unfold run
  rw [apply_expansion v _ G r h,expand,mul_sum]
  exact HasDerivAt.fun_sum (u:=univ) (fun k _ => p k)

theorem preserves [DecidableEq K] (B : Family K X) (τ : ℝ) :
    weight (run B.vec r c τ) = weight c := by
  have h (k : K) : Complex.normSq (rotation (-r k) τ) = 1 := by
    apply Complex.ofReal_injective
    rw [← Complex.mul_conj,rotation_unit,Complex.ofReal_one]
  apply Complex.ofReal_injective
  rw [← dot_self,run,B.coordinates,dot_self]
  simp only [weight,map_mul,h,mul_one]

def pathAt (B : Family (ZMod d) X) (r : ZMod d → ℝ) :=
  run B.vec r (fun _ => amp d)

theorem path_unit (B : Family (ZMod d) X) (r : ZMod d → ℝ) (τ : ℝ) :
    weight (pathAt B r τ) = 1 := by
  rw [pathAt,preserves]
  simp only [weight,amp_unit,sum_const,card_univ,ZMod.card,nsmul_eq_mul,
    mul_one_div_cancel (by exact_mod_cast NeZero.ne d : (d:ℝ) ≠ 0)]

def DensityRun (G : Operator X) (D : ℝ → Twin X) :=
  ∀ τ x y, HasDerivAt (fun s => D s x y) (-I * (G (fun z => D τ z y) x -
    conj (G (fun z => conj (D τ x z)) y))) τ

theorem derivative_conj {v : ℝ → ℂ} {c : ℂ} {τ : ℝ} (h : HasDerivAt v c τ) :
    HasDerivAt (fun t => conj (v t)) (conj c) τ :=
  Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt τ h

omit [Fintype X] in
theorem projector_run (G : Operator X) (u : ℝ → X → ℂ) (h : Schrodinger G u) :
    DensityRun G (fun τ => projector (u τ) (u τ)) := by
  intro τ x y
  have k (v : X → ℂ) (z : X) : (fun i => projector v v i z) = conj (v z) • v :=
    funext fun _ => mul_comm ..
  have l (v : X → ℂ) (z : X) : (fun i => conj (projector v v z i)) = conj (v z) • v := by
    funext i; simp [projector]
  rw [k,l,map_smul,map_smul,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul]
  convert (h τ x).mul (derivative_conj (h τ y)) using 1
  simp only [map_mul,map_neg,Complex.conj_I,starRingEnd_self_apply]
  ring

end ClockNetwork.Register
