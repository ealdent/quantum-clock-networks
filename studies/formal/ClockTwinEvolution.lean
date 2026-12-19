import Formal.ClockTwinGenerator

/-!
A continuous orbit through every conditional density matrix.
Entry by entry it satisfies the von Neumann equation with the
original clock Hamiltonian. Its existence does not select a unique
interpolation from finitely many samples.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Resonance
open Token Circle

variable {n q : ℕ} [NeZero n] [Fact (2 < n)] [NeZero q]

open scoped ComplexConjugate
open Complex (I)
def rotation (d τ : ℝ) := Complex.exp (↑(d*τ) * I)
def phaseAt (n : ℕ) [NeZero n] [Fact (2 < n)] (τ : ℝ) :=
  (amplitude n:ℂ) * rotation (spacing n) τ

def orbit (b : Bool) (n q : ℕ) [NeZero n] [Fact (2 < n)] (τ : ℝ) :=
  state (rest n q) (travel b n q) (phaseAt n τ)

theorem flip_time (d τ : ℝ) : conj (rotation d τ) = rotation (-d) τ := by
  rw [rotation,rotation,← Complex.exp_conj,map_mul,Complex.conj_I,Complex.conj_ofReal,
    neg_mul,Complex.ofReal_neg,neg_mul,mul_neg]

theorem rotate_derivative (d τ : ℝ) :
    HasDerivAt (rotation d) (I * d * rotation d τ) τ := by
  have g := ((((hasDerivAt_id' τ).const_mul d).ofReal_comp).mul_const I).cexp
  convert g using 1
  simp only [rotation,mul_one,Complex.ofReal_mul]
  ring

theorem drift (τ : ℝ) :
    HasDerivAt (phaseAt n) (I * spacing n * phaseAt n τ) τ := by
  unfold phaseAt
  convert (rotate_derivative (spacing n) τ).const_mul (amplitude n:ℂ) using 1
  ring

theorem reverse_drift (τ : ℝ) :
    HasDerivAt (fun t => conj (phaseAt n t)) (-I * spacing n * conj (phaseAt n τ)) τ := by
  simp only [phaseAt,map_mul,Complex.conj_ofReal,flip_time]
  convert (rotate_derivative (-spacing n) τ).const_mul (amplitude n:ℂ) using 1
  rw [Complex.ofReal_neg]
  ring

variable (b : Bool) (e : (n:ZMod q) ≠ 0)
include e

theorem evolution (τ : ℝ) (x y : Basis n q) :
    HasDerivAt (fun t => orbit b n q t x y)
      (-I * bracket (orbit b n q τ) x y) τ := by
  let g := rest n q
  let h := travel b n q
  have k := ((drift (n:=n) τ).mul_const (projector g h x y)).const_add
    (projector g g x y + projector h h x y)
  have p := (k.add ((reverse_drift (n:=n) τ).mul_const (projector h g x y))).div_const 2
  rw [orbit,generator b e]
  convert p using 1
  unfold g h
  ring

end ClockNetwork.Resonance
