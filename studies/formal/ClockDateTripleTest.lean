import Formal.ClockDateTripleContrast

/-!
Resolve the difference of two pure states as t times the difference of two projections. The positive projection is sharp and commutes with every common Hamiltonian.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.DateTriple
open Readout Resonance Register Offset Apparatus Grouped

open EnergyShell BinaryStates BinaryPurity Selection Witness
open BinarySign (op mat)
open scoped ComplexConjugate ComplexOrder MatrixOrder
variable {Z I : Type} [Fintype Z] [Fintype I] {P U : I → Mat Z}
variable {A B H ρ σ : Mat Z} {i j : I} {T : Operator Z}
variable {c : ℝ} {M : I → Operator Z}
open DateReader (base Flat Legal)
open DateRisk (best)
open BandClock (band Site localClock)
variable {d n : ℕ} {x y u v w α β η : ℝ}
variable {D K W J : Mat Z} {F : Z → ℝ}
open DateEdges (basis level scale swing small special input dates)
variable {i j k : Fin d} {o : Fin d}
variable {q a : ℝ}
variable {l m r : Fin (n+1)}

variable {t : ℝ}

theorem symmetric (h : D.IsHermitian) (t : ℝ) : (plus D t).IsHermitian := by
  unfold Matrix.IsHermitian plus
  rw [Matrix.conjTranspose_smul,Matrix.conjTranspose_add,Matrix.conjTranspose_mul,
    Matrix.conjTranspose_smul,h.eq,star_trivial,star_trivial]

theorem valid (h : D.IsHermitian) (u : 0 < t) (e : D*D*D = t^2 • D) :
    (plus D t).PosSemidef := by
  have a := DateRisk.form (symmetric h t)
  rwa [projects u e] at a

theorem total (u : 0 < t) (r : D.trace.re = 0)
    (s : (D*D).trace.re = 2*t^2) :
    (plus D t).trace.re = 1 := by
  rw [plus,Matrix.trace_smul,Matrix.trace_add,Matrix.trace_smul,Complex.real_smul,
    Complex.re_ofReal_mul,Complex.add_re,Complex.real_smul,Complex.re_ofReal_mul,
    r,s,mul_zero,add_zero,inv_mul_cancel₀ (by positivity)]

theorem dominates (h : D.IsHermitian) (u : 0 < t) (e : D*D*D = t^2 • D) :
    (t • plus D t - D).PosSemidef := by
  have b : (-D)*(-D)*(-D)=t^2 • (-D) := by simp [e]
  have k := (valid h.neg u b).smul u.le
  have g : t • plus D t - D = t • plus (-D) t := by
    rw [plus,plus,neg_mul_neg,smul_neg,← sub_eq_zero,sub_right_comm,
      ← smul_sub,← smul_sub]
    have f : D * D + t • D - (D * D + -(t • D)) = (t+t) • D := by module
    rw [f,smul_smul,smul_smul,show t * (2*t^2)⁻¹ * (t+t) = 1 by field_simp;ring,
      one_smul,sub_self]
  rwa [g]

theorem criterion (h : D.IsHermitian) (u : 0 < t) (e : D*D*D = t^2 • D)
    (r : D.trace.re = 0) (s : (D*D).trace.re = 2*t^2) :
    let V := op (plus D t)
    Storage.Sharp V ∧ probability V D = t ∧
      (∀ H, Commute H D → Commute H (mat V)) ∧
      ∀ T, Effect T → probability T D ≤ t := by
  refine ⟨⟨BinarySign.symmetric (symmetric h t),fun v => ?_⟩,?_,?_,?_⟩
  · rw [op,← Matrix.toLin'_mul_apply,projects u e]
  · rw [probability,op,LinearMap.toMatrix'_toLin',eigen u e,Matrix.trace_smul,
      Complex.real_smul,Complex.re_ofReal_mul,total u r s,mul_one]
  · intro H a
    rw [BinarySign.matrix]
    exact ((a.mul_right a).add_right (a.smul_right _)).smul_right _
  intro T a
  have x := (Frozen.interval (dominates h u e) a).1
  rw [probability,mul_sub,Matrix.mul_smul,Matrix.trace_sub,Matrix.trace_smul,
    Complex.sub_re,Complex.real_smul,Complex.re_ofReal_mul,sub_nonneg] at x
  exact x.trans ((mul_le_mul_of_nonneg_left (Frozen.interval (valid h u e) a).2 u.le).trans_eq
    (by rw [total u r s,mul_one]))

end ClockNetwork.DateTriple
