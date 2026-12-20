import Formal.ClockDateEdgesMatch

/-!
A single chosen matched energy level gives a rank-one projection. Every ideal date has equal population at that level, and the compression of its projection is precisely that population.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.DateEdges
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

def level (z : Z) : Mat Z := Matrix.diagonal fun i => if i = z then 1 else 0

theorem fixed (z : Z) : level z * level z = level z := by
  ext i j
  rw [level,Matrix.diagonal_mul]
  split <;> simp_all [Matrix.diagonal_apply]
  rintro rfl
  assumption

theorem state_level (z : Z) : State (level z) := by
  have e : (level z).IsHermitian := by
    unfold Matrix.IsHermitian
    ext i j
    simp [level,Matrix.diagonal_apply,eq_comm]
    split_ifs <;> simp_all
  refine ⟨(by simpa only [fixed] using DateRisk.form e),?_⟩
  simp [level,Matrix.trace_diagonal]

theorem select (A : Mat Z) (z i j : Z) :
    (A * level z * A) i j = A i z * A z j := by
  rw [Matrix.mul_apply]
  simp only [level,Matrix.mul_diagonal]
  simp [mul_ite,ite_mul]

def basis (d : ℕ) := DatePrecision.ideal d 1 d

theorem single_level (o i : Fin d) (x y : Site d) :
    basis d i x (o,o) * basis d i (o,o) y = (d:ℂ)⁻¹ * basis d i x y := by
  let z := ExchangeRead.phase (localClock d) (DatePrecision.date i)
  let w := BandClock.atom d 0
  have e (s t : Site d) :
      basis d i s t = z s * ((d:ℂ)⁻¹ * (w s * conj (w t))) * conj (z t) := by
    change rotate z (band d 1) s t = _
    simp [rotate,band,BandClock.amount,ray,Matrix.vecMulVec_apply,
      Complex.real_smul,w]
  have q : w (o,o) = 1 := by unfold w; rw [BandClock.diagonal,pow_zero]
  have t : z (o,o) * conj (z (o,o)) = 1 := unit_cancel (fun _ => ToneRead.unit _) (o,o)
  rw [e,e,e,q,map_one]
  linear_combination z x * (d:ℂ)⁻¹ ^ 2 * w x * conj (w y) * conj (z y) * t

end ClockNetwork.DateEdges
