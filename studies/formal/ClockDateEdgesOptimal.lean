import Formal.ClockDateEdgesStates

/-!
A common upper bound on all hypotheses is a dual certificate for minimum-error discrimination. In this family it matches a single projective reader.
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

theorem dual (w : W.PosSemidef) (b : B.IsHermitian) (p : 0 < α)
    (e : B * W * B = α • B) : (α • W - W*B*W).PosSemidef := by
  have v := w.mul_mul_conjTranspose_same (α • (1 : Mat Z) - W*B)
  rw [Matrix.conjTranspose_sub,Matrix.conjTranspose_mul,b.eq,w.isHermitian.eq,
    Matrix.conjTranspose_smul,Matrix.conjTranspose_one,star_trivial] at v
  have t : (α • (1 : Mat Z) - W*B)*W*(α • (1 : Mat Z) - B*W)
      = α • (α • W - W*B*W) := by
    have d : W*B*W*(B*W) = α • (W*B*W) := by
      calc
        _ = W*(B*W*B)*W := by simp only [mul_assoc]
        _ = _ := by rw [e,Matrix.mul_smul,Matrix.smul_mul]
    rw [sub_mul,Matrix.smul_mul,one_mul,sub_mul,mul_sub,mul_sub,d,
      Matrix.mul_smul,Matrix.mul_smul,mul_one,mul_one,Matrix.smul_mul,
      mul_assoc W B W]
    module
  rw [t] at v
  simpa only [inv_smul_smul₀ p.ne'] using v.smul (inv_nonneg.mpr p.le)

def cost (d : ℕ) (u v : ℝ) := (d:ℝ)*(1-(avg d u v)^2)

theorem each (h : Dials P J) (a : Amplitudes (Fintype.card I) u v)
    (p : 0 < avg (Fintype.card I) u v) (m : Reservoir.POVM M) (i : I) :
    probability (M i) (list P J u v i) ≤
      avg (Fintype.card I) u v * probability (M i) (scale P J u v) := by
  have t := dual (positive h a.plain a.peak) (h.states i).positive.isHermitian p
    (compress h u v i)
  have z := (Frozen.interval t (m.1 i)).1
  rw [probability,mul_sub,Matrix.mul_smul,Matrix.trace_sub,Matrix.trace_smul,
    Complex.sub_re,Complex.real_smul,Complex.re_ofReal_mul,sub_nonneg] at z
  exact z

theorem lower (h : Dials P J) (a : Amplitudes (Fintype.card I) u v)
    (p : 0 < avg (Fintype.card I) u v) (m : Reservoir.POVM M) :
    cost (Fintype.card I) u v ≤ DateReader.errors M (list P J u v) := by
  have t := sum_le_sum (s:=univ) fun i _ => each h a p m i
  rw [← mul_sum,DateRisk.mass m,total_scale h a.nonempty] at t
  simp only [DateReader.errors,DateReader.mistake,sum_sub_distrib,sum_const,
    card_univ,nsmul_eq_mul,mul_one,cost]
  linarith only [t]

end ClockNetwork.DateEdges
