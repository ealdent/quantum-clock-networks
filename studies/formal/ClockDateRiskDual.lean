import Formal.ClockDateRiskSuccess

/-!
For each outcome separate the sum B of the other projections and the unused part Q of the support. An operator square controls (B−Q)² without assuming these matrices commute.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.DateRisk
open Readout Resonance Register Offset Apparatus Grouped

open EnergyShell BinaryStates BinaryPurity Selection Witness
open BinarySign (op mat)
open scoped ComplexConjugate ComplexOrder MatrixOrder
variable {Z I : Type} [Fintype Z] [Fintype I] {P U : I → Mat Z}
variable {A B H ρ σ : Mat Z} {i j : I} {T : Operator Z}
variable {c : ℝ} {M : I → Operator Z}
open DateReader
variable {f g : ℝ → ℝ} {x y η : ℝ} {R K : Mat Z}

theorem below (b : B.PosSemidef) (s : B ≤ x^2 • (1 : Mat Z)) :
    (x^2 • B - B*B).PosSemidef := by
  have h : Commute B (x^2 • (1 : Mat Z) - B) :=
    ((Commute.one_right _).smul_right _).sub_right (Commute.refl B)
  have u := h.mul_nonneg b.nonneg (sub_nonneg.mpr s)
  rw [mul_sub,Matrix.mul_smul,mul_one] at u
  exact Matrix.nonneg_iff_posSemidef.mp u

theorem weighted (b : B.PosSemidef) (w : K.PosSemidef) (g : K*K = K) (p : 0 < x)
    (s : B ≤ x^2 • (1 : Mat Z)) :
    ((x*(1+x)) • B + (1+x) • K - (B-K)*(B-K)).PosSemidef := by
  have u := form (b.add (w.smul p.le)).isHermitian
  have t := (below b s).smul (show 0 ≤ 1+x by linarith)
  have v := (u.add t).smul (inv_nonneg.mpr p.le)
  have e : (B+x • K)*(B+x • K)+(1+x) • (x^2 • B - B*B) =
      x • ((x*(1+x)) • B + (1+x) • K - (B-K)*(B-K)) := by
    simp only [mul_add,add_mul,sub_mul,mul_sub,Matrix.mul_smul,Matrix.smul_mul,g,
      smul_sub,smul_add]
    module
  rw [e,inv_smul_smul₀ p.ne'] at v
  exact v

theorem rest (h : Family P) (i : I) :
    (space (base P) - P i).PosSemidef ∧
    (space (base P) - P i) * (space (base P) - P i) = space (base P) - P i := by
  have r := congrArg Matrix.conjTranspose (contains h i)
  rw [Matrix.conjTranspose_mul,(h.pos i).isHermitian.eq,(supp (sum_pos h)).isHermitian.eq] at r
  have w : (space (base P)-P i)*(space (base P)-P i) = space (base P) - P i := by
    rw [sub_mul,mul_sub,mul_sub,square (sum_pos h),r,h.proj,contains h,sub_self,sub_zero]
  exact ⟨w ▸ form ((supp (sum_pos h)).isHermitian.sub (h.pos i).isHermitian),w⟩

theorem others (h : Family P) (i : I) : (base P - P i).PosSemidef := by
  exact Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr
    (single_le_sum (s:=univ) (f:=P) (fun j _ => (h.pos j).nonneg) (mem_univ i)))

end ClockNetwork.DateRisk
