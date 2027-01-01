import SliceHorizonPolicy

/-! # A trial lower bound robust to random adaptation and early stopping -/
noncomputable section
namespace ADM.Slice.GraphFlux.ProperNormal.Horizon
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


open TorusSpace
open Quantum
open Quantum.LatticeTT (Lattice turn freq pol pol_pair pol_tt turn_skew turn_twice
  freq_pos freq_sq orthogonalPartner)
open scoped Real
set_option maxRecDepth 3500
open HJ.Flow
open Tidal.Fock (Space ground embed ground_norm)
variable {c d t u z y ε e : ℝ}
variable {ι : Type} {n : ℕ}

theorem log_test {A B K : ℝ} (he : 0 < e) (he' : e ≤ 1/4)
    (hA : 1-e ≤ A) (hB : B ≤ e) (hk : 0 < K) (h : A^2 ≤ K*B) :
    Real.log (1/e) ≤ 2 * Real.log K := by
  have hh : 1/2 ≤ K*e := by
    nlinarith only [hA,h,he',mul_le_mul_of_nonneg_left hB hk.le]
  have hl : 1/e ≤ K^2 := by
    rw [div_le_iff₀ he]
    apply le_of_mul_le_mul_right _ he
    nlinarith only [hh,he']
  have hc := Real.log_le_log (by positivity) hl
  rw [Real.log_pow] at hc
  norm_num at hc ⊢
  exact hc

theorem policy_cost {p q : ι → ℝ}
    (hq : ∀ i, q i ∈ Icc (1/16:ℝ) (15/16)) (h : ∀ i, |p i - q i| ≤ ε)
    (P : Policy ι n) (he : 0 < e) (hf : e ≤ 1/4)
    (ha : 1 - e ≤ result p P) (hb : result q P ≤ e) :
    Real.log (1/e) ≤ 64 * n * ε^2 := by
  have hL : 0 < 1+32*ε^2 := by positivity
  have hp := log_test he hf ha hb (pow_pos hL n) (policy_moment hq h P)
  rw [Real.log_pow] at hp
  have hn := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hL)
    (Nat.cast_nonneg (α:=ℝ) n)
  linarith only [hp,hn]
#print axioms log_test
#print axioms policy_cost

end ADM.Slice.GraphFlux.ProperNormal.Horizon
