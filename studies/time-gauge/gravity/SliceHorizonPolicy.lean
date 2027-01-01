import SliceHorizonMix

/-! # All finite decision trees, including early stopping and randomized settings -/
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
/-- A finite classical policy with at most n queries per branch.
    External coins do not count as queries. Each branch may stop early. -/
inductive Policy (ι : Type) : ℕ → Type where
  | vote {n} (a : Icc (0:ℝ) 1) : Policy ι n
  | random {n} (a : Icc (0:ℝ) 1) (l r : Policy ι n) : Policy ι n
  | ask {n} (i : ι) (l r : Policy ι n) : Policy ι (n+1)

variable {ι : Type} {n : ℕ}

def result (p : ι → ℝ) : {j : ℕ} → Policy ι j → ℝ
  | _, .vote a => a
  | _, .random a l r => mix a (result p l) (result p r)
  | _, .ask i l r => mix (p i) (result p l) (result p r)

theorem policy_moment {p q : ι → ℝ}
    (hq : ∀ i, q i ∈ Icc (1/16:ℝ) (15/16)) (h : ∀ i, |p i - q i| ≤ ε)
    (P : Policy ι n) :
    (result p P)^2 ≤ (1+32*ε^2)^n * result q P := by
  induction P with
  | vote a =>
    rw [result,result]
    exact (show (a:ℝ)^2 ≤ a by nlinarith [a.property.1,a.property.2]).trans
      (le_mul_of_one_le_left a.property.1 (one_le_pow₀ (by nlinarith [sq_nonneg ε])))
  | random a l r hl hr =>
    simpa only [result,one_mul] using
      mix_step a.property hl hr (mix_convex a.property _ _) zero_le_one
  | ask i l r hl hr =>
    have hb : q i ∈ Icc (0:ℝ) 1 := ⟨by linarith [(hq i).1],by linarith [(hq i).2]⟩
    rw [result,result,pow_succ' (1+32*ε^2)]
    exact mix_step hb hl hr (mix_chi (hq i) (h i) _ _) (by positivity)
#print axioms policy_moment

end ADM.Slice.GraphFlux.ProperNormal.Horizon
