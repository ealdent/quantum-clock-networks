import TorusQuadraticActionActive

/-! # Two-endpoint Bogoliubov coefficients -/

noncomputable section
namespace ADM.Quantum.Osgood.Quadratic
open Filter Set MeasureTheory
open scoped Topology InnerProductSpace ComplexConjugate
open LatticeCharge (Site)
open AntiWick (Fock basis basis_left basis_right)
open AntiWick.Infinite (AllMode AllOcc Space)
open AntiWick.Infinite.Occupation (ParticleCap raised)
open ContinuousLinearMap (adjoint)
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000
variable {s c t a k ε : ℝ} {x y : Space} {n m N : ℕ} {A : Finset Site} {i : Site}
open Pair (waveDen waveNum gain)

namespace Action

def alpha (k t : ℝ) : ℂ := conj (waveDen k t)/2

def beta (k t : ℝ) : ℂ := waveNum k t/2

/-- Diagonal coefficient at time t in the traveling basis at time r. -/
def transferA (k r t : ℝ) : ℂ :=
  alpha k t * conj (alpha k r) - beta k t * conj (beta k r)

/-- Pair-production coefficient at time t relative to time r. -/
def transferB (k r t : ℝ) : ℂ :=
  beta k t * alpha k r - alpha k t * beta k r

theorem gap (k t : ℝ) : alpha k t * conj (alpha k t) - beta k t * conj (beta k t) = 1 := by
  have h : conj (waveDen k t) * waveDen k t - waveNum k t * conj (waveNum k t) = 4 := by
    rw [Complex.conj_mul',Complex.mul_conj']
    exact_mod_cast Pair.wave_gap k t
  simp only [alpha,beta,map_div₀,map_ofNat,starRingEnd_self_apply]
  linear_combination h / 4

theorem transfer (k r t : ℝ) :
    transferA k r t * alpha k r + transferB k r t * conj (beta k r) = alpha k t ∧
      transferA k r t * beta k r + transferB k r t * conj (alpha k r) = beta k t := by
  unfold transferA transferB
  constructor
  · linear_combination alpha k t * gap k r
  · linear_combination beta k t * gap k r

theorem composition (k p r t : ℝ) :
    transferA k r t * transferA k p r + transferB k r t * conj (transferB k p r) =
        transferA k p t ∧
      transferA k r t * transferB k p r + transferB k r t * conj (transferA k p r) =
        transferB k p t := by
  obtain ⟨ha,hb⟩ := transfer k r t
  unfold transferA transferB at ha hb ⊢
  simp only [map_sub,map_mul,starRingEnd_self_apply]
  constructor
  · linear_combination conj (alpha k p) * ha - conj (beta k p) * hb
  · linear_combination alpha k p * hb - beta k p * ha

theorem preserves (k r t : ℝ) :
    transferA k r t * conj (transferA k r t) - transferB k r t * conj (transferB k r t) = 1 := by
  have ha : transferA k t r = conj (transferA k r t) := by
    simp only [transferA,map_sub,map_mul,starRingEnd_self_apply]
    ring
  have hb : transferB k t r = -transferB k r t := by
    unfold transferB
    ring
  have h := (composition k t r t).1
  rw [ha,hb,map_neg,mul_neg,← sub_eq_add_neg] at h
  exact h.trans (gap k t)

theorem recombine (k r t : ℝ) (x y : Space) :
    transferA k r t • (alpha k r • x + beta k r • y) +
      transferB k r t • (conj (alpha k r) • y + conj (beta k r) • x) =
        alpha k t • x + beta k t • y := by
  obtain ⟨ha,hb⟩ := transfer k r t
  rw [add_comm (conj (alpha k r) • y),smul_add,smul_add,add_add_add_comm,
    smul_smul,smul_smul,smul_smul,smul_smul,← add_smul,← add_smul,ha,hb]

#print axioms gap
#print axioms composition
#print axioms preserves
#print axioms recombine

end Action

end ADM.Quantum.Osgood.Quadratic
