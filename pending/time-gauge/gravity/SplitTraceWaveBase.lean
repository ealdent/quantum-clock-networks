import SplitLaplaceWave

/-! # Homogeneous momentum added to the two axial wave profiles -/
noncomputable section
namespace ADM.Split.TraceWave
open SplitLimit TorusSpace Finset Filter SplitADM Repeat
open Dispersion (Nonalias cosMode oldSq newSq Second)
open FlatPair (pol)
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 1100000
set_option maxRecDepth 3000
variable {n : ℕ} {k : ℤ}

/-- Add a spatially constant raw momentum. The stencil symmetrizes this tensor. -/
def withMomentum (u v : Cell n → ℝ) (P : Tensor ℝ) : Raw n :=
  fun a => Dispersion.direction u v a + if a.2.2 then P a.2.1.1 a.2.1.2 else 0

def direction (u v : Cell n → ℝ) (τ : ℝ) : Raw n :=
  withMomentum u v (τ • delta)

theorem withMomentum_zero (u v : Cell n → ℝ) :
    withMomentum u v 0 = Dispersion.direction u v := by
  funext a
  simp [withMomentum]

theorem direction_zero (u v : Cell n → ℝ) : direction u v 0 = Dispersion.direction u v := by
  rw [direction,zero_smul,withMomentum_zero]

def energy (P : Tensor ℝ) : ℝ := pair P P - (diag P)^2/2

def traceless (P : Tensor ℝ) : Tensor ℝ := P - (diag P / 3) • delta

theorem traceless_diag (P : Tensor ℝ) : diag (traceless P) = 0 := by
  simp +decide [diag,traceless,delta,Fin.sum_univ_three]
  ring

theorem traceless_sym {P : Tensor ℝ} (hP : Sym P) : Sym (traceless P) := by
  intro i j
  simp only [traceless,Pi.sub_apply,Pi.smul_apply,hP i j,delta_sym i j]

theorem energy_decomposition (P : Tensor ℝ) :
    energy P = pair (traceless P) (traceless P) - (diag P)^2/6 := by
  simp +decide [energy,traceless,diag,pair,delta,Fin.sum_univ_three]
  ring

theorem energy_trace (τ : ℝ) : energy (τ • delta) = -(3 * τ^2 / 2) := by
  simp +decide [energy,diag,pair,delta]
  ring

theorem trace_sym (τ : ℝ) : Sym (τ • (delta : Tensor ℝ)) := by
  intro i j
  simp only [Pi.smul_apply,delta_sym i j]

theorem energy_traceless_nonneg (P : Tensor ℝ) (h : diag P = 0) : 0 ≤ energy P := by
  rw [energy,h]
  norm_num
  exact sum_nonneg fun i _ => sum_nonneg fun j _ => mul_self_nonneg _

theorem energy_wave (P : Tensor ℝ) (v : ℝ) :
    energy ((v/2) • pol + P) = v^2/2 + energy P + (P 1 1 - P 2 2) * v := by
  simp +decide [energy,diag,pair,pol,Fin.sum_univ_three]
  ring

#print axioms withMomentum
#print axioms direction
#print axioms withMomentum_zero
#print axioms direction_zero
#print axioms energy
#print axioms traceless
#print axioms traceless_diag
#print axioms traceless_sym
#print axioms energy_decomposition
#print axioms energy_trace
#print axioms trace_sym
#print axioms energy_traceless_nonneg
#print axioms energy_wave
end ADM.Split.TraceWave
