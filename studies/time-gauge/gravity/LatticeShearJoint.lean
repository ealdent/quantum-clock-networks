import LatticeShearPressure
import KernelTraceMean

/-! # Regularity and the strict sign of the normalized response -/
noncomputable section
namespace ADM.Quantum.LatticeShear
open TorusSpace Wheeler Filter
open LocalHessian (sine cosine phase sine_eval cosine_eval)
open LatticeTT (TT Lattice freqSq tensor mode)
open scoped Topology
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 680000
open LatticeLift LatticeReduced
open LatticeCharge (Site Data charge synth idx)
open scoped ContDiff
open LatticeChart
open EinsteinKinetic (MatJet)
variable {S : Finset Site} {c : ℝ} (u : LatticeChart.Chart S 0 c)

open TorusSpace.KernelTrace (mean_mono)

variable {F G : ℝ → R}

theorem Joint.mul (h : Joint F) (g : Joint G) : Joint (fun t => F t * G t) := by
  intro y
  simpa only [map_mul] using (h y).mul (g y)

theorem Joint.sub (h : Joint F) (g : Joint G) : Joint (fun t => F t - G t) := by
  intro y
  simpa only [map_sub] using (h y).sub (g y)

theorem Joint.square (h : Joint F) : Joint (fun t => F t ^ 2) := by
  simpa only [sq] using h.mul h

theorem Joint.mean (h : Joint F) : Tendsto (fun t => avg (F t)) (𝓝 (0:ℝ)) (𝓝 (avg (F 0))) := by
  refine Metric.tendsto_nhds.mpr ?_
  intro ε hε
  filter_upwards [h.uniform (half_pos hε)] with t ht
  rw [Real.dist_eq,← map_sub]
  refine lt_of_le_of_lt (b := ε/2) ?_ (half_lt_self hε)
  have e : avg ((ε/2) • (1:R)) = ε/2 := by rw [map_smul,avg_one,smul_eq_mul,mul_one]
  refine abs_le.mpr ⟨?_,?_⟩
  · conv_lhs => rw [← e,← map_neg]
    apply mean_mono
    intro x
    rw [map_neg,map_smul,map_one,smul_eq_mul,mul_one]
    exact (abs_le.mp (ht x).le).1
  · conv_rhs => rw [← e]
    apply mean_mono
    intro x
    rw [map_smul,map_one,smul_eq_mul,mul_one]
    exact (abs_le.mp (ht x).le).2

theorem Joint.center (h : Joint F) :
    Joint (fun t => F t - avg (F t) • (1:R)) := by
  apply h.sub
  intro y
  have e' : ContinuousAt (fun w : ℝ × Point => avg (F w.1)) (0,y) :=
    by
      have hd : Tendsto (Prod.fst : ℝ × Point → ℝ) (𝓝 (0,y)) (𝓝 0) := continuousAt_fst
      exact h.mean.comp hd
  simpa only [map_smul,map_one,smul_eq_mul,mul_one] using e'

theorem integrand_joint (k : Lattice) (p : Coord S) : Joint (integrand u k p) := by
  obtain ⟨B,hB⟩ := (u.ray_jets u.near.self_of_nhds 0 p).2
  have h₁ := (pair_jet (MatJet.const (shear k)) (hB.mul hB)).base
  have h₂ := (pair_jet (MatJet.const delta) hB).base
  have h₃ := (pair_jet (MatJet.const (shear k)) hB).base
  have h₄ := (pair_jet hB hB).base
  have hb := ((Variation.const 2).mul h₁).sub (h₂.mul h₃)
  have hk := h₄.sub ((Variation.const (half R)).mul (h₂.mul h₂))
  have hBend : Joint (fun t => bending (shear k) (u.velocity 0 0 p t)) := hb.joint
  apply hBend.sub
  apply Joint.center (F := fun t => kin delta (u.velocity 0 0 p t) (u.velocity 0 0 p t))
  simp only [kin,delta_both]
  exact hk.joint

theorem self_nonnegative (P : Tensor R) (y : Point) :
    0 ≤ eval y (pair P P) := by
  simp only [pair,map_sum,map_mul]
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_self_nonneg _

theorem integrand_zero {k : Lattice} {p : Coord S} (h : Planar k p) :
    integrand u k p 0 = pair (field p) (field p) + avg (pair (field p) (field p)) • (1:R) :=
  pressure_zero u h

theorem strict_pressure (i : ↥S) (b : Fin 2) :
    ∀ᶠ t in 𝓝 (0:ℝ), ∀ y, 1/2 < eval y (integrand u i.val.1.val (unitCoord i b) t) := by
  apply uniform_cell _ (fun z => 1/2 < z)
  intro y
  apply (integrand_joint u i.val.1.val (unitCoord i b) y).tendsto.eventually
  apply lt_mem_nhds
  dsimp only
  rw [integrand_zero u (unit_planar i b),unit_norm,one_smul,map_add,map_one]
  linarith [self_nonnegative (field (unitCoord i b)) y]

#print axioms integrand_joint
#print axioms strict_pressure
end ADM.Quantum.LatticeShear
