import SliceFluxVanish

/-! # Continuity of integrated jointly varying tests -/
noncomputable section
namespace ADM.Slice.GraphFlux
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
variable {p q : Lattice} {T : R} {w r : ℝ}
def JointAt (f : ℝ → R) : Prop :=
  ∀ x, ContinuousAt (fun y : Joint => eval y.2 (f y.1)) (0,x)

variable {f g : ℝ → R}

theorem JointAt.add (hf : JointAt f) (hg : JointAt g) : JointAt (fun s => f s + g s) :=
  fun x => by simpa only [map_add] using (hf x).add (hg x)

theorem JointAt.mul (hf : JointAt f) (hg : JointAt g) : JointAt (fun s => f s * g s) :=
  fun x => by simpa only [map_mul] using (hf x).mul (hg x)

theorem JointAt.sum (b : ℝ → I → R) (hb : ∀ i, JointAt fun s => b s i) :
    JointAt (fun s => ∑ i, b s i) := by
  simp only [Fin.sum_univ_three]
  exact ((hb 0).add (hb 1)).add (hb 2)

theorem boundAvg (a : R) {ε : ℝ} (h : ∀ x, |eval x a| < ε) : |avg a| < ε := by
  have l := avg_pos (ε • (1:R) + a) (fun x => by
    rw [map_add, map_smul, map_one, smul_eq_mul, mul_one]
    linarith [(abs_lt.mp (h x)).1])
  have u := avg_pos (ε • (1:R) - a) (fun x => by
    rw [map_sub, map_smul, map_one, smul_eq_mul, mul_one]
    exact sub_pos.mpr (abs_lt.mp (h x)).2)
  rw [map_add, map_smul, avg_one, smul_eq_mul, mul_one] at l
  rw [map_sub, map_smul, avg_one, smul_eq_mul, mul_one] at u
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

theorem JointAt.mean (hf : JointAt f) :
    ContinuousAt (fun s => avg (f s)) 0 := by
  rw [ContinuousAt,Metric.tendsto_nhds]
  intro ε he
  have hv : ∀ᶠ s in 𝓝 (0:ℝ), ∀ x, |eval x (f s - f 0)| < ε := by
    apply uniform_cell (fun s => f s - f 0) (fun v => |v| < ε)
    intro x
    have hh : ContinuousAt (fun y : Joint => |eval y.2 (f y.1 - f 0)|) (0,x) := by
      simpa only [map_sub] using ((hf x).sub (Variation.fixed (f 0) x)).abs
    exact hh.tendsto.eventually (gt_mem_nhds (by simp [he]))

  filter_upwards [hv] with s hs
  rw [Real.dist_eq,← map_sub]
  exact boundAvg _ hs
#print axioms JointAt.add
#print axioms JointAt.mul
#print axioms JointAt.sum
#print axioms boundAvg
#print axioms JointAt.mean

end ADM.Slice.GraphFlux
