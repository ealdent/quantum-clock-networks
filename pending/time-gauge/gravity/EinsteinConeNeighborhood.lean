import EinsteinConeAngular
import LatticeTTSpan

/-! # An open angular region with a nonvanishing TT vertex

A filter pulled back from two real directions expresses uniform estimates
for every nearby lattice pair at every positive rescaling. The three
frequency bands are disjoint, so a support determines which leg is which.
-/
noncomputable section
namespace ADM.Quantum.HJ.TensorCubic.Shell
open TorusSpace LatticeTT EinsteinVertex Filter
open scoped Topology
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2200
set_option maxHeartbeats 1800000

def projectedAngular (p q : LatticeTT.Lattice) :=
  angular p q (-(p+q)) (projectTT p A₁) (projectTT q A₂) (projectTT (-(p+q)) A₃)

structure Near (s : ℝ) (p q : LatticeTT.Lattice) : Prop where
  left : s * freq p ∈ Set.Ioo (5/2) (7/2)
  right : s * freq q ∈ Set.Ioo (7/2) (9/2)
  total : s * freq (p+q) ∈ Set.Ioo (9/2) (11/2)
  bound : s^2 * projectedAngular p q < -16

private theorem near_limit {α : Type} {l : Filter α} {s : α → ℝ}
    {p q : α → LatticeTT.Lattice} (hs : ∀ a, 0 < s a)
    (hp : Direction l s p (k₁ 1)) (hq : Direction l s q (k₂ 1)) :
    ∀ᶠ a in l, Near (s a) (p a) (q a) := by
  have hr := hp.neg_add hq (triangle 1)
  have ha := angular_limit hp hq hr
    (hp.projected_limit hs (ne₁ one_pos) (tt₁ 1))
    (hq.projected_limit hs (ne₂ one_pos) (tt₂ 1))
    (hr.projected_limit hs (ne₃ one_pos) (tt₃ 1))
  have ax := hp.frequency hs
  have ay := hq.frequency hs
  have az := hr.frequency hs
  rw [angular_triangle] at ha
  rw [freq₁,Nat.cast_one,mul_one] at ax
  rw [freq₂,Nat.cast_one,mul_one] at ay
  simp only [freq₃,Nat.cast_one,mul_one,frequency_neg] at az
  filter_upwards [ax (Ioo_mem_nhds (by norm_num : (5/2:ℝ) < 3) (by norm_num : (3:ℝ) < 7/2)),
    ay (Ioo_mem_nhds (by norm_num : (7/2:ℝ) < 4) (by norm_num : (4:ℝ) < 9/2)),
    az (Ioo_mem_nhds (by norm_num : (9/2:ℝ) < 5) (by norm_num : (5:ℝ) < 11/2)),
    ha.eventually (gt_mem_nhds (by norm_num : (-697/25:ℝ) < -16))] with a hx hy hz hb
  exact ⟨hx,hy,hz,hb⟩

/-- Uniform lower bound on a genuine six-dimensional open set of directions. -/
theorem neighborhood :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (s : ℝ) (p q : LatticeTT.Lattice), 0 < s →
      (∀ i, |s * (p i : ℝ) - (k₁ 1 i : ℝ)| < ε) →
      (∀ i, |s * (q i : ℝ) - (k₂ 1 i : ℝ)| < ε) → Near s p q := by
  let D := {s : ℝ // 0 < s} × LatticeTT.Lattice × LatticeTT.Lattice
  let scale : D → ℝ := fun a => a.1.val
  let left : D → LatticeTT.Lattice := fun a => a.2.1
  let right : D → LatticeTT.Lattice := fun a => a.2.2
  let value : D → Vec ℝ × Vec ℝ := fun a =>
    (fun i => scale a * (left a i : ℝ), fun i => scale a * (right a i : ℝ))
  let center : Vec ℝ × Vec ℝ := (fun i => (k₁ 1 i : ℝ),fun i => (k₂ 1 i : ℝ))
  let l := comap value (𝓝 center)
  have h : Tendsto value l (𝓝 center) := tendsto_comap
  have hp : Direction l scale left (k₁ 1) := tendsto_pi_nhds.mp h.fst_nhds
  have hq : Direction l scale right (k₂ 1) := tendsto_pi_nhds.mp h.snd_nhds
  have e := near_limit (fun a => a.1.property) hp hq
  obtain ⟨ε,he,hball⟩ := Metric.eventually_nhds_iff.mp (eventually_comap.mp e)
  refine ⟨ε,he,fun s p q hs ha hb => ?_⟩
  let a : D := (⟨s,hs⟩,p,q)
  have hd : dist (value a) center < ε := by
    rw [Prod.dist_eq,max_lt_iff,dist_pi_lt_iff he,dist_pi_lt_iff he]
    simp only [Real.dist_eq]
    exact ⟨ha,hb⟩
  exact hball hd a rfl

#print axioms neighborhood

end ADM.Quantum.HJ.TensorCubic.Shell
