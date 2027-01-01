import LatticeChartRays

/-! # Bounds on the normalized momentum along the flat kinetic ray -/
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


def Joint (F : ℝ → R) : Prop :=
  ∀ x : Point, ContinuousAt (fun y : ℝ × Point => eval y.2 (F y.1)) (0,x)

theorem fixed_bound (f : R) : ∃ b : ℝ, ∀ x, |eval x f| ≤ b := by
  have e := uniform_cell (fun t : ℝ => t • f) (fun z => |z| < 1) (by
    intro x
    have h : ContinuousAt (fun y : ℝ × Point => |eval y.2 (y.1 • f)|) (0,x) := by
      simpa only [map_smul,smul_eq_mul] using (continuousAt_fst.mul (Variation.fixed f x)).abs
    exact h.tendsto.eventually (gt_mem_nhds (by simp)))
  have v : ∀ᶠ t in 𝓝[>] (0:ℝ), t ∈ Set.Ioi 0 := self_mem_nhdsWithin
  obtain ⟨t,ht,h⟩ := (v.and (e.filter_mono nhdsWithin_le_nhds)).exists
  have p : 0 < t := ht
  refine ⟨1/t,fun x => ?_⟩
  have m := h x
  rw [map_smul,smul_eq_mul,abs_mul,abs_of_pos p] at m
  exact (le_div_iff₀ p).mpr ((mul_comm _ _).trans_le m.le)

theorem Joint.uniform {F : ℝ → R} (h : Joint F) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in 𝓝 (0:ℝ), ∀ x, |eval x (F t - F 0)| < ε := by
  refine uniform_cell (fun t => F t - F 0) (fun z => |z| < ε) ?_
  intro x
  have e : ContinuousAt (fun y : ℝ × Point => |eval y.2 (F y.1 - F 0)|) (0,x) := by
    simpa only [map_sub] using ((h x).sub (Variation.fixed (F 0) x)).abs
  exact e.tendsto.eventually (gt_mem_nhds (by simpa using hε))

theorem Joint.bound {F : ℝ → R} (h : Joint F) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ t in 𝓝 (0:ℝ), ∀ x, |eval x (F t)| ≤ M := by
  obtain ⟨b,hb⟩ := fixed_bound (F 0)
  refine ⟨1+b,add_pos_of_pos_of_nonneg one_pos ((abs_nonneg _).trans (hb 0)),?_⟩
  filter_upwards [h.uniform zero_lt_one] with t ht x
  rw [← sub_add_cancel (F t) (F 0),map_add]
  exact (abs_add_le _ _).trans (add_le_add (ht x).le (hb x))

theorem velocity_joint (p : Coord S) (i j : I) :
    Joint (fun t => u.velocity 0 0 p t i j) := by
  obtain ⟨_,h⟩ := (u.ray_jets u.near.self_of_nhds 0 p).2
  exact (h i j).base.joint

theorem velocity_bound (p : Coord S) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ t in 𝓝 (0:ℝ), ∀ x i j, |eval x (u.velocity 0 0 p t i j)| ≤ M := by
  choose b hb he using fun i j => (velocity_joint u p i j).bound
  have h (i : I) : 0 < ∑ j, b i j := Finset.sum_pos (fun j _ => hb i j) Finset.univ_nonempty
  refine ⟨∑ i, ∑ j, b i j,Finset.sum_pos (fun i _ => h i) Finset.univ_nonempty,?_⟩
  filter_upwards [eventually_all.mpr fun i => eventually_all.mpr (he i)] with t ht x i j
  exact (ht i j x).trans ((Finset.single_le_sum (f := b i) (fun j _ => (hb i j).le)
    (Finset.mem_univ j)).trans (Finset.single_le_sum (f := fun k => ∑ l, b k l)
      (fun k _ => (h k).le) (Finset.mem_univ i)))

#print axioms velocity_bound
end ADM.Quantum.LatticeShear
