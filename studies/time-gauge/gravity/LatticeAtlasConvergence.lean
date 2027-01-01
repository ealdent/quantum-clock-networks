import LatticeAtlasOutput
import LatticeAtlasTail
import LatticeAtlasUnique

/-! # All-order spatial convergence as the active regulator is removed -/
noncomputable section
namespace ADM.Quantum.LatticeAtlas
open TorusSpace Wheeler Filter
open LocalHessian (sine cosine phase sine_eval cosine_eval)
open LatticeTT (TT Lattice freqSq tensor mode)
open scoped Topology
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 680000
open LatticeLift LatticeReduced
open LatticeCharge (Site Data charge synth idx)
open LatticeChart
open scoped ContDiff
open LatticeExact (sum_three sum_mean center)
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
open TensorForm (Index K vector amplitude)
open LatticeTT (pol)
variable {s c t : ℝ} {d : State}

open LatticeCharge (angular)
variable (u : Atlas s c)

theorem Atlas.cutoff_charge (h : Ball s u.t d) (S : Finset Site) (j : I) :
    u.charge (cutoff S d) j = ∑ i ∈ S, (i.1.val j:ℝ) *
      angular i (coefficient d.2.1) (coefficient d.2.2) := by
  rw [u.charge_eq (h.cutoff S),seriesCharge]
  refine (tsum_eq_sum (s := S) ?_).trans (Finset.sum_congr rfl ?_)
  · intro i hi
    simp [cutoff,angular,coefficient,trim_apply,idx,site,hi]
  · intro i hi
    simp [cutoff,angular,coefficient,trim_apply,idx,site,hi]

theorem Atlas.charge_limit (h : Ball s u.t d) :
    Tendsto (fun S => u.charge (cutoff S d)) atTop (𝓝 (u.charge d)) := by
  refine tendsto_pi_nhds.mpr fun j => ?_
  simp only [u.cutoff_charge h]
  exact u.charge_sum h j

/-- All derivatives of every fixed finite order converge uniformly
over the whole torus. The input norm is allowed to stay bounded away from zero
on the discarded coordinates. -/
structure Converges (d : State) : Prop where
  metric : ∀ i j, SmoothLimit (fun S => u.q (cutoff S d) i j) (u.q d i j)
  momentum : ∀ i j, SmoothLimit (fun S => (u.W (cutoff S d)).P i j) ((u.W d).P i j)
  correction : ∀ i j, SmoothLimit (fun S => u.Z (cutoff S d) i j) (u.Z d i j)
  energy : Tendsto (fun S => u.H (cutoff S d)) atTop (𝓝 (u.H d))
  charges : Tendsto (fun S => u.charge (cutoff S d)) atTop (𝓝 (u.charge d))

theorem convergence (s : ℝ) {c : ℝ} (hc : c ≠ 0) :
    ∃ u : Atlas s c, ∀ d, Ball s u.t d → Converges u d := by
  obtain ⟨u,v,e⟩ := nested_exists s hc
  exact ⟨u,fun _ h => ⟨v.q_limit u e h,v.W_limit u e h,v.Z_limit u e h,
    v.H_limit u e h,u.charge_limit h⟩⟩

theorem Atlas.tail_cutoff (S : Finset Site) :
    LatticeExact.Vacuum c (u.z (cutoff S u.tail)) (u.W (cutoff S u.tail)) :=
  u.diagonal (u.tail_inside.cutoff S)

theorem Atlas.tail_gap (S : Finset Site) :
    u.t / 2 ≤ ‖(cutoff S u.tail).2.1 - u.tail.2.1‖ := by
  obtain ⟨i,hi⟩ := Infinite.exists_notMem_finset S
  let x := u.tail.2.1
  have e := (trim S x - x).norm_coe_le_norm (idx i 0)
  rw [BoundedContinuousFunction.sub_apply,trim_apply,if_neg (show site (idx i 0) ∉ S from hi),
    zero_sub,norm_neg,Real.norm_eq_abs,
    show x (idx i 0) = u.t/2 from rfl,abs_of_pos (half_pos u.radius)] at e
  exact e

theorem exact_tail_limit (s : ℝ) {c : ℝ} (hc : c ≠ 0) :
    ∃ u : Atlas s c, Converges u u.tail ∧
      LatticeExact.Vacuum c (u.z u.tail) (u.W u.tail) ∧
      (∀ i, 0 < pairing (vector i) (packT (u.q u.tail))) ∧
      ∀ S : Finset Site, LatticeExact.Vacuum c (u.z (cutoff S u.tail)) (u.W (cutoff S u.tail)) ∧
        u.t / 2 ≤ ‖(cutoff S u.tail).2.1 - u.tail.2.1‖ := by
  obtain ⟨u,h⟩ := convergence s hc
  exact ⟨u,h _ u.tail_inside,u.tail_vacuum,fun i => (u.tail_active i).1,
    fun S => ⟨u.tail_cutoff S,u.tail_gap S⟩⟩

#print axioms convergence
#print axioms exact_tail_limit
end ADM.Quantum.LatticeAtlas
