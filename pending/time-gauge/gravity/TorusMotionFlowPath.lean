import TorusMotionFlowCost

/-! # Smooth weak energy, a uniform range and all stored mode tests -/
noncomputable section
namespace ADM.Quantum.Motion
open Filter Set
open scoped Topology ContDiff
open LatticeCharge (Site idx)
open TorusAtlas (Atlas Coord weaken shearUnit wave)
open TorusAtlas.Clip (Window Slots slots domain domain_iff compact compactSet mem_compactSet)
open TorusAtlas.Homogeneous (Trajectory)
open Osgood
open Real (exp sqrt)
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

variable {s c a T ε D B L C t E : ℝ} {u : Atlas s c} {w : Window u a}
  {d d₀ z v : TorusAtlas.State} {γ : ℝ → TorusAtlas.State}

namespace Segment
variable (q : Segment u a T ε γ)
include q

theorem energy_smooth (w : Window u a) (hd : d ∈ compactSet s a) :
    ContDiffAt ℝ 2 (energy u T ε γ) d := by
  have hh := (w.analytic d hd).contDiffAt (n:=2)
  have hl : ContDiffAt ℝ 2 (fun y => u.hw (low y)) d :=
    (w.analytic _ (low_compact (TorusAtlas.Clip.compact_subset s a hd))).contDiffAt.comp d
      flowLow.contDiff.contDiffAt
  have hg := q.extension
  exact (hh.sub hl).add (show ContDiffAt ℝ 2
    (fun y : TorusAtlas.State => shearGap y (extendPath T ε γ (y.1-s))) d by
      unfold shearGap qGap pGap
      fun_prop)

theorem range (w : Window u a) :
    ∃ D ≥ 1, ∀ d ∈ domain s a, energy u T ε γ (weaken d) ≤ D / exp 1 := by
  obtain ⟨J,hJ⟩ := (compact s a).exists_bound_of_continuousOn
    (show ContinuousOn (energy u T ε γ) (compactSet s a) from
      fun y hy => (q.energy_smooth w hy).continuousAt.continuousWithinAt)
  refine ⟨(|J|+1)*exp 1, one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_left (abs_nonneg _))
    (Real.one_le_exp zero_le_one),fun d hd => ?_⟩
  rw [mul_div_cancel_right₀ _ (Real.exp_pos 1).ne']
  exact (le_abs_self _).trans ((hJ _ (mem_compactSet hd)).trans
    ((le_abs_self J).trans (le_add_of_nonneg_right zero_le_one)))

theorem path (w : Window u a) (b : WaveBounds u a) :
    StrongPath T w (energy u T ε γ) (fun t => (γ t).2.1) (fun t => (γ t).2.2) := by
  have hc : ContinuousOn γ (Icc (-T) T) := fun t ht =>
    (q.solution.ode t (q.in_time (abs_le.mpr ht))).continuousAt.continuousWithinAt
  refine ⟨q.time,q.interval,fun t ht => (norm_fst_le _).trans (q.small t ht),
    fun t ht => (norm_snd_le _).trans (q.small t ht),
    slots_continuous.comp_continuousOn hc.snd.fst,
    slots_continuous.comp_continuousOn hc.snd.snd,?_,?_,?_⟩
  · have h₀ : |(0:ℝ)| ≤ T := by simpa using q.time
    have hd : (s,(γ 0).2.1,(γ 0).2.2) = γ 0 :=
      Prod.ext q.start.symm rfl
    rw [hd,q.energy_at h₀ (q.scale h₀),cost_zero _ (q.pure h₀)]
  · intro t ht x p hd
    rw [q.energy_at ht (by rfl)]
    exact b.cost_nonneg hd _
  choose K hK hC using b.slots
  let V : Slots := (fun _ => 1,fun i k => K (idx i k))
  refine ⟨V,V,fun t ht x p hd => ?_⟩
  rw [q.energy_at ht (by rfl)]
  refine ⟨⟨fun j => ?_,fun i k => ?_⟩,⟨fun j => ?_,fun i k => ?_⟩⟩
  · exact (b.gap_le hd (γ t) j).1.trans_eq (one_mul _).symm
  · change (x.2 (idx i k) - (γ t).2.1.2 (idx i k))^2 ≤ _
    rw [(q.pure ht).1,show (0:LatticeAtlas.Sequence) (idx i k) = 0 by rfl,sub_zero]
    exact (hC (idx i k) _ hd).1.trans (mul_le_mul_of_nonneg_left
      (excess_le_cost _ _ _) (hK _))
  · exact (b.gap_le hd (γ t) j).2.trans_eq (one_mul _).symm
  · change (p.2 (idx i k) - (γ t).2.2.2 (idx i k))^2 ≤ _
    rw [(q.pure ht).2,show (0:LatticeAtlas.Sequence) (idx i k) = 0 by rfl,sub_zero]
    exact (hC (idx i k) _ hd).2.trans (mul_le_mul_of_nonneg_left
      (excess_le_cost _ _ _) (hK _))

#print axioms energy_smooth
#print axioms range
#print axioms path
end Segment

end ADM.Quantum.Motion
