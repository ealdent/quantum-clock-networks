import TorusHomogeneousClock
import TorusHomogeneousGauge

/-! # Proper time along the normal observers

Homogeneity and uniqueness of the normalized gauge give vanishing shift.
The ratio of proper time to elapsed log scale is bounded explicitly.
-/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Homogeneous
open TorusSpace Wheeler Filter Set
open LatticeCharge (Site idx)
open TensorForm (Index)
open LatticeLift LatticeReduced
open LatticeAtlas (Free Sequence coefficient site)
open TorusModuli (Hom Input)
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1200000
variable {s c : ℝ} {u : Atlas s c} {d : State}

open TorusMetric
open MeasureTheory
variable {γ : ℝ → State} {t ε : ℝ}

def proper (b : Gauge u) (γ : ℝ → State) (t : ℝ) :=
  ∫ r in (0:ℝ)..t, |eval 0 (b.N (γ r))|

/-- Uniform lapse estimate, with the two branches treated together. -/
theorem lapse_range (b : Gauge u) (d : State) (x : Point) :
    476/125 ≤ |c| * |eval x (b.N d)| ∧ |c| * |eval x (b.N d)| ≤ 524/125 := by
  rw [← abs_mul,abs_of_neg (b.oriented d x)]
  have hf := abs_le.mp (b.cost.scalar.eval (param s u.t (weaken d)) x)
  simp only [Gauge.N,normalLapse,TorusLapse.lapse,map_smul,map_add,map_one,smul_eq_mul,
    ← mul_assoc c,mul_div_cancel₀ _ u.branch]
  constructor <;> linarith

namespace Trajectory

variable (h : Trajectory u d ε γ)
include h

private theorem between (ht : t ∈ Ioo (-ε) ε) : uIcc (0:ℝ) t ⊆ Ioo (-ε) ε := by
  intro r hr
  exact ⟨(lt_min h.start.1 ht.1).trans_le hr.1,hr.2.trans_lt (max_lt h.start.2 ht.2)⟩

/-- It is the same elapsed proper time at every spatial point, and for
every choice of the normalized gauge witnesses. -/
theorem proper_eq (b b' : Gauge u) (x : Point) (ht : t ∈ Ioo (-ε) ε) :
    proper b γ t = ∫ r in (0:ℝ)..t, |eval x (b'.N (γ r))| := by
  apply intervalIntegral.integral_congr
  intro r hr
  have he := h.between ht hr
  have hd := h.inside r he
  have he' := (b.independent b' hd).1
  dsimp only
  rw [he',(h.pure r he |>.gauge hd b).1,map_smul,map_smul,map_one,map_one]

theorem proper_deriv (b : Gauge u) (ht : t ∈ Ioo (-ε) ε) :
    HasDerivAt (proper b γ) |eval 0 (b.N (γ t))| t := by
  have hc : ContinuousOn (fun r => |eval 0 (b.N (γ r))|) (Ioo (-ε) ε) := by
    intro r hr
    have hh : ContinuousAt (fun r => eval 0 (b.N (γ r))) r :=
      ((h.adm b hr).regular.lapse 0).continuousAt.comp
        (f := fun x : ℝ => (x,(0:Point))) (continuousAt_id.prodMk_nhds continuousAt_const)
    exact hh.abs.continuousWithinAt
  exact intervalIntegral.integral_hasDerivAt_right (hc.mono (h.between ht)).intervalIntegrable
    (hc.stronglyMeasurableAtFilter isOpen_Ioo _ ht) (hc.continuousAt (isOpen_Ioo.mem_nhds ht))

theorem proper_bounds (b : Gauge u) {t₁ t₂ : ℝ}
    (ht₁ : t₁ ∈ Ioo (-ε) ε) (ht₂ : t₂ ∈ Ioo (-ε) ε) (hle : t₁ ≤ t₂) :
    476/125 * (t₂-t₁) ≤ |c| * (proper b γ t₂ - proper b γ t₁) ∧
      |c| * (proper b γ t₂ - proper b γ t₁) ≤ 524/125 * (t₂-t₁) := by
  let f : ℝ → ℝ := fun r => |c| * proper b γ r
  have hd (r : ℝ) (hr : r ∈ Ioo (-ε) ε) : HasDerivAt f (|c| * |eval 0 (b.N (γ r))|) r :=
    (h.proper_deriv b hr).const_mul _
  have hc : ContinuousOn f (Ioo (-ε) ε) := fun r hr => (hd r hr).continuousAt.continuousWithinAt
  have hf : DifferentiableOn ℝ f (interior (Ioo (-ε) ε)) :=
    fun r hr => (hd r (interior_subset hr)).differentiableAt.differentiableWithinAt
  rw [mul_sub |c|]
  constructor
  · refine (convex_Ioo _ _).mul_sub_le_image_sub_of_le_deriv hc hf ?_ t₁ ht₁ t₂ ht₂ hle
    intro r hr
    rw [(hd _ (interior_subset hr)).deriv]
    exact (lapse_range b _ _).1
  · refine (convex_Ioo _ _).image_sub_le_mul_sub_of_deriv_le hc hf ?_ t₁ ht₁ t₂ ht₂ hle
    intro r hr
    rw [(hd _ (interior_subset hr)).deriv]
    exact (lapse_range b _ _).2

theorem proper_strict (b : Gauge u) : StrictMonoOn (proper b γ) (Ioo (-ε) ε) := by
  intro t₁ ht₁ t₂ ht₂ hlt
  have hp := (mul_pos (by norm_num : 0 < (476:ℝ)/125) (sub_pos.mpr hlt)).trans_le
    (h.proper_bounds b ht₁ ht₂ hlt.le).1
  exact sub_pos.mp (pos_of_mul_pos_right hp (abs_nonneg c))

end Trajectory

#print axioms Trajectory.proper_eq
#print axioms Trajectory.proper_deriv
#print axioms Trajectory.proper_bounds
#print axioms Trajectory.proper_strict


/-- Comparison expressed directly in proper time and the initial reading
speed. Neither bound requires a closed formula for the homogeneous orbit. -/
theorem Clock.proper_bounds {p : ℝ} {j : Fin 5} (h : Clock u j p ε γ)
    (b : Gauge u) {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Ioo (-ε) ε)
    (ht₂ : t₂ ∈ Ioo (-ε) ε) (hle : t₁ ≤ t₂) :
    (125/1048) * initialSpeed u j p * |c| * (proper b γ t₂ - proper b γ t₁) ≤
      signal u γ j t₂ - signal u γ j t₁ ∧
    signal u γ j t₂ - signal u γ j t₁ ≤
      (125/238) * initialSpeed u j p * |c| * (proper b γ t₂ - proper b γ t₁) := by
  obtain ⟨hl,hu⟩ := h.toTrajectory.proper_bounds b ht₁ ht₂ hle
  obtain ⟨hl',hu'⟩ := h.bounds ht₁ ht₂ hle
  constructor
  · linarith only [mul_le_mul_of_nonneg_left hu h.forward.le,hl']
  · linarith only [mul_le_mul_of_nonneg_left hl h.forward.le,hu']

#print axioms Clock.proper_bounds

end ADM.Quantum.TorusAtlas.Homogeneous
