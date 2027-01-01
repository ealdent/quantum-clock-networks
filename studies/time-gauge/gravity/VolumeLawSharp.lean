import VolumeLawConcentrate
import VolumeLawCylinders

/-! # Sharp infimum even for each fixed law of smooth geometries
A single sequence of finite gauge transformations reaches the infimum
in the limit, regardless of the underlying law or its volume moments.
The infimum is never attained by a smooth geometry law.
-/
noncomputable section
namespace ADM.VolumeLaw
open TorusSpace Quantum MeasureTheory Real Set Filter Probe
open scoped Topology
set_option maxHeartbeats 1250000
set_option synthInstance.maxHeartbeats 225000

variable {u : ℝ}

theorem gap_bounded (hu : |u| < 1) (m : State) (i : Probe) : ‖gap hu m i‖ ≤ 2 := by
  rw [Real.norm_eq_abs,gap]
  apply (abs_sub _ _).trans
  exact (add_le_add (test_bounded i _) (test_bounded i _)).trans (by norm_num)

theorem gap_measurable (hu : |u| < 1) (i : Probe) : Measurable (fun m => gap hu m i) :=
  (after_measurable hu i).sub (before_measurable i)

def focus (n : ℕ) := pushConfig (depth_valid n) (π/4)

theorem gap_limit (hu : |u| < 1) (z : Q) (i : Probe) :
    Tendsto (fun n => gap hu (normalized (focus n z)) i) atTop (𝓝 (floorBound u)) := by
  let r := fun t : ℝ => eval ![t,0,0] (diff hu i)
  have hc : Continuous r := (smooth _).continuous.comp
    (show Continuous (fun t : ℝ => (![t,0,0] : Point)) by
      rw [continuous_pi_iff]
      intro j
      fin_cases j <;> simp <;> fun_prop)
  have hb (x : ℝ) : ‖r x‖ ≤ 2 := by
    have k := gap_bounded hu (State.atPoint ![x,0,0]) i
    rw [gap_eq] at k
    exact k
  have he (x : Point) : eval x (diff hu i) = r (x 0) := by
    unfold r
    rw [diff_eval,diff_eval]
    cases i <;> rfl
  have ht := concentration z (π/4) (diff hu i) hc hb he
  have hk : r (π/4) = floorBound u := by
    have e := corner_gap hu i
    rw [gap_eq] at e
    exact e
  rw [hk] at ht
  simp_rw [gap_eq]
  exact ht

theorem geometry_sharp (hp : 0 < u) (hu : |u| < 1) (z : Q) :
    IsGLB (range (fun n => loss hu (normalized (focus n z)))) (floorBound u) := by
  constructor
  · rintro _ ⟨n,rfl⟩
    exact (geometry_strict hp hu _).le
  · intro l hl
    have h : Tendsto (fun n => loss hu (normalized (focus n z))) atTop (𝓝 (floorBound u)) := by
      simpa only [max_self,abs_of_pos (floor_pos hp hu)] using
        ((gap_limit hu z east).abs.max (gap_limit hu z north).abs)
    exact ge_of_tendsto h (Eventually.of_forall fun n => hl (mem_range_self n))

attribute [local instance] cylinders

theorem focus_measurable (n : ℕ) : Measurable (focus n) := pullConfig_measurable _ _

def focusedLaw (ν : Measure Q) (n : ℕ) := (ν.map (focus n)).map normalized

variable (ν : Measure Q) [IsProbabilityMeasure ν]

instance focusedProbability (n : ℕ) : IsProbabilityMeasure (focusedLaw ν n) := by
  haveI : IsProbabilityMeasure (ν.map (focus n)) :=
    Measure.isProbabilityMeasure_map (focus_measurable n).aemeasurable
  exact Measure.isProbabilityMeasure_map normalized_measurable.aemeasurable

theorem bias_limit (hu : |u| < 1) (i : Probe) :
    Tendsto (fun n => bias (focusedLaw ν n) hu i) atTop (𝓝 (floorBound u)) := by
  have e (n : ℕ) : bias (focusedLaw ν n) hu i =
      ∫ z, gap hu (normalized (focus n z)) i ∂ν := by
    rw [bias_eq,focusedLaw,Measure.map_map normalized_measurable (focus_measurable n),
      integral_map (normalized_measurable.comp (focus_measurable n)).aemeasurable
        (gap_measurable hu i).aestronglyMeasurable]
    rfl
  have h : Tendsto (fun n => ∫ z, gap hu (normalized (focus n z)) i ∂ν) atTop
      (𝓝 (∫ _ : Q, floorBound u ∂ν)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => (2:ℝ))
    · exact fun n => ((gap_measurable hu i).comp
        (normalized_measurable.comp (focus_measurable n))).aestronglyMeasurable
    · exact integrable_const _
    · exact fun _ => Eventually.of_forall fun _ => gap_bounded _ _ _
    · exact Eventually.of_forall fun z => gap_limit hu z i
  rw [integral_const,Measure.real,measure_univ,ENNReal.toReal_one,one_smul] at h
  simp_rw [e]
  exact h

theorem focused_limit (hp : 0 < u) (hu : |u| < 1) :
    Tendsto (fun n => discrepancy (focusedLaw ν n) hu) atTop (𝓝 (floorBound u)) := by
  simpa only [max_self,abs_of_pos (floor_pos hp hu)] using
    ((bias_limit ν hu east).abs.max (bias_limit ν hu north).abs)

theorem orbit_sharp (hp : 0 < u) (hu : |u| < 1) :
    IsGLB (range (fun n => discrepancy (focusedLaw ν n) hu)) (floorBound u) ∧
    ∀ n, floorBound u < discrepancy (focusedLaw ν n) hu := by
  have hs (n : ℕ) : floorBound u < discrepancy (focusedLaw ν n) hu := by
    haveI : IsProbabilityMeasure (ν.map (focus n)) :=
      Measure.isProbabilityMeasure_map (focus_measurable n).aemeasurable
    exact cylinder_strict _ hp hu
  refine ⟨⟨?_,?_⟩,hs⟩
  · rintro _ ⟨n,rfl⟩
    exact (hs n).le
  · intro l hl
    exact ge_of_tendsto (focused_limit ν hp hu)
      (Eventually.of_forall fun n => hl (mem_range_self n))

theorem smooth_minimax (hp : 0 < u) (hu : |u| < 1) :
    IsGLB {d : ℝ | ∃ ρ : Measure Q, IsProbabilityMeasure ρ ∧ discrepancy (ρ.map normalized) hu = d}
      (floorBound u) := by
  constructor
  · rintro _ ⟨ρ,hρ,rfl⟩
    exact (cylinder_strict ρ hp hu).le
  · intro l hl
    let ρ : Measure Q := Measure.dirac (flat 0)
    haveI : IsProbabilityMeasure ρ := by unfold ρ; infer_instance
    apply ge_of_tendsto (focused_limit ρ hp hu)
    exact Eventually.of_forall fun n =>
      hl ⟨ρ.map (focus n),Measure.isProbabilityMeasure_map (focus_measurable n).aemeasurable,rfl⟩

#print axioms geometry_sharp
#print axioms bias_limit
#print axioms orbit_sharp
#print axioms smooth_minimax
end ADM.VolumeLaw
