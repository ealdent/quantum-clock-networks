import TorusMotionTaylorData
import TorusMotionNorm
import TorusMotionComplement

/-! # Transfer the uniform coefficient bound to the flat spatial average -/
noncomputable section
namespace ADM.Quantum.Motion.Taylor
open Filter Set TorusSpace Wheeler Finset
open scoped Topology ContDiff
open TorusAtlas (Atlas Ball)
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 880000

variable {s c : ℝ} {u : Atlas s c} {d : Input}

theorem step_sq (d : Input) (x : Point) :
    ‖stepWave d x‖^2 ≤ eval x (pair (waveQ d) (waveQ d)) := by
  rw [stepWave,Prod.norm_def,norm_zero,max_eq_left (norm_nonneg _)]
  simp only [pair,map_sum,← sq]
  have h := fun i => sum_nonneg (s:=univ) (fun j _ => sq_nonneg (eval x (waveQ d i j)))
  apply (Real.le_sqrt (norm_nonneg _) (sum_nonneg fun i _ => h i)).mp
  refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun i =>
    (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun j => ?_
  rw [Real.norm_eq_abs]
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs]
  exact (single_le_sum (f:=fun k => eval x (waveQ d i k)^2)
    (fun _ _ => sq_nonneg _) (mem_univ j)).trans (single_le_sum (fun k _ => h k) (mem_univ i))

theorem avg_step {C : ℝ} {f : R} (hc : 0 ≤ C)
    (h : ∀ x, |eval x f| ≤ C * ‖stepWave d x‖^2) :
    |avg f| ≤ C * M (waveQ d)^2 := by
  have hh (x : Point) : |eval x f| ≤ eval x (C • pair (waveQ d) (waveQ d)) := by
    rw [map_smul,smul_eq_mul]
    exact (h x).trans (mul_le_mul_of_nonneg_left (step_sq d x) hc)
  rw [M_sq,← smul_eq_mul,← map_smul]
  apply abs_le.mpr
  constructor
  · rw [← map_neg]
    exact LatticeGauge.compare fun x => by rw [map_neg]; exact (abs_le.mp (hh x)).1
  · exact LatticeGauge.compare fun x => (abs_le.mp (hh x)).2

theorem chart_gap (hd : Ball s u.t d) (x : Point) :
    eval x (restK (u.core d) (u.core (low d)) (waveQ d) (u.P (low d))) =
      gap kinetic (data u (low d) x) (stepWave d x) :=
  rest_gap (u.sym (low d)) (waveQ_free d).sym (split_metric hd) x

theorem low_pair (s : ℝ) :
    Tendsto (fun p : Input × Input => (low p.1,low p.2))
      (𝓝 (center s,center s)) (𝓝 (center s,center s)) :=
  ((low_tendsto s).comp (continuous_fst.tendsto _)).prodMk_nhds
    ((low_tendsto s).comp (continuous_snd.tendsto _))

/-- Keep the actual low displacement and the undifferentiated wave norm.
In particular there is no dependence on a Fourier cutoff. -/
theorem remainder_lip_low (u : Atlas s c) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ p in 𝓝 (center s,center s),
      waveQ p.1 = waveQ p.2 →
      |remainder u p.1 - remainder u p.2| ≤ K * ‖low p.1 - low p.2‖ * M (waveQ p.2)^2 := by
  obtain ⟨K,r,hK,hr,hg⟩ := gap_lip kinetic_center
  obtain ⟨C,hC,hC'⟩ := data_lip u
  have ht := (low_tendsto s).eventually (data_small u hr)
  have h₁ := continuous_fst.tendsto (center s,center s)
  have h₂ := continuous_snd.tendsto (center s,center s)
  refine ⟨K*C,by positivity,?_⟩
  filter_upwards [(low_pair s).eventually hC',h₁.eventually ht,h₂.eventually ht,
    h₂.eventually (step_small u hr),h₁.eventually u.near,h₂.eventually u.near]
      with p hp ha hb hh h₁' h₂' he
  rw [remainder,remainder,← map_sub]
  apply avg_step (by positivity)
  intro x
  have he' : stepWave p.1 x = stepWave p.2 x := by rw [stepWave,stepWave,he]
  rw [map_sub,chart_gap h₁',chart_gap h₂',he']
  apply (hg _ _ _ (ha x) (hb x) (hh x)).trans
  rw [mul_assoc K C]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hp x) hK.le) (sq_nonneg _)

#print axioms step_sq
#print axioms avg_step
#print axioms chart_gap
#print axioms low_pair
#print axioms remainder_lip_low
end ADM.Quantum.Motion.Taylor
