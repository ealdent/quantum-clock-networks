import OscillatorADMCompact

/-! # The exact propagator and local generator under uniform smoothing -/
noncomputable section
namespace ADM.Quantum.HalfFock.Oscillator.Approx
open TorusSpace Filter Axis Profile
open scoped InnerProductSpace ComplexConjugate Topology ContDiff
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 2200

namespace Smoothing
open Set
open Classical


variable {X : Type} {S T : Set R} {K : Band} {σ r : X → R}

private theorem uniform_eval {f : ℝ → ℝ} {F : ℕ → X → ℝ} {g : X → ℝ}
    (hc : ContinuousOn f K.interval) (h : Uniform F g)
    (a : ∀ n x, F n x ∈ K.interval) (b : ∀ x, g x ∈ K.interval) :
    Uniform (fun n x => f (F n x)) (fun x => f (g x)) := by
  have k : IsCompact K.interval := isCompact_Icc
  obtain ⟨B,hB⟩ := (k.image_of_continuousOn hc.norm).bddAbove
  refine ⟨⟨max B 1,lt_of_lt_of_le one_pos (le_max_right _ _),fun x =>
    (hB (mem_image_of_mem _ (b x))).trans (le_max_left _ _)⟩,?_⟩
  intro ε he
  obtain ⟨δ,hd,u⟩ := Metric.uniformContinuousOn_iff.mp (k.uniformContinuousOn_of_continuous hc) ε he
  filter_upwards [h.close δ hd] with n hn x
  rw [←dist_eq_norm]
  exact u _ (a n x) _ (b x) (by rw [dist_eq_norm]; exact hn x)

theorem composed (h : CompactSet S) (hs : ∀ x, σ x ∈ S)
    (b : ∀ s ∈ S, ∀ y, eval y s ∈ K.interval) {f : ℝ → ℝ} (hc : ContinuousOn f K.interval)
    {A : R → R} (ha : ∀ s, Profile.Positive s → ∀ y, eval y (A s) = f (eval y s)) :
    Labels (fun n x => A ((smoothMap n).map (σ x))) (fun x => A (σ x)) := by
  have a (n : ℕ) (x : X) := (smoothMap n).keeps _ (b _ (hs x))
  have p (x : X) : Profile.Positive (σ x) := fun y => K.positive.trans_le (b _ (hs x) y).1
  have pn (n : ℕ) (x : X) : Profile.Positive ((smoothMap n).map (σ x)) :=
    fun y => K.positive.trans_le (a n x y).1
  unfold Labels
  simp only [ha _ (pn _ _),ha _ (p _)]
  exact uniform_eval hc (labels h σ hs) (fun n x => a n x.1 x.2) (fun x => b _ (hs x.1) x.2)

theorem rate_labels (h : CompactSet S) (hs : ∀ x, σ x ∈ S)
    (b : ∀ s ∈ S, ∀ y, eval y s ∈ K.interval) (k : CompactSet T) (hr : ∀ x, r x ∈ T) :
    Labels (fun n x => rate ((smoothMap n).map (r x)) ((smoothMap n).map (σ x)))
      (fun x => rate (r x) (σ x)) := by
  have v : ContinuousOn (fun z : ℝ => z⁻¹) K.interval :=
    continuousOn_id.inv₀ fun _ hz => (K.positive.trans_le hz.1).ne'
  have a := composed h hs b v (A := rate 1) (fun _ hp y => by rw [rate_eval _ hp,map_one,one_div])
  have e (t u : R) : rate t u = t * rate 1 u := by
    unfold rate
    split <;> simp
  simp only [e (r _),e ((smoothMap _).map (r _))]
  exact (labels k r hr).mul a

theorem spin_tracks (h : CompactSet S) (hs : ∀ x, σ x ∈ S)
    (b : ∀ s ∈ S, ∀ y, eval y s ∈ K.interval) (t : ℝ) (p : P) :
    Tracks (fun n x => spin (t • logR ((smoothMap n).map (σ x))) p)
      (fun x => spin (t • logR (σ x)) p) := by
  have w : ContinuousOn (fun z => t * Real.log z) K.interval :=
    continuousOn_const.mul (Real.continuousOn_log.mono (fun _ hz => (K.positive.trans_le hz.1).ne'))
  have a := composed h hs b (Real.continuous_cos.comp_continuousOn w)
    (A := fun s => cosProfile (t • logR s))
    (fun _ hp y => by rw [cos_eval,map_smul,smul_eq_mul,log_eval hp]; rfl)
  have g := composed h hs b (Real.continuous_sin.comp_continuousOn w)
    (A := fun s => sinProfile (t • logR s))
    (fun _ hp y => by rw [sin_eval,map_smul,smul_eq_mul,log_eval hp]; rfl)
  induction p using creation_induction with
  | const z => simp only [spin_lit]; exact .const z
  | add _ _ ih ik => simp only [map_add]; exact .add ih ik
  | scale z _ ih => simp only [map_smul]; exact .smul z ih
  | step f _ ih =>
    simp only [spin_rise]
    exact .add (.up (a.mul (.constant f)) ih) (.smul Complex.I (.up (g.mul (.constant f)) ih))

theorem core_tracks (h : CompactSet S) (hs : ∀ x, σ x ∈ S)
    (b : ∀ s ∈ S, ∀ y, eval y s ∈ K.interval) (m c : ℝ) (σ₀ : R) (p : P) :
    Tracks (fun n x => onCore m c σ₀ ((smoothMap n).map (σ x)) p)
      (fun x => onCore m c σ₀ (σ x) p) := by
  simp only [onCore_spin]
  exact spin_tracks h hs b _ _

#print axioms composed
#print axioms rate_labels
#print axioms core_tracks
end Smoothing
end ADM.Quantum.HalfFock.Oscillator.Approx
