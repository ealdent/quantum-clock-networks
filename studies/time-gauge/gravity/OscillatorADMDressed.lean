import OscillatorADMPatch

/-! # From the dressed Einstein operator to its represented leading normal -/
noncomputable section
namespace ADM.Quantum.Response
open TorusSpace Filter
open scoped Topology InnerProductSpace
open HalfFock (P embed Space)
open HalfFock.Oscillator (generator)
open HalfFock.Oscillator.Profile (Positive Solution)
open HalfFock.Oscillator.Approx
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 2200


/-- Finite sums of decaying powers also decay in any target norm after
an arbitrary fixed linear map. No topology on the full ADM wave space
and no continuity hypothesis on the linear map are needed. -/
theorem Series.read_limit {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {δ : ℝ} {f : ℝ → Op} (h : Series δ f) (hd : 0 < δ)
    (J : Wave →ₗ[ℂ] E) (w : Wave) :
    Tendsto (fun t => J (f t w)) atTop (𝓝 0) := by
  induction h with
  | term A d h =>
    simpa only [LinearMap.smul_apply,map_smul,zero_smul] using
      (ex_decay (show -d < 0 by linarith)).smul_const (J (A w))
  | zero => simp only [LinearMap.zero_apply,map_zero]; exact tendsto_const_nhds
  | add _ _ ih ik =>
    simpa only [LinearMap.add_apply,map_add,zero_add] using ih.add ik

theorem Tracks.read_limit {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {δ : ℝ} {f : ℝ → Op} {A : Op} (h : Tracks δ f A) (hd : 0 < δ)
    (J : Wave →ₗ[ℂ] E) (w : Wave) :
    Tendsto (fun t => J (f t w)) atTop (𝓝 (J (A w))) := by
  have a := (show Series δ _ from h).read_limit hd J w
  simpa only [LinearMap.sub_apply,map_sub,sub_add_cancel,zero_add] using a.add_const (J (A w))

namespace WaveGraph
variable {m c κ a b d Λ : ℝ} {u : Interaction} {σ : R}

/-- An algebraic continuation of one represented Hilbert slice off the
represented subspace. There is no canonical norm on those extra waves. -/
def Extends (hm : 0 < m) (hs : Positive σ) (J : Wave →ₗ[ℂ] Space) : Prop :=
  J.comp (represented m).subtype = slice hm hs

theorem extensions (hm : 0 < m) (hs : Positive σ) : ∃ J, Extends hm hs J :=
  (slice hm hs).exists_extend

theorem Extends.evaluate (hm : 0 < m) (hs : Positive σ)
    {J : Wave →ₗ[ℂ] Space} (e : Extends hm hs J) (w : represented m) :
    J w.val = slice hm hs w := LinearMap.congr_fun e w

theorem Extends.input_eq (hm : 0 < m) (hs : Positive σ)
    {J : Wave →ₗ[ℂ] Space} (e : Extends hm hs J) (w : tests m) :
    J w.val = value hm hs w := e.evaluate hm hs (input m w)

theorem Extends.action_eq (hm : 0 < m) (hs : Positive σ)
    {J : Wave →ₗ[ℂ] Space} (e : Extends hm hs J) (w : tests m) (c : ℝ) (r : R) :
    J (limitNormal c m r w.val) = action hm c hs r w :=
  e.evaluate hm hs (normal hm c r w)

/-- The norm limit is independent of the chosen continuation, even though
the prelimit wave can lack a profile representation. -/
theorem dressed_action (model : Model u κ b d) (branch : Branch Λ c) (phase : a*c = -4)
    (mass : κ = m^2 + rateH c^2) (hm : 0 < m) (hs : Positive σ)
    {J : Wave →ₗ[ℂ] Space} (e : Extends hm hs J) (w : tests m) (r : R) :
    Tendsto (fun t => J (dressed t c a m u Λ r w.val)) atTop (𝓝 (action hm c hs r w)) := by
  rw [←e.action_eq hm hs w c r]
  exact (dressed_limit model branch phase mass r).read_limit (by norm_num) J w.val

#print axioms extensions
#print axioms dressed_action
end WaveGraph
#print axioms Series.read_limit
#print axioms Tracks.read_limit
end ADM.Quantum.Response
