import OscillatorADMSlice

/-! # Restrict the derived leading Einstein operator on actual waves -/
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

namespace WaveGraph
variable {m c : ℝ} {σ : R} {F : R → P} {Ψ : R → Space}


def input (m : ℝ) : tests m →ₗ[ℂ] represented m := Submodule.inclusion (tests_le m)

def normal (hm : 0 < m) (c : ℝ) (r : R) : tests m →ₗ[ℂ] represented m where
  toFun v := ⟨limitNormal c m r v.val,by
    obtain ⟨G,hg,_⟩ := (joint v).normal hm c r
    exact ⟨G,hg⟩⟩
  map_add' v w := Subtype.ext (map_add (limitNormal c m r) _ _)
  map_smul' z v := Subtype.ext (map_smul (limitNormal c m r) _ _)

theorem normal_apply (hm : 0 < m) (c : ℝ) (r : R) (v : tests m) :
    (normal hm c r v).val = limitNormal c m r v.val := rfl

def value (hm : 0 < m) (hs : Positive σ) : tests m →ₗ[ℂ] Space :=
  (slice hm hs).comp (input m)

def action (hm : 0 < m) (c : ℝ) (hs : Positive σ) (r : R) : tests m →ₗ[ℂ] Space :=
  (slice hm hs).comp (normal hm c r)

theorem value_eq (hm : 0 < m) (hs : Positive σ)
    {v : tests m} (h : Cylinder m v.val F) :
    value hm hs v = embed (F σ) :=
  slice_eq hm hs (input m v) h.represents

theorem action_eq (hm : 0 < m) (c : ℝ) (hs : Positive σ) (r : R)
    {v : tests m} (h : Cylinder m v.val F) :
    action hm c hs r v = residual m (rateH c) F σ r := by
  obtain ⟨G,g,e⟩ := h.normal_residual hm c r
  exact (slice_eq hm hs (normal hm c r v) g).trans (e σ hs)

theorem action_zero (hm : 0 < m) (c : ℝ) (r : R) (v : tests m) :
    limitNormal c m r v.val = 0 ↔ ∀ σ, ∀ hs : Positive σ, action hm c hs r v = 0 := by
  have e : limitNormal c m r v.val = 0 ↔ normal hm c r v = 0 := by
    constructor
    · intro h
      exact Subtype.ext h
    · intro h
      exact congrArg (fun w : represented m => w.val) h
  rw [e,faithful hm]
  simp only [map_zero,action,LinearMap.comp_apply]

theorem all_zero (hm : 0 < m) (hc : rateH c ≠ 0) (v : tests m) :
    (∀ r σ, ∀ hs : Positive σ, action hm c hs r v = 0) ↔
      ∃ z : ℂ, v.val = z • HJ.seed := by
  simp only [←action_zero hm c _ v]
  exact (joint v).kernel hm hc

theorem value_lift (hm : 0 < m) (hs : Positive σ) (h : Section F) :
    value hm hs (lift m h) = embed (F σ) :=
  value_eq hm hs (lift_spec _ h)

theorem action_lift (hm : 0 < m) (c : ℝ) (hs : Positive σ) (r : R) (h : Section F) :
    action hm c hs r (lift m h) = residual m (rateH c) F σ r :=
  action_eq hm c hs r (lift_spec _ h)

#print axioms normal_apply
#print axioms value_eq
#print axioms action_eq
#print axioms action_zero
#print axioms all_zero
#print axioms value_lift
#print axioms action_lift
end WaveGraph
end ADM.Quantum.Response
