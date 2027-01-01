import SliceEndpointBand
import SliceEndpointUniformBase

/-! # Translating and reflecting both characteristic endpoints -/
noncomputable section
namespace ADM.Slice.Endpoint.Band
open Filter
open scoped Topology
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1000000

variable {Ω : Type} [TopologicalSpace Ω] (p : Band Ω)

def shift (L : ℝ) : Band Ω where
  r := p.r
  a := p.a + ContinuousMap.const Ω L
  b := p.b + ContinuousMap.const Ω L
  pos := p.pos
  gap ω := add_lt_add_right (p.gap ω) L

def reflect : Band Ω where
  r := p.r
  a := -p.b
  b := -p.a
  pos := p.pos
  gap ω := neg_lt_neg (p.gap ω)

theorem positive_shift [CompactSpace Ω] : ∃ L : ℝ, (p.shift L).Positive := by
  refine ⟨‖p.b‖+1,?_⟩
  intro ω
  change 0 < p.b ω + (‖p.b‖+1)
  linarith only [p.b.neg_norm_le_apply ω]

theorem shift_q (L : ℝ) {t : ℝ} (ht : 0 < 1-L*t) (ω : Ω) :
    q ((p.shift L).a ω) ((p.shift L).b ω) t =
      (1-L*t)^2 * q (p.a ω) (p.b ω) (t/(1-L*t)) := by
  change q (p.a ω+L) (p.b ω+L) t = _
  unfold q
  field_simp [ht.ne']
  ring

theorem shift_halfSq (L : ℝ) (ω : Ω) :
    halfSq ((p.shift L).a ω) ((p.shift L).b ω) = halfSq (p.a ω) (p.b ω) := by
  change halfSq (p.a ω+L) (p.b ω+L) = _
  unfold halfSq
  ring

theorem reflect_q (t : ℝ) (ω : Ω) :
    q (p.reflect.a ω) (p.reflect.b ω) t = q (p.a ω) (p.b ω) (-t) := by
  change q (-p.b ω) (-p.a ω) t = _
  unfold q
  ring

theorem reflect_halfSq (ω : Ω) :
    halfSq (p.reflect.a ω) (p.reflect.b ω) = halfSq (p.a ω) (p.b ω) := by
  change halfSq (-p.b ω) (-p.a ω) = _
  unfold halfSq
  ring

theorem shift_sqrt (L : ℝ) {t : ℝ} (ht : 0 < 1-L*t) (ω : Ω) :
    Real.sqrt (q ((p.shift L).a ω) ((p.shift L).b ω) t) =
      (1-L*t) * Real.sqrt (q (p.a ω) (p.b ω) (t/(1-L*t))) := by
  rw [p.shift_q L ht,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq ht.le]

theorem shift_root (L : ℝ) {t : ℝ} (ht : 0 < 1-L*t) :
    (p.shift L).root t = (1-L*t) • p.root (t/(1-L*t)) := by
  ext ω
  change p.r ω * Real.sqrt (q ((p.shift L).a ω) ((p.shift L).b ω) t) =
    (1-L*t) * (p.r ω * Real.sqrt (q (p.a ω) (p.b ω) (t/(1-L*t))))
  rw [p.shift_sqrt L ht,mul_left_comm]

theorem denom_near (L : ℝ) : ∀ᶠ t in 𝓝 (0:ℝ), 0 < 1-L*t :=
  (show Continuous (fun t : ℝ => 1-L*t) by fun_prop).continuousAt.eventually
    (lt_mem_nhds (by simp))

theorem shift_root_near (L : ℝ) :
    ∀ᶠ t in 𝓝 (0:ℝ), (p.shift L).root t = (1-L*t) • p.root (t/(1-L*t)) :=
  (denom_near L).mono fun _ ht => p.shift_root L ht

theorem shift_tendsto (L : ℝ) :
    Tendsto (fun t : ℝ => t/(1-L*t)) (𝓝 0) (𝓝 0) := by
  have hc : ContinuousAt (fun t : ℝ => t/(1-L*t)) 0 := by fun_prop (disch := simp)
  simpa using hc.tendsto

theorem reflect_root (t : ℝ) : p.reflect.root t = p.root (-t) := by
  ext ω
  change p.r ω * Real.sqrt (q (p.reflect.a ω) (p.reflect.b ω) t) =
    p.r ω * Real.sqrt (q (p.a ω) (p.b ω) (-t))
  rw [p.reflect_q]

#print axioms positive_shift
#print axioms shift_root_near
#print axioms shift_tendsto
#print axioms reflect_root

end ADM.Slice.Endpoint.Band
