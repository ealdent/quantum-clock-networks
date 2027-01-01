import ConeSignVolume

/-! # An explicit compact tensor packet with a signed volume reading

The packet is the twice-integrated positive part, evaluated at 1−x².
Its support is exactly (−1,1). All estimates use normalized laws. -/
noncomputable section
namespace ADM.Cone.Volume
open Set KG
open scoped Interval ContDiff ENat
set_option maxHeartbeats 950000

private def prim (f : ℝ → ℝ) (s : ℝ) := ∫ r in (0:ℝ)..s, f r

private theorem prim_c1 {f : ℝ → ℝ} (hf : Continuous f) :
    ContDiff ℝ 1 (prim f) := by
  have h (x : ℝ) := (hf.integral_hasStrictDerivAt 0 x).hasDerivAt
  rw [contDiff_one_iff_deriv]
  refine ⟨fun x => (h x).differentiableAt, ?_⟩
  rw [show deriv (prim f) = f from funext fun x => (h x).deriv]
  exact hf

private theorem prim_c2 {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) :
    ContDiff ℝ 2 (prim f) := by
  have h (x : ℝ) := (hf.continuous.integral_hasStrictDerivAt 0 x).hasDerivAt
  rw [show (2 : WithTop ℕ∞) = 1+1 by norm_num, contDiff_succ_iff_deriv]
  refine ⟨fun x => (h x).differentiableAt, by simp, ?_⟩
  rw [show deriv (prim f) = f from funext fun x => (h x).deriv]
  exact hf

private theorem prim_zero {f : ℝ → ℝ} (hf : ∀ x, x ≤ 0 → f x = 0)
    (s : ℝ) (hs : s ≤ 0) : prim f s = 0 := by
  have e : (∫ x in (0:ℝ)..s, f x) = (∫ _ in (0:ℝ)..s, (0:ℝ)) := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_ge hs] at hx
    exact hf x hx.2
  simpa only [prim, intervalIntegral.integral_zero] using e

private theorem prim_pos {f : ℝ → ℝ} (hf : Continuous f) (h : ∀ x, 0 < x → 0 < f x)
    (s : ℝ) (hs : 0 < s) : 0 < prim f s :=
  intervalIntegral.intervalIntegral_pos_of_pos_on (hf.intervalIntegrable 0 s)
    (fun x hx => h x hx.1) hs

def shapePacket (x : ℝ) : ℂ :=
  (prim (prim (fun r => max r 0)) (1-x^2) : ℝ)

theorem shapePacket_c2 : ContDiff ℝ 2 shapePacket := by
  have hc : Continuous (fun r : ℝ => max r 0) := continuous_id.max continuous_const
  exact Complex.ofRealCLM.contDiff.comp
    ((prim_c2 (prim_c1 hc)).comp (f := fun x : ℝ => 1-x^2) (by fun_prop))

theorem shapePacket_zero {x : ℝ} (hx : 1 ≤ x^2) : shapePacket x = 0 := by
  have h := prim_zero (prim_zero (f := fun r : ℝ => max r 0)
    (fun _ h => max_eq_right h)) (1-x^2) (sub_nonpos.mpr hx)
  exact Complex.ofReal_eq_zero.mpr h

theorem shapePacket_pos {x : ℝ} (hx : x^2 < 1) : 0 < (shapePacket x).re := by
  have hc : Continuous (fun r : ℝ => max r 0) := continuous_id.max continuous_const
  exact prim_pos (prim_c1 hc).continuous (prim_pos hc
    (fun r h => h.trans_le (le_max_left r 0))) (1-x^2) (sub_pos.mpr hx)

theorem shapePacket_positive : Sign.Positive shapePacket := by
  apply Sign.positive_ofReal
  intro x
  rcases lt_or_ge (x^2) 1 with h|h
  · exact (shapePacket_pos h).le
  · change 0 ≤ (shapePacket x).re
    rw [shapePacket_zero h]
    exact le_rfl

theorem shapePacket_compact : HasCompactSupport shapePacket := by
  refine HasCompactSupport.intro (isCompact_Icc (a := (-1:ℝ)) (b := 1)) ?_
  intro x hx
  apply shapePacket_zero
  by_contra! h
  apply hx
  constructor <;> nlinarith [sq_nonneg (x-1), sq_nonneg (x+1)]

theorem shapePacket_ne : shapePacket ≠ 0 := by
  intro h
  have e := shapePacket_pos (x := 0) (by norm_num)
  rw [h] at e
  exact lt_irrefl _ e

theorem shapePacket_support : Function.support shapePacket = Ioo (-1) 1 := by
  ext x
  rw [Function.mem_support, mem_Ioo]
  constructor
  · intro hn
    have h : x^2 < 1 := lt_of_not_ge fun h => hn (shapePacket_zero h)
    constructor <;> nlinarith [sq_nonneg (x-1),sq_nonneg (x+1)]
  · rintro ⟨h₁,h₂⟩ he
    have h : x^2 < 1 := by nlinarith [mul_pos (sub_pos.mpr h₁) (sub_pos.mpr h₂)]
    have hp := shapePacket_pos h
    rw [he] at hp
    exact lt_irrefl _ hp

/-- Each positive action normalization and each tensor frequency give
a signed volume clock, including the zero initial phase-rate case. -/
theorem explicit_tensor_clock {M : ℝ} (hm : 0 < M) (c : ℝ) (k : ℕ) :
    ∃ Ψ, Physical (speed M) (M*c) (coupling M k) Ψ ∧ Starts (M*c) shapePacket Ψ ∧
      InjOn (fun V => tail (slice Ψ V)) (Ioi 0) :=
  tensor_signed_clock hm c k shapePacket_c2 shapePacket_compact shapePacket_ne shapePacket_positive

#print axioms shapePacket_c2
#print axioms shapePacket_positive
#print axioms shapePacket_compact
#print axioms shapePacket_ne
#print axioms shapePacket_support
#print axioms explicit_tensor_clock
end ADM.Cone.Volume
