import LocalHessianObstruction

/-! # What can survive between two polarizations

On each fixed lattice ray, translation and dilation reduce the response
to an alternating pairing between the cosine and sine amplitudes. Its
restriction to any two chosen polarizations is a multiple of their
oriented area. No relation between different rays is used here. -/
noncomputable section
namespace ADM.Quantum.LocalHessian
open TorusSpace Wheeler HJ
open Filter
open scoped Topology
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1800000

local notation "v₀" => region.calculus.value

theorem pullFields_add (k : ℕ) (b : Point) (v w : Fields J) :
    pullFields k b (v+w) = pullFields k b v + pullFields k b w :=
  funext fun j => map_add _ (v j) (w j)

theorem profile_add (A D : J → ℝ) (f : R) :
    profile (A + D) f = profile A f + profile D f := by
  funext j
  exact add_smul (A j) (D j) f

theorem profile_scale (a : ℝ) (A : J → ℝ) (f : R) :
    profile (a • A) f = a • profile A f := by
  funext j
  exact mul_smul a (A j) f

private theorem profile_neg (A : J → ℝ) (f : R) :
    profile A (-f) = profile (-A) f := by
  funext j
  simp [profile]

private theorem first_S (p : Lattice) (r : ℝ) : S p r 1 = sine p r := by
  apply eval_ext
  intro x
  simp [S_eval,sine_eval]

private theorem first_C (p : Lattice) (r : ℝ) : C p r 1 = cosine p r := by
  apply eval_ext
  intro x
  simp [C_eval,cosine_eval]

private theorem quarter_turn {p : Lattice} (hp : p ≠ 0) (r : ℝ) :
    ∃ b : Point, pull 1 b (sine p r) = cosine p r ∧ pull 1 b (cosine p r) = -sine p r := by
  obtain ⟨b,hb⟩ := quarter hp
  refine ⟨b,(hb r 1).trans (first_C p r),?_⟩
  have e : cosine p r = sine p (r + Real.pi/2) := by
    apply eval_ext
    intro x
    rw [sine_eval,cosine_eval,← add_assoc,Real.sin_add_pi_div_two]
  rw [e,hb]
  change C p (r + Real.pi/2) 1 = _
  apply eval_ext
  intro x
  rw [first_C,cosine_eval,← add_assoc,Real.cos_add_pi_div_two,map_neg,sine_eval]

def channel (B : Module.End ℝ (Fields J)) (p : Lattice) (r : ℝ) (A D : J → ℝ) :=
  pairing (B (profile A (cosine p r))) (profile D (sine p r)) +
  pairing (B (profile D (sine p r))) (profile A (cosine p r))

variable {F : Q → ℝ} {B : Module.End ℝ (Fields J)} (h : HasLocal F B)
    (hc : Cover F) (hs : Scale F) {p : Lattice} (hp : p ≠ 0)

include h hc hs hp

theorem channel_eq (r : ℝ) (A D : J → ℝ) :
    response B (profile A (cosine p r) + profile D (sine p r)) = channel B p r A D := by
  have ha := (standing_both h hc hs hp A r (k := 1) one_pos).2
  rw [first_C] at ha
  have hd := standing_zero h hc hs hp D r
  simp only [response,channel,map_add,LinearMap.add_apply] at ha hd ⊢
  rw [ha,hd,zero_add,add_zero,add_comm]

theorem channel_skew (r : ℝ) (A D : J → ℝ) :
    channel B p r A D = -channel B p r D A := by
  obtain ⟨b,hb,eb⟩ := quarter_turn hp r
  have e := response_cover h hc hs (k := 1) one_pos b
    (profile A (cosine p r) + profile D (sine p r))
  rw [pullFields_add,pull_profile,pull_profile,hb,eb,profile_neg,add_comm,
    channel_eq h hc hs hp,channel_eq h hc hs hp,Nat.cast_one,one_pow,one_mul] at e
  rw [← e]
  have hn : profile (-A) (sine p r) = -profile A (sine p r) := by
    funext j
    simp [profile]
  rw [channel,channel,hn,map_neg,map_neg,map_neg,LinearMap.neg_apply,neg_add]

theorem channel_area (r : ℝ) (A D : J → ℝ) (a b c d : ℝ) :
    channel B p r (a • A + c • D) (b • A + d • D) =
      (a*d-b*c) * channel B p r A D := by
  have hx : channel B p r A A = 0 := by linarith [channel_skew h hc hs hp r A A]
  have hy : channel B p r D D = 0 := by linarith [channel_skew h hc hs hp r D D]
  have hz := channel_skew h hc hs hp r D A
  simp only [channel,profile_add,profile_scale,map_add,map_smul,
    LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul] at hx hy hz ⊢
  linear_combination a*b*hx + c*d*hy + b*c*hz

theorem plane_response (r : ℝ) (A D : J → ℝ) (a b c d : ℝ) {k : ℕ} (hk : 0 < k) :
    response B (profile (a • A + c • D) (C p r k) + profile (b • A + d • D) (S p r k)) =
      (k:ℝ)^3 * ((a*d-b*c) * channel B p r A D) := by
  have e := response_cover h hc hs hk 0
    (profile (a • A + c • D) (cosine p r) + profile (b • A + d • D) (sine p r))
  rw [pullFields_add,pull_profile,pull_profile,channel_eq h hc hs hp,
    channel_area h hc hs hp] at e
  exact e

#print axioms channel_skew
#print axioms plane_response
end ADM.Quantum.LocalHessian
