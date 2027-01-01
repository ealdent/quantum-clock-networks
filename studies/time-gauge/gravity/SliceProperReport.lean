import SliceProperBase

/-! # Fixed global reading maps for both directions of calibration -/
noncomputable section
namespace ADM.Slice.Proper
open Set Filter MeasureTheory
open scoped Topology InnerProductSpace
open Quantum.Motion (Launch)
open Quantum.TorusAtlas (Atlas Gauge)
open Quantum.TorusAtlas.Homogeneous (proper)
open Quantum.TorusAtlas.Homogeneous.Einstein (clockValue durations)
set_option synthInstance.maxHeartbeats 310000
set_option synthInstance.maxSize 3600
set_option maxHeartbeats 1350000

variable {s c a p T ε t r : ℝ} {u : Atlas s c} {j : Fin 5}
  {γ : ℝ → Quantum.TorusAtlas.State}

private def trim (l h y : ℝ) : ℝ := max l (min h y)

private theorem trim_distance (l h x y : ℝ) :
    |trim l h x - trim l h y| ≤ |x-y| := by
  have hp := abs_min_sub_min_le_max h x h y
  have hq := abs_max_sub_max_le_max l (min h x) l (min h y)
  simpa only [trim,sub_self,abs_zero,max_eq_right (abs_nonneg (x-y))] using
    hq.trans (max_le_max le_rfl hp)

private theorem trim_fix {l h y : ℝ} (hy : y ∈ Icc l h) : trim l h y = y := by
  rw [trim,min_eq_right hy.2,max_eq_right hy.1]

private theorem continuous_bound {f : ℝ → ℝ} {C : ℝ} (hc : 0 ≤ C)
    (h : ∀ y z : ℝ, |f y - f z| ≤ C * |y-z|) : Continuous f := by
  apply LipschitzWith.continuous (K := ⟨C,hc⟩)
  rw [lipschitzWith_iff_dist_le_mul]
  intro y z
  rw [Real.dist_eq,Real.dist_eq]
  exact h y z

/-- Evaluate a fixed canonical slice table, clipping arbitrary real reports to
the launch window before reading the expansion stamp. No gauge choice enters. -/
def encode (u : Atlas s c) (γ : ℝ → Quantum.TorusAtlas.State) (T y : ℝ) : ℝ :=
  clockValue u (γ (Fiber.clipped T y)) 0 - clockValue u (γ 0) 0

/-- Invert on the closed launch interval after clipping to its proper range. -/
def decode (b : Gauge u) (γ : ℝ → Quantum.TorusAtlas.State) (T y : ℝ) : ℝ :=
  Function.invFunOn (τ b γ) (Icc (-T) T) (trim (τ b γ (-T)) (τ b γ T) y)

variable (q : Launch u a j p T ε γ) (b : Gauge u)
include q

theorem encode_eq (y : ℝ) : encode u γ T y = τ b γ (Fiber.clipped T y) :=
  (normal_time q b (abs_le.mpr (Fiber.clipped_mem q.duration.le y)) 0).2.2

theorem encode_exact (ht : |t| ≤ T) : encode u γ T t = τ b γ t := by
  rw [encode_eq q b,Fiber.clipped_eq ht]

theorem encode_bound (y z : ℝ) :
    |encode u γ T y - encode u γ T z| ≤ fast c * |y-z| := by
  obtain ⟨b⟩ := Quantum.TorusAtlas.gauge_exists u
  rw [encode_eq q b,encode_eq q b]
  exact (comparison q b (abs_le.mpr (Fiber.clipped_mem q.duration.le z))
    (abs_le.mpr (Fiber.clipped_mem q.duration.le y))).2.trans
    (mul_le_mul_of_nonneg_left (trim_distance (-T) T y z) (fast_pos u.branch).le)

theorem encode_continuous : Continuous (encode u γ T) :=
  continuous_bound (fast_pos u.branch).le (encode_bound q)

private theorem range_ends :
    τ b γ (-T) ≤ τ b γ T := by
  have h := neg_le_self q.duration.le
  exact (strict q b).monotoneOn (left_mem_Icc.mpr h) (right_mem_Icc.mpr h) h

theorem decode_mem (y : ℝ) :
    |decode b γ T y| ≤ T ∧
    τ b γ (decode b γ T y) = max (τ b γ (-T)) (min (τ b γ T) y) := by
  have hi : trim (τ b γ (-T)) (τ b γ T) y ∈ Icc (τ b γ (-T)) (τ b γ T) :=
    ⟨le_max_left _ _,max_le (range_ends q b) (min_le_left _ _)⟩
  have h := Function.invFunOn_pos (onto q b le_rfl le_rfl (neg_le_self q.duration.le) hi)
  exact ⟨abs_le.mpr h.1,h.2⟩

theorem decode_exact (ht : |t| ≤ T) : decode b γ T (τ b γ t) = t := by
  have h := neg_le_self q.duration.le
  have hi := (strict q b).monotoneOn
  have he : τ b γ t ∈ Icc (τ b γ (-T)) (τ b γ T) :=
    ⟨hi (left_mem_Icc.mpr h) (abs_le.mp ht) (abs_le.mp ht).1,
      hi (abs_le.mp ht) (right_mem_Icc.mpr h) (abs_le.mp ht).2⟩
  have hd := decode_mem q b (τ b γ t)
  exact (strict q b).injOn (abs_le.mp hd.1) (abs_le.mp ht) (hd.2.trans (trim_fix he))

theorem decode_bound (y z : ℝ) :
    |decode b γ T y - decode b γ T z| ≤ |y-z| / slow c := by
  have hy := decode_mem q b y
  have hz := decode_mem q b z
  rw [le_div_iff₀ (rates u.branch).1,mul_comm]
  refine (comparison q b hz.1 hy.1).1.trans ?_
  rw [hy.2,hz.2]
  exact trim_distance _ _ y z

theorem decode_continuous : Continuous (decode b γ T) := by
  refine continuous_bound (inv_nonneg.mpr (rates u.branch).1.le) (fun y z => ?_)
  rw [inv_mul_eq_div]
  exact decode_bound q b y z

theorem decode_independent (b' : Gauge u) (y : ℝ) :
    decode b γ T y = decode b' γ T y := by
  obtain ⟨h₁,he⟩ := decode_mem q b y
  obtain ⟨h₂,hf⟩ := decode_mem q b' y
  apply (strict q b).injOn (abs_le.mp h₁) (abs_le.mp h₂)
  have hT : |T| ≤ T := (abs_of_pos q.duration).le
  rw [he,gauge_independent q b b' h₂,hf,gauge_independent q b b' hT,
    gauge_independent q b b' (show |-T| ≤ T by rwa [abs_neg])]

#print axioms encode_exact
#print axioms encode_continuous
#print axioms decode_exact
#print axioms decode_continuous
#print axioms decode_independent
end ADM.Slice.Proper
