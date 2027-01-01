import SliceSignalBase

/-! # Recovering scale and normalized shear from the metric at one point -/
noncomputable section
namespace ADM.Slice.Signal
open Filter Set Pair
open scoped Topology InnerProductSpace
open Quantum.TorusAtlas (Atlas Gauge)
open Quantum.TorusAtlas.Homogeneous (reading signal scaleSquared scale_exact reading_exact
  initialSpeed line_eq spatial_eq)
open Quantum.Motion (Launch)
open Quantum.Motion.Readout (pointer speed speed_pos)
open Quantum.TorusModuli (basis matrix)
open TorusSpace (R eval avg avg_one)
open Fiber (clipped clipped_eq clipped_mem covSignal cov_cont cov_bound segment_field segment_block)
set_option synthInstance.maxHeartbeats 360000
set_option synthInstance.maxSize 3800
set_option maxHeartbeats 1600000

variable {s c a T ε p r t : ℝ} {u : Atlas s c} {j : Fin 5}
  {γ : ℝ → Quantum.TorusAtlas.State}

/-- One third of the reference trace. -/
def third : Tensor ℝ := (3:ℝ)⁻¹ • (ADM.delta : Tensor ℝ)

/-- The trace-free projection, in units of the observation radius. -/
def weight (a : ℝ) (j : Fin 5) : Tensor ℝ := a⁻¹ • matrix (Pi.single j 1)

/-- One time-independent set of coefficients for a purely linear reading. -/
def ruler (a : ℝ) (j : Fin 5) : Tensor ℝ := third + weight a j

def size (s T r : ℝ) : ℝ := Real.exp (2 * (s + clipped T r))

def value (u : Atlas s c) (a T : ℝ) (γ : ℝ → Quantum.TorusAtlas.State)
    (j : Fin 5) (r : ℝ) : ℝ := pointer u a γ j (clipped T r)

theorem mix_third (q : Launch u a j p T ε γ) (b : Gauge u) (x : X) (r : ℝ) :
    mix b γ T x third r = size s T r := by
  have hd (i k : I) : (ADM.delta : Tensor R) i k = (ADM.delta : Tensor ℝ) i k • (1:R) := by
    by_cases h : i = k <;> simp [ADM.delta,h]
  have ht := abs_le.mpr (clipped_mem q.segment.time r)
  rw [third,mix_smul,mix_avg q b x hd,← div_eq_inv_mul,← scaleSquared,
    scale_exact (q.clock.inside _ (q.inside ht)),q.segment.scale ht,size]

theorem mix_weight (q : Launch u a j p T ε γ) (b : Gauge u) (x : X) (r : ℝ) :
    mix b γ T x (weight a j) r = size s T r * value u a T γ j r := by
  have hB (i k : I) : basis j i k = matrix (Pi.single j 1) i k • (1:R) := rfl
  have ht := abs_le.mpr (clipped_mem q.segment.time r)
  rw [weight,mix_smul,mix_avg q b x hB,value,pointer,signal,Quantum.TorusAtlas.Homogeneous.reading,
    scale_exact (q.clock.inside _ (q.inside ht)),q.segment.scale ht, size,
    mul_left_comm, mul_div_cancel₀ _ (Real.exp_pos _).ne']

theorem mix_ruler (q : Launch u a j p T ε γ) (b : Gauge u) (x : X) (r : ℝ) :
    mix b γ T x (ruler a j) r = size s T r * (1 + value u a T γ j r) := by
  rw [ruler,mix_add,mix_third q,mix_weight q,mul_add,mul_one]

theorem value_eq (q : Launch u a j p T ε γ) (b : Gauge u) (x : X) (r : ℝ) :
    value u a T γ j r = mix b γ T x (weight a j) r / mix b γ T x third r := by
  rw [mix_weight q,mix_third q,mul_div_cancel_left₀ _ (show size s T r ≠ 0 from
    (Real.exp_pos _).ne')]

theorem value_at (ht : |t| ≤ T) :
    value u a T γ j t = pointer u a γ j t := by rw [value,clipped_eq ht]

theorem value_abs (q : Launch u a j p T ε γ) (r : ℝ) :
    |value u a T γ j r| ≤ 1/4 := by
  have ht := abs_le.mpr (clipped_mem q.segment.time r)
  have hx : |(γ (clipped T r)).2.1.1 j| ≤ a/4 :=
    Quantum.Osgood.hom_center ((norm_fst_le _).trans (q.segment.small _ ht)) j
  rw [value,pointer,signal,reading_exact (q.clock.inside _ (q.inside ht)),abs_mul,
    abs_of_pos (inv_pos.mpr (radius_pos q)),inv_mul_le_iff₀ (radius_pos q)]
  linarith only [hx]

theorem value_rate (q : Launch u a j p T ε γ) (hr : |r| ≤ T) (ht : |t| ≤ T)
    (hrt : r ≤ t) :
    Quantum.Motion.Readout.speed u a j p * (t-r) ≤ value u a T γ j t - value u a T γ j r := by
  rw [value_at hr,value_at ht,pointer,pointer,← mul_sub,Quantum.Motion.Readout.speed,mul_assoc]
  exact mul_le_mul_of_nonneg_left (q.clock.bounds (q.inside hr) (q.inside ht) hrt).1
    (inv_pos.mpr (radius_pos q)).le

theorem value_strict (q : Launch u a j p T ε γ) (hr : |r| ≤ T) (ht : |t| ≤ T)
    (hrt : r < t) : value u a T γ j r < value u a T γ j t := by
  rw [value_at hr,value_at ht,pointer,pointer]
  exact mul_lt_mul_of_pos_left (moving_slot q hr ht hrt).1 (inv_pos.mpr (radius_pos q))

def rate (u : Atlas s c) (a T : ℝ) (j : Fin 5) (p : ℝ) : ℝ :=
  Real.exp (2 * (s-T)) * Quantum.Motion.Readout.speed u a j p

theorem rate_pos (q : Launch u a j p T ε γ) : 0 < rate u a T j p :=
  mul_pos (Real.exp_pos _) (speed_pos (radius_pos q) q.clock)

/-- Quantitative separation by one fixed *linear* combination, even
without dividing by the spatial trace. -/
theorem mix_rate (q : Launch u a j p T ε γ) (b : Gauge u) (x : X)
    (hr : |r| ≤ T) (ht : |t| ≤ T) (hrt : r ≤ t) :
    rate u a T j p * (t-r) ≤ mix b γ T x (ruler a j) t - mix b γ T x (ruler a j) r := by
  have h₁ : Real.exp (2 * (s-T)) ≤ size s T t := by
    rw [size,clipped_eq ht,Real.exp_le_exp]
    linarith only [(abs_le.mp ht).1]
  have h₂ : size s T r ≤ size s T t := by
    rw [size,size,clipped_eq ht,clipped_eq hr,Real.exp_le_exp]
    linarith only [hrt]
  have h₃ : 0 ≤ 1 + value u a T γ j r := by linarith only [(abs_le.mp (value_abs q r)).1]
  have h₄ := mul_le_mul h₁ (value_rate q hr ht hrt)
    (mul_nonneg (speed_pos (radius_pos q) q.clock).le (sub_nonneg.mpr hrt))
    (show 0 ≤ size s T t from (Real.exp_pos _).le)
  rw [mix_ruler q,mix_ruler q,rate,mul_assoc]
  exact h₄.trans (by linarith only [mul_le_mul_of_nonneg_right h₂ h₃])

theorem mix_strict (q : Launch u a j p T ε γ) (b : Gauge u) (x : X)
    (hr : |r| ≤ T) (ht : |t| ≤ T) (hrt : r < t) :
    mix b γ T x (ruler a j) r < mix b γ T x (ruler a j) t :=
  sub_pos.mp ((mul_pos (rate_pos q) (sub_pos.mpr hrt)).trans_le (mix_rate q b x hr ht hrt.le))

#print axioms mix_third
#print axioms mix_weight
#print axioms value_eq
#print axioms value_rate
#print axioms mix_rate
#print axioms mix_strict

end ADM.Slice.Signal
