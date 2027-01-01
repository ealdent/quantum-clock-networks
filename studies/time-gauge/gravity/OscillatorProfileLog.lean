import OscillatorProfileEvolution

/-! # Positive clock profiles and the logarithmic time increment -/
noncomputable section
namespace ADM.Quantum.HalfFock.Oscillator.Profile
open TorusSpace Filter Axis
open scoped InnerProductSpace ComplexConjugate Topology ContDiff
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 2200

open Classical

abbrev Positive (σ : R) := Half.Positive σ

/-- The relative rate is used only at positive clock profiles. -/
def rate (r σ : R) : R :=
  if h : Positive σ then r * reciprocal σ (fun x => (h x).ne') else 0

def logR (σ : R) : R :=
  if h : Positive σ then
    ⟨fun x => Real.log (eval x σ), (smooth σ).log (fun x => (h x).ne'),
      fun i x => congrArg Real.log (periodic σ i x)⟩
  else 0

def elapsed (c : ℝ) (σ₀ σ : R) : R := c⁻¹ • (logR σ - logR σ₀)

theorem rate_eval (r : R) {σ : R} (h : Positive σ) (x : Point) :
    eval x (rate r σ) = eval x r / eval x σ := by
  rw [rate,dif_pos h,map_mul,reciprocal_eval,div_eq_mul_inv]

theorem log_eval {σ : R} (h : Positive σ) (x : Point) :
    eval x (logR σ) = Real.log (eval x σ) := by
  rw [logR,dif_pos h]
  rfl

theorem elapsed_eval (c : ℝ) {σ₀ σ : R} (h₀ : Positive σ₀) (h : Positive σ) (x : Point) :
    eval x (elapsed c σ₀ σ) = Real.log (eval x σ / eval x σ₀) / c := by
  rw [elapsed,map_smul,map_sub,log_eval h,log_eval h₀,
    Real.log_div (h x).ne' (h₀ x).ne',smul_eq_mul,div_eq_mul_inv,mul_comm]

theorem elapsed_self (c : ℝ) (σ : R) : elapsed c σ σ = 0 := by
  rw [elapsed,sub_self,smul_zero]

theorem elapsed_chain (c : ℝ) (σ₀ σ τ : R) :
    elapsed c σ₀ σ + elapsed c σ τ = elapsed c σ₀ τ := by
  rw [elapsed,elapsed,elapsed,←smul_add]
  congr 1
  abel

theorem elapsed_reverse (c : ℝ) (σ₀ σ : R) :
    elapsed c σ σ₀ = -elapsed c σ₀ σ := by
  rw [elapsed,elapsed,←smul_neg,neg_sub]

theorem rate_zero (σ : R) : rate 0 σ = 0 := by
  unfold rate
  split <;> simp

theorem variation_log {F : ℝ → R} {f : R} (h : Variation F f) (e : Positive (F 0)) :
    Variation (fun t => logR (F t)) (rate f (F 0)) := by
  let g := reciprocal (F 0) (fun x => (e x).ne')
  have v : Variation (fun t => (F t - F 0) * g) (rate f (F 0)) := by
    rw [rate,dif_pos e]
    simpa only [sub_zero,mul_zero,add_zero] using
      (h.sub (Variation.const (F 0))).mul (Variation.const g)
  have d : HasDerivAt (fun x : ℝ => Real.log (1+x)) 1 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).const_add 1).log (by norm_num)
  have eq : ∀ᶠ t in 𝓝 0, ∀ x, eval x (logR (F t) - logR (F 0)) =
      Real.log (1 + eval x ((F t - F 0) * g)) := by
    filter_upwards [h.positive e] with t ht x
    rw [map_sub,log_eval ht,log_eval e,←Real.log_div (ht x).ne' (e x).ne',map_mul,
      map_sub,show eval x g = (eval x (F 0))⁻¹ from reciprocal_eval _ _ _]
    congr 1
    field_simp [(e x).ne']
    ring
  have b := compose_zero (G := fun t => logR (F t) - logR (F 0)) v
    (by rw [sub_self,zero_mul]) d eq
  simpa only [sub_add_cancel,one_smul,add_zero] using b.add (Variation.const (logR (F 0)))

theorem variation_elapsed (c : ℝ) {F G : ℝ → R} {f g : R}
    (h : Variation F f) (k : Variation G g) (e : Positive (F 0)) (d : Positive (G 0)) :
    Variation (fun t => elapsed c (F t) (G t)) (c⁻¹ • (rate g (G 0) - rate f (F 0))) :=
  ((variation_log k d).sub (variation_log h e)).smul c⁻¹

theorem variation_clock (c : ℝ) (σ₀ : R) {F : ℝ → R} {f : R}
    (h : Variation F f) (e : Positive (F 0)) :
    Variation (fun t => elapsed c σ₀ (F t)) (c⁻¹ • rate f (F 0)) := by
  simpa only [elapsed,sub_zero] using
    ((variation_log h e).sub (Variation.const (logR σ₀))).smul c⁻¹

#print axioms elapsed_eval
#print axioms variation_log
#print axioms variation_elapsed
#print axioms variation_clock
end ADM.Quantum.HalfFock.Oscillator.Profile
