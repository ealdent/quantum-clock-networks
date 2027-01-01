import GowdyBeamResidual

/-! # The displaced quadratic form is precisely the reduced gravitational energy -/
noncomputable section
namespace ADM.Gowdy.Beam
open MeasureTheory Weyl Physical Renorm Product Filter UV Operator
open scoped InnerProductSpace ComplexConjugate Topology Interval
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 325000
set_option synthInstance.maxSize 2600
set_option maxRecDepth 3200


open Defect (Pair low high)
variable {k A h t a b : ℝ} {f : Pair k} {i : ℕ}

theorem classical_scale (F : Form) (c : ℝ) (z : Label) :
    classical F (scale c z) = c^2 * classical F z := by
  simp only [classical,scale,Form.eval]
  ring

def energyOf (k t : ℝ) (z : Label) :=
  k/2 * ((z.p - z.q/(2*k*t))^2 + z.q^2) +
    k/2 * ((z.s - z.r/(2*k*t))^2 + z.r^2)

theorem classical_raw (k t : ℝ) (z : Label) :
    classical (Renorm.raw k 1 t) z = energyOf k t (z.transfer (scaled k 1 t)) := by
  rw [classical,raw_eval,raw_eval]
  rfl

theorem unshear (hk : 0 < k) (ht : 0 < t) (g : Mode k) :
    UV.momentum g t - k * UV.y g t/(2*k*t) = g.p t / Real.sqrt t := by
  have hs := Real.sqrt_pos.mpr ht
  unfold UV.momentum UV.y
  field_simp
  rw [Real.sq_sqrt ht.le]
  ring

theorem energyOf_coords (hk : 0 < k) (ht : 0 < t) (f : Pair k) :
    energyOf k t (coords f t) = 2*k*(f.level t/t) := by
  simp only [energyOf,coords,unshear hk ht]
  simp only [UV.y,Pair.level,div_pow,mul_pow,Real.sq_sqrt ht.le]
  field_simp
  ring

theorem Represents.raw_cost (d : Represents A h i f) (hh : 0 < h) (ht : 0 < t) :
    h * classical (raw (freq i) 1 t) ((data (idx h) (extent A h)).val i) =
      circumference * (f.level t/t) := by
  have hk := d.frequency ▸ freq_pos i
  rw [d.frequency,d.initial,classical_scale,classical_raw]
  have step := coords_action hk (⟨t,ht⟩ : Time) f
  dsimp only at step
  rw [step,energyOf_coords hk ht,div_pow,mul_pow,Real.sq_sqrt Real.pi_pos.le,
    Real.sq_sqrt hk.le,circumference]
  field_simp
  linear_combination f.level t * scaled_R hh

def portion (f : Pair k) (a b : ℝ) := ∫ t in a..b, f.level t/t


theorem classical_integrated (hk : 0 < k) (ha : 0 < a) (hb : 0 < b) (z : Label) :
    classical (integrated k 1 a b) z = ∫ t in a..b, classical (Renorm.raw k 1 t) z := by
  have H (x y : ℝ) : IntervalIntegrable (fun t => (Renorm.raw k 1 t).eval x y) volume a b := by
    obtain ⟨h1,h2,h3⟩ := raw_integrable hk 1 ha hb
    exact ((h1.mul_const (x^2)).add (((h2.const_mul 2).mul_const x).mul_const y)).add
      (h3.mul_const (y^2))
  simp only [classical,integrated_eval hk 1 ha hb,intervalIntegral.integral_add (H _ _) (H _ _)]

theorem Represents.cost (d : Represents A h i f) (hh : 0 < h) (ha : 0 < a) (hb : 0 < b) :
    h * classical (integrated (freq i) 1 a b) ((data (idx h) (extent A h)).val i) /
      circumference = portion f a b := by
  rw [div_eq_iff circumference_pos.ne',classical_integrated (freq_pos i) ha hb,
    portion,mul_comm _ circumference,← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr (fun _ hu => d.raw_cost hh (time_pos ha hb hu))

theorem ideal_eq (A : ℝ) (hh : 0 < h) (ha : 0 < a) (hb : 0 < b) :
    ideal (accumulated zero_lt_one ha hb) A h =
      portion (low A) a b + portion (high A (idx h)) a b := by
  rw [ideal,signalPart,mul_add,add_div]
  exact congrArg₂ (· + ·) ((low_rep A h).cost hh ha hb) ((high_rep A h).cost hh ha hb)

#print axioms Represents.raw_cost
#print axioms ideal_eq

end ADM.Gowdy.Beam
