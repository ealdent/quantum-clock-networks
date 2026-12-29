import GowdyModePair

/-! # Both sine and cosine modes on the spatial universal cover -/
noncomputable section
namespace ADM.Gowdy.Mode
set_option maxHeartbeats 950000

variable {k t : ℝ} (m n : Mode k)

theorem pairPhi_dt (a b : ℝ) (ht : 0 < t) (x : ℝ) :
    dt (m.pairPhi n a b) (t,x) = (b + m.moment n (t,x)) / t := by
  have h := (((Real.hasDerivAt_log ht.ne').const_mul b).const_add a).add (m.shape_t n ht x)
  refine h.deriv.trans ?_
  ring

theorem pairPhi_dx (a b t x : ℝ) :
    dx (m.pairPhi n a b) (t,x) = m.gradient n (t,x) :=
  ((m.shape_x n t x).const_add (a+b*Real.log t)).deriv

theorem pairPhi_wave (a b : ℝ) (ht : 0 < t) (x : ℝ) :
    wave (m.pairPhi n a b) (t,x) = 0 := by
  let T : Field := fun z => (b + m.moment n z) / z.1
  have ht' := dt_congr (f := dt (m.pairPhi n a b)) (g := T)
    (fun z hz => m.pairPhi_dt n a b hz z.2) (t,x) ht
  have hx' := dx_congr (f := dx (m.pairPhi n a b)) (g := m.gradient n)
    (fun z _ => m.pairPhi_dx n a b z.1 z.2) (t,x) ht
  have ht2 := ((m.moment_t n ht x).const_add b).div (hasDerivAt_id' t) ht.ne'
  rw [wave, ht'.trans ht2.deriv, hx'.trans (m.gradient_x n t x).deriv, m.pairPhi_dt n a b ht]
  dsimp only
  field_simp
  ring

theorem pairGamma_dt (a b d : ℝ) (ht : 0 < t) (x : ℝ) :
    dt (m.pairGamma n b d) (t,x) = energy (m.pairPhi n a b) (t,x) := by
  have hq := m.shape_t n ht x
  have h := ((((m.drift_deriv b d ht).add (n.drift_deriv 0 0 ht)).add (hq.const_mul b)).add
    (((m.moment_t n ht x).mul hq).div_const 2)).sub_const (k*m.angular n*x/2)
  refine h.deriv.trans ?_
  rw [energy, m.pairPhi_dt n a b ht, m.pairPhi_dx, m.gradient_sq]
  dsimp only
  field_simp
  ring

theorem pairGamma_dx (a b d : ℝ) (ht : 0 < t) (x : ℝ) :
    dx (m.pairGamma n b d) (t,x) = flux (m.pairPhi n a b) (t,x) := by
  have hq := m.shape_x n t x
  have h := (((hq.const_mul b).const_add (m.drift b d t + n.drift 0 0 t)).add
    (((m.moment_x n t x).mul hq).div_const 2)).sub
    (((hasDerivAt_id' x).const_mul (k*m.angular n)).div_const 2)
  refine h.deriv.trans ?_
  rw [flux, m.pairPhi_dt n a b ht, m.pairPhi_dx, ← m.gradient_angular n ht x]
  dsimp only
  field_simp
  ring

theorem pairReduced (a b d : ℝ) : Reduced (m.pairPhi n a b) (m.pairGamma n b d) :=
  fun p hp => ⟨m.pairPhi_wave n a b hp p.2, m.pairGamma_dt n a b d hp p.2,
    m.pairGamma_dx n a b d hp p.2⟩

#print axioms pairPhi_wave
#print axioms pairGamma_dt
#print axioms pairGamma_dx
#print axioms pairReduced
end ADM.Gowdy.Mode
