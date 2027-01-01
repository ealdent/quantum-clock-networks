import YamabeSpatial

/-! Carrying a conformal multiplier by the spatial shift preserves the
coordinate evolution equations. Coverage concerns only the vector field. -/
noncomputable section
namespace ADM.Quantum.Yamabe
open TorusSpace Wheeler HJ
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
open Half (Positive)
open Filter
open scoped Topology


def Covers (X : ℝ → Vec R) : Prop :=
  ∀ t y, ∃ x : ℝ → Point, x t = y ∧ Traces X x

def Carries (X : ℝ → Vec R) : Prop :=
  ∀ f : R, ∃ F : ℝ → R, F 0 = f ∧ Advected X F

variable {X : ℝ → Vec R} {F G : ℝ → R} {Z : ℝ → Q}

theorem Advected.positive (h : Advected X F) (hc : Covers X) (hp : Positive (F 0)) (t : ℝ) :
    Positive (F t) := by
  intro y
  obtain ⟨x,rfl,hx⟩ := hc t y
  rw [h.at_point hx]
  exact hp _

theorem Advected.mul (h : Advected X F) (k : Advected X G) : Advected X (fun s => F s * G s) := by
  intro t
  have he := (h t).mul (k t)
  simp only [add_zero] at he
  rw [Electric.Chart.dir_mul,add_comm,mul_comm (G t)]
  exact he

theorem Advected.fourth (h : Advected X F) : Advected X (fun s => F s ^ 4) := by
  simpa only [show 4 = 2*2 from rfl,pow_mul,sq] using (h.mul h).mul (h.mul h)

theorem Moves.scale (h : Moves X Z) (hf : Advected X F) (hp : ∀ t, Positive (F t)) :
    Moves X (fun t => ShapeTime.conformal (Z t) (hp t)) := by
  refine moves_iff.mpr ⟨(moves_iff.mp h).1,?_⟩
  intro t i j
  have e := (hf t).mul ((moves_iff.mp h).2 t i j)
  simp only [add_zero] at e
  simp only [ShapeTime.conformal_q,Symbol.lie_scale,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  exact e

theorem scalar_carrier (Y : Q → ℝ → Q) (h : ∀ z, Moves X (Y z)) (h0 : ∀ z, Y z 0 = z) :
    Carries X := by
  intro f
  exact ⟨fun s => phi (Y (flat f) s),by simp only [h0,flat_phi],(moves_iff.mp (h _)).1⟩

theorem shift_deriv {f : ℝ → ℝ} {t d : ℝ} (h : HasDerivAt (fun s => f (t+s)) d 0) :
    HasDerivAt f d t := by
  rw [hasDerivAt_iff_tendsto_slope_zero] at h ⊢
  simpa only [zero_add,add_zero] using h

theorem density_mean (h : ∀ t, Variation (fun s => F (t+s)) (densityRate chart (X t) (F t)))
    (s : ℝ) : avg (F s) = avg (F 0) := by
  have hd (t : ℝ) : HasDerivAt (fun a => avg (F a)) 0 t := by
    have e := (h t).average
    rw [show avg (densityRate chart (X t) (F t)) = 0 from each_density chart (X t) integral _] at e
    exact shift_deriv e
  exact is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt) (fun t => (hd t).deriv) s 0

theorem Moves.unit (h : Moves X Z) (hc : Covers X) {r : ℝ} (hu : UnitMetric (Z 0) r)
    (s : ℝ) : UnitMetric (Z s) r := by
  refine ⟨(density_mean (F:=fun t => (g (Z t)).v) h.volume s).trans hu.volume,?_,hu.sign⟩
  apply eval_ext
  intro y
  obtain ⟨x,rfl,hx⟩ := hc s y
  rw [h.ric hx,hu.constant,eval_const,eval_const]

#print axioms Moves.scale
#print axioms Moves.unit
#print axioms scalar_carrier
end ADM.Quantum.Yamabe
