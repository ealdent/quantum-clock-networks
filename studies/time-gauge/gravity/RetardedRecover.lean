import RetardedTomography
import ADMSylvester

/-! # Pointwise inversion of the three response families

The first response can vanish at nonzero scalar amplitude. We use
the determinant of the third response to fix the scale even there.
The second response detects the sign of the scalar.
-/
noncomputable section
namespace ADM.Quantum.Retarded
open TorusSpace Wheeler HJ Conformal
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1200000


theorem inv_det (z : Q) (x : Point) : det (atPoint (g z).b x) = scale z x ^ 4 := by
  have m : atPoint (g z).q x * atPoint (g z).b x = 1 := by
    ext i j
    have w := congrArg (eval x) (congrFun (congrFun (g z).reverse i) j)
    simpa [atPoint,Matrix.mul_apply,act,delta,Matrix.one_apply,apply_ite] using w
  have e := congrArg Matrix.det m
  rw [Matrix.det_mul,Matrix.det_one] at e
  have mm (A : Matrix I I ℝ) : det A = A.det := by
    rw [Matrix.det_fin_three]
    unfold det
    ring
  have h : det (atPoint (g z).q x) = eval x (g z).v ^ 2 := by
    rw [pow_two,← map_mul,g_square]
    simp only [det,atPoint,Matrix.of_apply,map_mul,map_sub,map_add]
  rw [← mm,← mm,h] at e
  have hv := congrArg (eval x) (g z).volume
  rw [map_mul,map_one,← scale_sq z x] at hv
  apply mul_left_cancel₀ (pow_pos (g_positive z x) 2).ne'
  rw [e]
  calc
    _ = (eval x (g z).v * scale z x ^ 2)^2 := by rw [hv,one_pow]
    _ = _ := by ring

def invariant (d t : ℝ) : ℝ := d^10 * (d * (1 + t^2 / 8))^3

theorem determinant (z : Q) (x : Point) :
    det (tensor z x) = invariant (scale z x) (field z x) := by
  calc
    _ = size (scale z x) (field z x)^3 * det (atPoint (g z).b x) := by
      simp only [tensor,det,atPoint,Matrix.of_apply]
      ring
    _ = _ := by rw [inv_det,size,invariant]; ring

theorem invariant_lt {d t e u : ℝ} (hd : 0<d) (hde : d<e)
    (hl : level d t = level e u) : invariant d t < invariant e u := by
  have he := hd.trans hde
  have k : d*(1+t^2/8) < e*(1+u^2/8) := by
    unfold level at hl
    linarith only [hde,hl]
  exact mul_lt_mul_of_le_of_lt_of_nonneg_of_pos
    (pow_le_pow_left₀ hd.le hde.le 10)
    (pow_lt_pow_left₀ k (by positivity) (by decide : (3:ℕ)≠0))
    (by positivity) (by positivity)

theorem unique_pair {d t e u : ℝ} (hd : 0<d) (he : 0<e)
    (hl : level d t = level e u) (hs : slope d t = slope e u)
    (hi : invariant d t = invariant e u) : d=e ∧ t=u := by
  have h : d=e := by
    rcases lt_trichotomy d e with h|h|h
    · exact False.elim ((invariant_lt hd h hl).ne hi)
    · exact h
    · exact False.elim ((invariant_lt he h hl.symm).ne hi.symm)
  subst e
  have hp := mul_left_cancel₀ hd.ne' hl
  have ht : t^2=u^2 := by linarith only [hp]
  unfold slope at hs
  rw [ht] at hs
  exact ⟨rfl,mul_left_cancel₀ (show -(3/16:ℝ)*d^3≠0 by positivity)
    (mul_right_cancel₀ (show (1+3/16*u^2:ℝ)≠0 by positivity) hs)⟩

theorem identify {u : Interaction} {Λ : ℝ} {z t : Q}
    (h₁ : ∀ f, (first u Λ f).val z = (first u Λ f).val t)
    (h₂ : ∀ f, (second u Λ f).val z = (second u Λ f).val t)
    (h₃ : ∀ a b f, (third u Λ a b f).val z = (third u Λ a b f).val t) :
    z = t := by
  have p (x : Point) : scale z x = scale t x ∧ field z x = field t x := by
    apply unique_pair (scale_pos z x) (scale_pos t x)
      (first_detects h₁ x) (second_detects h₂ x)
    rw [← determinant,← determinant,third_detects h₃]
  have hb : (g z).b = (g t).b := by
    funext i j
    apply eval_ext
    intro x
    have h := congrFun (congrFun (third_detects h₃ x) i) j
    unfold tensor at h
    rw [(p x).1,(p x).2] at h
    have d : 0 < size (scale t x) (field t x) := by
      have hp := scale_pos t x
      unfold size
      positivity
    exact mul_left_cancel₀ d.ne' h
  have hq : (g z).q = (g t).q := by
    calc
      _ = act (g z).q (act (g t).b (g t).q) := by rw [(g t).inverse,act_delta]
      _ = _ := by rw [← hb,← act_assoc,(g z).reverse,delta_act]
  have hf : phi z = phi t := eval_ext fun x => (p x).2
  apply Subtype.ext
  rw [← data_eq z,← data_eq t,hq,hf]

#print axioms inv_det
#print axioms determinant
#print axioms unique_pair
#print axioms identify
end ADM.Quantum.Retarded
