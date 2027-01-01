import OscillatorThreshold

/-! # Smooth local rotations of quadratures on the continuum torus -/
noncomputable section
namespace ADM.Quantum.HalfFock.Oscillator
open TorusSpace Filter
open scoped InnerProductSpace ComplexConjugate Topology
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 2100


open scoped ContDiff

def cosProfile (L : R) : R :=
  ⟨fun x => Real.cos (eval x L), (smooth L).cos,
    fun i x => congrArg Real.cos (periodic L i x)⟩

def sinProfile (L : R) : R :=
  ⟨fun x => Real.sin (eval x L), (smooth L).sin,
    fun i x => congrArg Real.sin (periodic L i x)⟩

theorem cos_eval (L : R) (x : Point) : eval x (cosProfile L) = Real.cos (eval x L) := rfl
theorem sin_eval (L : R) (x : Point) : eval x (sinProfile L) = Real.sin (eval x L) := rfl

theorem circle (L : R) : cosProfile L ^ 2 + sinProfile L ^ 2 = 1 := by
  apply eval_ext
  intro x
  rw [map_add,map_pow,map_pow,map_one,cos_eval,sin_eval,Real.cos_sq_add_sin_sq]

theorem cos_sum (L M : R) :
    cosProfile (L+M) = cosProfile L*cosProfile M - sinProfile L*sinProfile M := by
  apply eval_ext
  intro x
  simp only [cos_eval,sin_eval,map_add,map_sub,map_mul,Real.cos_add]

theorem sin_sum (L M : R) :
    sinProfile (L+M) = cosProfile L*sinProfile M + sinProfile L*cosProfile M := by
  apply eval_ext
  intro x
  simp only [cos_eval,sin_eval,map_add,map_mul,Real.sin_add]
  ring

/-- Heisenberg rotation on the *smearings* of Q_f + P_g. -/
def turn (m : ℝ) (c h : R) (X : R × R) : R × R :=
  (c*X.1 - m • (h*X.2), c*X.2 + m⁻¹ • (h*X.1))

def rotate (m : ℝ) (L : R) := turn m (cosProfile (m • L)) (sinProfile (m • L))

theorem turn_sub (m : ℝ) (c h : R) (X Y : R × R) :
    turn m c h (X-Y) = turn m c h X - turn m c h Y := by
  simp only [turn,Prod.fst_sub,Prod.snd_sub,mul_sub,smul_sub]
  exact Prod.ext (by dsimp; abel) (by dsimp; abel)

theorem turn_comp {m : ℝ} (hm : 0 < m) (c h C H : R) (X : R × R) :
    turn m c h (turn m C H X) = turn m (c*C-h*H) (c*H+h*C) X := by
  apply Prod.ext <;> apply eval_ext <;> intro x <;>
    simp only [turn,map_mul,map_sub,map_add,map_smul,smul_eq_mul] <;> field_simp <;> ring

theorem rotate_zero (m : ℝ) (X : R × R) : rotate m 0 X = X := by
  have h : cosProfile 0 = 1 := eval_ext fun x => by rw [cos_eval,map_zero,Real.cos_zero,map_one]
  have g : sinProfile 0 = 0 := eval_ext fun x => by rw [sin_eval,map_zero,Real.sin_zero]
  simp [rotate,turn,h,g]

theorem rotate_add {m : ℝ} (hm : 0 < m) (L M : R) (X : R × R) :
    rotate m L (rotate m M X) = rotate m (L+M) X := by
  rw [rotate,rotate,rotate,turn_comp hm,smul_add,cos_sum,sin_sum]

theorem rotate_bijective {m : ℝ} (hm : 0 < m) (L : R) :
    Function.Bijective (rotate m L) := by
  exact ⟨Function.LeftInverse.injective (g:=rotate m (-L))
    (fun x => by rw [rotate_add hm,neg_add_cancel,rotate_zero]),
    Function.RightInverse.surjective (g:=rotate m (-L))
      (fun x => by rw [rotate_add hm,add_neg_cancel,rotate_zero])⟩

theorem turn_symp {m : ℝ} (hm : 0 < m) {c h : R} (e : c^2+h^2=1) (X Y : R × R) :
    symp (turn m c h X).1 (turn m c h X).2 (turn m c h Y).1 (turn m c h Y).2 =
      symp X.1 X.2 Y.1 Y.2 := by
  simp only [symp,B,←Complex.ofReal_sub,←map_sub]
  congr 2
  apply eval_ext
  intro x
  have he := congrArg (eval x) e
  simp only [map_pow,map_add,map_one] at he
  simp only [turn,map_mul,map_add,map_sub,map_smul,smul_eq_mul]
  field_simp
  linear_combination m * (eval x X.1 * eval x Y.2 - eval x X.2 * eval x Y.1) * he

theorem turn_energy {m : ℝ} (hm : 0 < m) {c h : R} (e : c^2+h^2=1) (X : R × R) :
    (turn m c h X).1^2 + m^2 • ((turn m c h X).2^2) = X.1^2 + m^2 • (X.2^2) := by
  apply eval_ext
  intro x
  have he := congrArg (eval x) e
  simp only [map_pow,map_add,map_one] at he
  simp only [turn,map_pow,map_mul,map_add,map_sub,map_smul,smul_eq_mul]
  field_simp
  linear_combination (eval x X.1^2 + m^2 * eval x X.2^2) * he

theorem turn_chi {m : ℝ} (hm : 0 < m) {c h : R} (e : c^2+h^2=1) (s : ℝ) (X : R × R) :
    chi (m^2) s (turn m c h X).1 (turn m c h X).2 = chi (m^2) s X.1 X.2 := by
  have he := congrArg (fun a => (avg a : ℂ)) (turn_energy hm e X)
  simp only [map_add,map_smul,smul_eq_mul,Complex.ofReal_add,Complex.ofReal_mul,
    pow_two] at he
  simp only [chi,B,pow_two,Complex.ofReal_mul,he]

theorem rotate_twisted {m : ℝ} (hm : 0 < m) (L : R) (s : ℝ) (X Y : R × R) :
    twisted (m^2) s (rotate m L X).1 (rotate m L X).2 (rotate m L Y).1 (rotate m L Y).2 =
      twisted (m^2) s X.1 X.2 Y.1 Y.2 := by
  have he := turn_chi hm (circle (m • L)) s (Y-X)
  rw [turn_sub,Prod.fst_sub,Prod.snd_sub,Prod.fst_sub,Prod.snd_sub] at he
  rw [twisted,twisted,rotate,turn_symp hm (circle _),he]

#print axioms rotate_add
#print axioms rotate_bijective
#print axioms turn_symp
#print axioms turn_chi
#print axioms rotate_twisted
end ADM.Quantum.HalfFock.Oscillator
