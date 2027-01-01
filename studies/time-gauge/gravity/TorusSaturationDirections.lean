import TorusSaturationBase
import TorusClipLabels

/-! # Unit circular labels realizing either sign in both canonical planes -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Clip.Saturation
open TorusSpace Wheeler Filter Set
open LatticeCharge (Site idx)
open TensorForm (Index)
open LatticeAtlas (Sequence envelope loss lighter site)
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 2600
set_option maxHeartbeats 1200000

/-- Real coordinates of (q + i p)(x + i y)/√2. -/
def circle (q p x y : ℝ) : ℂ :=
  ⟨Real.sqrt 2/2 * (q*x-p*y),Real.sqrt 2/2 * (p*x+q*y)⟩

theorem circle_unit {q p x y : ℝ} (hq : q^2 = 1) (hp : p^2 = 1) (he : x^2+y^2 = 1) :
    ‖circle q p x y‖ = 1 := by
  have e : ‖circle q p x y‖^2 = 1 := by
    rw [Complex.sq_norm,Complex.normSq_apply]
    calc
      _ = (Real.sqrt 2)^2 / 4 * (q^2+p^2)*(x^2+y^2) := by simp only [circle]; ring
      _ = _ := by rw [Real.sq_sqrt (by norm_num),hq,hp,he]; norm_num
  rw [← Real.sqrt_sq (norm_nonneg _),e,Real.sqrt_one]

def direction (Q P : Site → ℝ) (e : Site → Plane) : Labels
  | .inl _ => circle 1 1 1 0
  | .inr (i,true) => circle (Q i) (P i) (e i 0) (e i 1)
  | .inr (i,false) => circle (Q i) (P i) (e i 0) (-(e i 1))

variable (Q P : Site → ℝ) (e : Site → Plane)

theorem unit (hq : ∀ i, (Q i)^2 = 1) (hp : ∀ i, (P i)^2 = 1)
    (he : ∀ i, sqLength (e i) = 1) : ∀ i, ‖direction Q P e i‖ = 1 := by
  rintro (i|⟨i,_|_⟩)
  · exact circle_unit (by norm_num) (by norm_num) (by norm_num)
  · exact circle_unit (hq i) (hp i) (by rw [neg_sq]; exact he i)
  · exact circle_unit (hq i) (hp i) (he i)

variable (b : ScaleTT.Frame) (ρ : TorusQuantum.Width)

theorem position_pos (i : Fin 5) :
    0 < (rawQ b ρ b.unit (direction Q P e)).1 i := by
  simp only [rawQ,direction,circle]
  have hd := b.positive
  have hw := ρ.property
  simp only [mul_one,mul_zero,sub_zero]
  positivity

theorem momentum_pos (i : Fin 5) :
    0 < (rawP b ρ b.unit (direction Q P e)).1 i := by
  simp only [rawP,direction,circle]
  have hd := b.positive
  have hw := ρ.property
  simp only [mul_one,mul_zero,add_zero]
  positivity

theorem position_dir (i : Site) :
    ∃ k > (0:ℝ), (rawQ b ρ b.unit (direction Q P e)).2 i = k • (Q i • e i) := by
  refine ⟨b.unit / b.width i * Real.sqrt 2 / envelope (idx i 0),
    div_pos (mul_pos (div_pos b.positive (b.pos i)) (Real.sqrt_pos.mpr zero_lt_two))
      (LatticeAtlas.envelope_pos _),?_⟩
  funext j
  fin_cases j <;> simp [rawQ,direction,circle,sumLabel,diffLabel] <;> ring

theorem momentum_dir (i : Site) :
    ∃ k > (0:ℝ), (rawP b ρ b.unit (direction Q P e)).2 i = k • (P i • e i) := by
  refine ⟨b.unit * b.width i * Real.sqrt 2 / envelope (idx i 0),
    div_pos (mul_pos (mul_pos b.positive (b.pos i)) (Real.sqrt_pos.mpr zero_lt_two))
      (LatticeAtlas.envelope_pos _),?_⟩
  funext j
  fin_cases j <;> simp [rawP,direction,circle,sumLabel,diffLabel] <;> ring

theorem scale_Q (t : ℝ) (z : Labels) :
    rawQ b ρ b.unit (t • z) = t • rawQ b ρ b.unit z := by
  refine Prod.ext (funext fun i => ?_) (funext fun i => funext fun j => ?_)
  · simp only [rawQ,Pi.smul_apply,Prod.smul_fst,Complex.smul_re,smul_eq_mul]; ring
  simp only [rawQ,Pi.smul_apply,Prod.smul_snd,sumLabel,diffLabel,← smul_add,← smul_sub,
    Complex.smul_re,Complex.smul_im,smul_eq_mul]
  split <;> ring

theorem scale_P (t : ℝ) (z : Labels) :
    rawP b ρ b.unit (t • z) = t • rawP b ρ b.unit z := by
  refine Prod.ext (funext fun i => ?_) (funext fun i => funext fun j => ?_)
  · simp only [rawP,Pi.smul_apply,Prod.smul_fst,Complex.smul_im,smul_eq_mul]; ring
  simp only [rawP,Pi.smul_apply,Prod.smul_snd,sumLabel,diffLabel,← smul_add,← smul_sub,
    Complex.smul_re,Complex.smul_im,smul_eq_mul]
  split <;> ring

#print axioms unit
#print axioms position_dir
#print axioms momentum_dir
#print axioms scale_Q
#print axioms scale_P

end ADM.Quantum.TorusAtlas.Clip.Saturation
