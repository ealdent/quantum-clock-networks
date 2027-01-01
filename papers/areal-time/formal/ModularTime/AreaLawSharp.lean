import ModularTime.AreaLawThree

/-! Explicit optimizers and universal lower bounds for the squared angular prices
at q equal to one, two and three. Equality for three fixes the shape. -/
noncomputable section
namespace ModularTime.Gowdy.HistoryReader.Angles
open Real Finset MeasureTheory Read
open scoped InnerProductSpace
set_option maxHeartbeats 1550000

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem three_equality (p : Fin 3 → E) (hp : mass p=1) :
    moment p = π^2/3-gap ↔ p 0=p 2 ∧ p 1=(ratio:ℂ) • (p 0+p 2) := by
  rw [three_squares,hp,mul_one]
  have hg := gap_pos
  have h1 : 0 < gap := by linarith
  have h2 : 0 < (gap-1/2)/2 := by linarith
  have hn := mul_nonneg h1.le (sq_nonneg ‖imbalance p‖)
  have hm := mul_nonneg h2.le (sq_nonneg ‖p 0-p 2‖)
  constructor
  · intro h
    have hu : ‖imbalance p‖^2 = 0 :=
      (mul_eq_zero.mp (show gap*‖imbalance p‖^2 = 0 by linarith)).resolve_left h1.ne'
    have hv : ‖p 0-p 2‖^2 = 0 :=
      (mul_eq_zero.mp (show (gap-1/2)/2*‖p 0-p 2‖^2 = 0 by linarith)).resolve_left h2.ne'
    exact ⟨sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hv)),
      sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hu))⟩
  intro h
  simp [imbalance,h.2,h.1]

def sharp (q : ℕ) (s : ℝ) : Prop :=
  (∀ {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] (p : Fin q → F),
    mass p=1 → s ≤ moment p) ∧
  (∃ p : Fin q → ℂ, mass p=1 ∧ moment p=s)

theorem one_sharp : sharp 1 (π^2/3) := by
  constructor
  · intro F _ _ p hp
    rw [one_moment,hp,mul_one]
  refine ⟨fun _ => 1,?_,?_⟩ <;> simp [one_moment,mass]

theorem two_sharp : sharp 2 (π^2/3-2) := by
  constructor
  · intro F _ _ p hp
    rw [two_moment,hp,mul_one]
    exact le_add_of_nonneg_right (by positivity)
  let p : Fin 2 → ℂ := fun _ => ↑(√(1/2:ℝ))
  have hp : mass p=1 := by
    simp only [mass,p,Fin.sum_univ_two,Complex.norm_real,Real.norm_eq_abs,sq_abs,
      sq_sqrt (by norm_num : (0:ℝ) ≤ 1/2)]
    norm_num
  exact ⟨p,hp,by rw [two_moment,hp]; simp [p]⟩

theorem three_sharp : sharp 3 (π^2/3-gap) := by
  refine ⟨fun p hp => price_three p hp,?_⟩
  let t := √((2+4*ratio^2)⁻¹)
  let p : Fin 3 → ℂ := ![↑t,↑(2*ratio*t),↑t]
  have hp : mass p=1 := by
    rw [mass,Fin.sum_univ_three]
    change ‖(t:ℂ)‖^2+‖(↑(2*ratio*t):ℂ)‖^2+‖(t:ℂ)‖^2=1
    simp only [Complex.norm_real,Real.norm_eq_abs,sq_abs]
    calc
      _ = (2+4*ratio^2)*t^2 := by ring
      _ = _ := by rw [show t^2 = (2+4*ratio^2)⁻¹ from sq_sqrt (by positivity),
        mul_inv_cancel₀ (by positivity)]
  refine ⟨p,hp,(three_equality p hp).mpr ⟨rfl,?_⟩⟩
  simp [p]
  ring

end ModularTime.Gowdy.HistoryReader.Angles
