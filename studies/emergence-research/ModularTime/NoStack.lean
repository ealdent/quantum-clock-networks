import ModularTime.NoLength

noncomputable section
namespace ModularTime.Depth
open Real
open scoped InnerProductSpace ComplexConjugate

variable {ι H G : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G]

/-- Cumulative squared amplitude error up to the first yes, excluding survival. -/
def emitted (u : ι → H) (v : ι → G) : List ι → H → G → ℝ
  | [], _, _ => 0
  | i::l, x, y => ‖⟪v i,y⟫_ℂ-⟪u i,x⟫_ℂ‖^2 +
      emitted u v l (no (u i) x) (no (v i) y)

def hellinger (u : ι → H) (v : ι → G) : List ι → H → G → ℝ
  | [], x, y => (‖y‖-‖x‖)^2
  | i::l, x, y => (‖⟪v i,y⟫_ℂ‖-‖⟪u i,x⟫_ℂ‖)^2 +
      hellinger u v l (no (u i) x) (no (v i) y)

variable {u : ι → H} {v : ι → G} {J : H →ₗ[ℂ] G} {κ : ℝ}

theorem emittedPos (u : ι → H) (v : ι → G) (l : List ι) (x : H) (y : G) :
    0 ≤ emitted u v l x y := by
  induction l generalizing x y with
  | nil => exact le_rfl
  | cons i l ih => exact add_nonneg (sq_nonneg _) (ih _ _)

theorem hellingerBound (u : ι → H) (v : ι → G) (l : List ι) (x : H) (y : G) :
    hellinger u v l x y ≤ emitted u v l x y +
      (‖path v l y‖-‖path u l x‖)^2 := by
  induction l generalizing x y with
  | nil => simp [hellinger,path,emitted]
  | cons i l ih =>
    rw [hellinger,emitted,path,path,add_assoc]
    refine add_le_add ?_ (ih _ _)
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_norm_sub_norm_le _ _) 2

structure Link (u : ι → H) (v : ι → G) (J : H →ₗ[ℂ] G) (κ : ℝ) : Prop where
  pos : 0 ≤ κ
  ideal : Unit u
  other : Unit v
  matchRows : ∀ i x, ⟪v i,J x⟫_ℂ = ⟪u i,x⟫_ℂ
  near : ∀ i, ‖J (u i) - v i‖ ≤ κ

namespace Link
variable (p : Link u v J κ)
include p

theorem first (i : ι) (x : H) (y : G) :
    ‖⟪v i,y⟫_ℂ-⟪u i,x⟫_ℂ‖^2 + ‖no (v i) (y-J x)‖^2 = ‖y-J x‖^2 := by
  simpa only [inner_sub_right,p.matchRows] using split (p.other i) (y-J x)

theorem step (i : ι) (x : H) (y : G) :
    ‖no (v i) y-J (no (u i) x)‖ ≤ ‖no (v i) (y-J x)‖ + κ*‖⟪u i,x⟫_ℂ‖ := by
  have e : no (v i) y - J (no (u i) x) =
      no (v i) (y-J x) + ⟪u i,x⟫_ℂ • (J (u i) - v i) := by
    simp only [no,map_sub,map_smul,inner_sub_right,p.matchRows];module
  rw [e]
  refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
  rw [norm_smul,mul_comm]
  exact mul_le_mul_of_nonneg_right (p.near _) (norm_nonneg _)

theorem stack (l : List ι) (x : H) (y : G) :
    emitted u v l x y + ‖path v l y - J (path u l x)‖^2 ≤
      (‖y - J x‖ + κ*variation u l x)^2 := by
  induction l generalizing x y with
  | nil => simp [emitted,path,variation]
  | cons i l ih =>
    have k := p.pos
    have m := variationPos u l (no (u i) x)
    have a := add_le_add_left (p.step i x y) (κ * variation u l (no (u i) x))
    have q := pow_le_pow_left₀ (by positivity) a 2
    have b := p.first i x y
    have d := mul_le_mul_of_nonneg_right (drop (p.other i) (y-J x))
      (show 0 ≤ κ*(‖⟪u i,x⟫_ℂ‖ + variation u l (no (u i) x)) by positivity)
    rw [emitted,path,path,variation]
    linarith only [b,d,q,ih (no (u i) x) (no (v i) y)]

end Link

end ModularTime.Depth

