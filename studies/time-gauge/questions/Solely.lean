import Pace
import Floor

/- Nothing is given but the set of questions. No reading has a number, no order is given, and neither is the symmetry. Two people each find a time for the readings and a symmetry of the universe that moves the
   questions along in this time. How far can they disagree? -/
namespace Solely
open Carried Lawful Bound
open scoped InnerProductSpace

variable {R J S : Type*} [NormedAddCommGroup J] [InnerProductSpace ℂ J] [NormedAddCommGroup S] [InnerProductSpace ℂ S] {Q : R → J →ₗ[ℂ] J} {p : R → R → ℝ} {t t' : R → ℝ} {k k' : ℝ} {V V' : ℝ → J →ₗᵢ[ℂ] J}
  {E : ℝ → J →ₗ[ℂ] J} {D : Set S} {P : ℝ → S →ₗᵢ[ℂ] J}

/-- An account of the questions `Q` in terms of a time. The reading `r` has the time `t r`, the question is `E (t r)`, and the symmetry `V` moves the questions along in this time. The times fit the differences
    `p` between the questions. -/
structure Account (Q : R → J →ₗ[ℂ] J) (p : R → R → ℝ) (k : ℝ) (t : R → ℝ) (E : ℝ → J →ₗ[ℂ] J) (V : ℝ → J →ₗᵢ[ℂ] J) : Prop where
  fits : Pace.Fits p k t
  same : ∀ r, Q r = E (t r)
  moves : Moves E V

/-- **The set of questions alone fixes the time and the law.** Let only numbers commute with what the questions do to the rest. Then any two accounts have the same time up to the zero point, the unit and the
    direction, and the same symmetry up to a number: `V'` in the time `s x` does the same as `V` in the time `x`. -/
theorem alone (q : Asks E) (r : Rule E D P) (whole : ∀ U : S →ₗ[ℂ] S, (∀ a, Seen E P a → ∀ u, U (a u) = a (U u)) → ∃ z : ℂ, ∀ u, U u = z • u) {E' : ℝ → J →ₗ[ℂ] J}
    (a : Account Q p k t E V) (a' : Account Q p k' t' E' V') :
    ∃ b s : ℝ, (s = k / k' ∨ s = -(k / k')) ∧ (∀ r, t' r = b + s * t r) ∧ ∃ z : ℝ → ℂ, ∀ x y u, V' (s * x) (P y u) = z x • V x (P y u) := by
  obtain ⟨b, s, hs, e⟩ := Pace.one_time a.fits a'.fits
  have same : ∀ y, E' (b + s * y) = E y := fun y => by
    obtain ⟨r, rfl⟩ := a.fits.bij.2 y
    rw [← e, ← a'.same, a.same]
  -- In the other unit the second symmetry moves the same questions in the same way.
  have m' : Moves E fun x => V' (s * x) :=
    { none := fun x => by rw [mul_zero]; exact a'.moves.none x
      add := fun x y z => by rw [mul_add]; exact a'.moves.add _ _ z
      shift := fun x y z => by
        have := a'.moves.shift (s * x) (b + s * y) z
        rw [show b + s * y + s * x = b + s * (y + x) by ring, same, same] at this
        exact this }
  obtain ⟨z, -, hz⟩ := law_fixed q r whole a.moves m'
  exact ⟨b, s, hs, e, z, hz⟩

/-- **And the direction.** Let the energy of the one account have no ceiling and that of the other a floor, and let the questions reach the whole universe. Then the two times have the same direction. -/
theorem direction (q : Asks E) (r : Rule E D P) (whole : ∀ U : S →ₗ[ℂ] S, (∀ a, Seen E P a → ∀ u, U (a u) = a (U u)) → ∃ z : ℂ, ∀ u, U u = z • u) {E' : ℝ → J →ₗ[ℂ] J}
    (a : Account Q p k t E V) (a' : Account Q p k' t' E' V') (cont : ∀ x, Continuous fun t => V t x) (cont' : ∀ x, Continuous fun t => V' t x)
    (reach : Dense (Submodule.span ℂ {x | ∃ s u, x = P s u} : Set J)) {b' : ℝ} (floor' : ∀ x e, Floor.Mean V' x e → b' * ‖x‖ ^ 2 ≤ e)
    (open' : ∀ B : ℝ, ∃ x e, Floor.Mean V x e ∧ B * ‖x‖ ^ 2 < e) : ∃ b, ∀ r, t' r = b + k / k' * t r := by
  obtain ⟨c, s, hs, e, z, hz⟩ := alone q r whole a a'
  rcases hs with hs | hs
  · exact ⟨c, fun r => by rw [e, hs]⟩
  exfalso
  have s0 : s < 0 := by rw [hs]; have := a.fits.pos; have := a'.fits.pos; have : 0 < k / k' := by positivity
                        linarith
  have all : ∀ x y, V' (s * x) y = z x • V x y := fun x y => by
    have : (fun y => V' (s * x) y) = fun y => z x • V x y := Continuous.ext_on reach (V' (s * x)).continuous ((V x).continuous.const_smul _) fun y hy => by
      induction hy using Submodule.span_induction with
      | mem y h => obtain ⟨w, u, rfl⟩ := h; exact hz x w u
      | zero => simp
      | add y y' _ _ i j => simp only [map_add, smul_add] at i j ⊢; rw [i, j]
      | smul d y _ i => simp only [map_smul] at i ⊢; rw [i, smul_comm]
    exact congrFun this y
  obtain ⟨x₀, e₀, ⟨y₀, -, he₀⟩, l₀⟩ := open' 0
  have x0 : x₀ ≠ 0 := by rintro rfl; rw [inner_zero_left, mul_zero, Complex.zero_re] at he₀; rw [he₀] at l₀; simp at l₀
  have n0 : ⟪x₀, x₀⟫_ℂ ≠ 0 := inner_self_ne_zero.mpr x0
  have ez : ∀ x, z x = ⟪V x x₀, V' (s * x) x₀⟫_ℂ / ⟪x₀, x₀⟫_ℂ := fun x => by rw [all, inner_smul_right, (V x).inner_map_map, mul_div_cancel_right₀ _ n0]
  have cz : Continuous z := by
    rw [funext ez]
    exact ((cont x₀).inner ((cont' x₀).comp (continuous_const.mul continuous_id))).div_const _
  have z1 : z 0 = 1 := by rw [ez, mul_zero, a.moves.none, a'.moves.none, div_self n0]
  have za : ∀ x y, z (x + y) = z x * z y := fun x y => by
    have h := all (x + y) x₀
    rw [mul_add, a'.moves.add, all y, map_smul, all x, ← a.moves.add, smul_smul] at h
    have ne : V (x + y) x₀ ≠ 0 := fun h => x0 ((V (x + y)).injective (by rw [h, map_zero]))
    rw [mul_comm]; exact (smul_left_injective ℂ ne h).symm
  obtain ⟨ζ, hζ⟩ := Floor.rate cz z1 za
  -- With the opposite direction the floor of the one energy is a ceiling of the other.
  obtain ⟨x, e, ⟨y, hy, he⟩, l⟩ := open' (s * b' - (Complex.I * ζ).re)
  have d : HasDerivAt (fun t => V' t x) (s⁻¹ • (y + ζ • x)) 0 := by
    have h : HasDerivAt (fun t => z t • V t x) (z 0 • y + ζ • V 0 x) (s⁻¹ * 0) := by rw [mul_zero]; exact hζ.smul hy
    have i := h.scomp (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).const_mul s⁻¹)
    have f : (fun t => V' t x) = (fun t => z t • V t x) ∘ fun t => s⁻¹ * id t := funext fun t => by
      simp only [Function.comp_apply, id]; rw [← all, mul_inv_cancel_left₀ s0.ne]
    rw [f]
    refine i.congr_deriv ?_
    simp [z1, a.moves.none]
  have := floor' x _ ⟨_, d, rfl⟩
  have r₁ : ((‖x‖ : ℂ) ^ 2).re = ‖x‖ ^ 2 := by rw [← Complex.ofReal_pow]; exact Complex.ofReal_re _
  have r₂ : ((‖x‖ : ℂ) ^ 2).im = 0 := by rw [← Complex.ofReal_pow]; exact Complex.ofReal_im _
  have en : (Complex.I * ⟪x, s⁻¹ • (y + ζ • x)⟫_ℂ).re = s⁻¹ * ((Complex.I * ⟪x, y⟫_ℂ).re + (Complex.I * ζ).re * ‖x‖ ^ 2) := by
    rw [show s⁻¹ • (y + ζ • x) = ((s⁻¹ : ℝ) : ℂ) • (y + ζ • x) from (Complex.coe_smul _ _).symm, inner_smul_right, inner_add_right, inner_smul_right, inner_self_eq_norm_sq_to_K]
    simp only [Complex.mul_re, Complex.add_re, Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im, RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_re, Complex.ofReal_im, r₁, r₂]
    ring
  rw [en, ← he, ← mul_le_mul_left_of_neg s0, mul_inv_cancel_left₀ s0.ne] at this
  linarith

#print axioms alone
#print axioms direction
end Solely
