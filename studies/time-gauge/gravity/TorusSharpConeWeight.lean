import TorusSharpFree

/-! # A form bound on one shear controls growth under that shear. -/
noncomputable section
namespace ADM.Quantum.Sharp.Free.Cone
open scoped Topology Real InnerProductSpace ComplexConjugate
open AntiWick.Infinite (neutral)
open NormalField (Op)
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

/-- Real diagonal testing of a possibly unbounded core operator. -/
def quad (S : Op D) (x : D) : ℝ := (⟪j x,j (S x)⟫_ℂ).re

private def bi (S : Op D) (x y : D) : ℝ := (⟪j x,j (S y)⟫_ℂ).re

private theorem bi_swing (S : Op D) (x y : D) (r : ℝ) :
    quad S (x + (r : ℂ) • y) =
      quad S x + r * bi S x y + r * bi S y x + r^2 * quad S y := by
  simp only [quad,bi,map_add,map_smul,inner_add_left,inner_add_right,inner_smul_left,
    inner_smul_right,Complex.conj_ofReal,Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,sub_zero]
  ring

variable {i : Fin 5} {S : Op D} {K : ℝ}

private theorem commQ (hc : S * Q i = Q i * S) (x : D) : S (Q i x) = Q i (S x) :=
  DFunLike.congr_fun hc x

/-- Evaluating the two order inequalities on Qx ± Kx. No domain closures are used. -/
theorem dominated_step (hc : S * Q i = Q i * S) (hk : 0 < K)
    (hd : ∀ x, |quad (S * Q i) x| ≤ K * quad S x) (x : D) :
    quad S (Q i x) ≤ K^2 * quad S x := by
  have h₁ := (abs_le.mp (hd (Q i x + (K:ℂ) • x))).2
  have h₂ := (abs_le.mp (hd (Q i x + ((-K : ℝ):ℂ) • x))).1
  rw [bi_swing,bi_swing] at h₁ h₂
  have h₃ : bi (S * Q i) (Q i x) x = quad S (Q i x) := rfl
  have h₄ : bi (S * Q i) x (Q i x) = quad S (Q i x) := by
    change (⟪j x,j (S (Q i (Q i x)))⟫_ℂ).re = _
    rw [commQ hc,← Q_sym i]
    rfl
  rw [h₃,h₄] at h₁ h₂
  apply le_of_mul_le_mul_left _ hk
  linarith only [h₁,h₂]

/-- This auxiliary weight controls the physical norm of Sx without assuming S bounded. -/
def weight (S : Op D) (x : D) := quad S x + quad S (S x)

theorem weight_le (hs : NormalField.Sym j S) (hp : ∀ x, 0 ≤ quad S x) (x : D) :
    2 * ‖j (S x)‖ ^ 2 ≤ weight S x := by
  have h := hp (x - S x)
  simp only [quad,map_sub,inner_sub_left,inner_sub_right,Complex.sub_re] at h
  have hx : (⟪j (S x),j (S x)⟫_ℂ).re = ‖j (S x)‖ ^ 2 :=
    inner_self_eq_norm_sq (𝕜 := ℂ) _
  rw [← hs x (S x),hx] at h
  unfold weight quad
  linarith

theorem weight_step (hc : S * Q i = Q i * S) (hk : 0 < K)
    (hd : ∀ x, |quad (S * Q i) x| ≤ K * quad S x) (x : D) :
    weight S (Q i x) ≤ K^2 * weight S x := by
  rw [weight,weight,commQ hc,mul_add]
  exact add_le_add (dominated_step hc hk hd x) (dominated_step hc hk hd (S x))

#print axioms dominated_step
#print axioms weight_le
#print axioms weight_step

end ADM.Quantum.Sharp.Free.Cone
