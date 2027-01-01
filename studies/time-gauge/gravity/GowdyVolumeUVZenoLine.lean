import GowdyVolumeUVZenoLeft

/-! # Endpoint phases and the vacuum line under compression -/

noncomputable section
namespace ADM.Gowdy.VolumeUVZeno
open History MeasureTheory Filter ArealWindow VolumeFlow
open ArealFourier (fourier tensor tensor_ae)
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 850000
set_option maxRecDepth 3000
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 3200

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {U : ℝ → ℝ → Product.Op (Kin E)} {Ω : E}
variable {d : ℝ → ℝ} {H : ℕ → ℝ} {L : ℝ → ℝ → ℂ} {K C : ℝ}
variable {m n : ℕ} {f : Weyl.H}

theorem factor_self (d : ℝ → ℝ) (H : ℕ → ℝ) (m : ℕ) {a k : ℝ} (h : ‖L a k‖ = 1) :
    factor d H L m a a k = 1 := by
  rw [factor, Complex.mul_conj, Complex.normSq_eq_norm_sq, h, sub_self, zero_mul,
    mul_zero, neg_zero, Weyl.phase_zero]
  simp

theorem factor_norm (d : ℝ → ℝ) (H : ℕ → ℝ) (m : ℕ) {a b k : ℝ}
    (ha : ‖L a k‖ = 1) (hb : ‖L b k‖ = 1) : ‖factor d H L m a b k‖ = 1 := by
  rw [factor, norm_mul, norm_mul, Weyl.phase_norm, Complex.norm_conj, ha, hb, one_mul, one_mul]

theorem factor_comp (d : ℝ → ℝ) (H : ℕ → ℝ) (m : ℕ) (a b c k : ℝ)
    (h : ‖L b k‖ = 1) :
    factor d H L m b c k * factor d H L m a b k = factor d H L m a c k := by
  have hL : (L c k * conj (L b k)) * (L b k * conj (L a k)) = L c k * conj (L a k) := by
    rw [mul_assoc, ← mul_assoc (conj (L b k)), mul_comm (conj (L b k)), Complex.mul_conj,
      Complex.normSq_eq_norm_sq, h, one_pow, Complex.ofReal_one, one_mul]
  rw [factor, factor, factor, mul_mul_mul_comm, hL, ← Weyl.phase_add,
    show -(k*((d c-d b)*H m)) + -(k*((d b-d a)*H m)) = -(k*((d c-d a)*H m)) by ring]

theorem compressed_vacuum (hΩ : ‖Ω‖ = 1) (U : ℝ → ℝ → Product.Op (Kin E))
    (m n : ℕ) (f : Weyl.H) :
    ∀ᵐ k : ℝ, compressed U Ω m n (tensor f Ω) k =
      ⟪Ω,compressed U Ω m n (tensor f Ω) k⟫_ℂ • Ω := by
  cases n with
  | zero =>
    rw [compressed]
    filter_upwards [tensor_ae f Ω] with k hk
    rw [hk, project_inner hΩ]
  | succ n =>
    rw [compressed]
    filter_upwards [P_ae Ω (U ((n:ℝ)/m) (((n+1:ℕ):ℝ)/m)
      (compressed U Ω m n (tensor f Ω)))] with k hk
    rw [hk, project_inner hΩ]

theorem compressed_norm_ae (hΩ : ‖Ω‖ = 1)
    (hU : ∀ a b (x : Kin E), ∀ᵐ k : ℝ, ‖U a b x k‖ = ‖x k‖)
    (m n : ℕ) (x : Kin E) :
    ∀ᵐ k : ℝ, ‖compressed U Ω m n x k‖ ≤ ‖x k‖ := by
  induction n with
  | zero =>
    rw [compressed]
    exact Eventually.of_forall fun _ => le_rfl
  | succ n ih =>
    let y := compressed U Ω m n x
    let a := (n:ℝ)/m
    let b := ((n+1:ℕ):ℝ)/m
    rw [compressed]
    filter_upwards [ih, P_ae Ω (U a b y), hU a b y] with k hk hp hu
    rw [hp, norm_smul, hΩ, mul_one]
    refine (norm_inner_le_norm _ _).trans ?_
    rw [hΩ, one_mul, hu]
    exact hk

theorem amplitude_le (hΩ : ‖Ω‖ = 1)
    (hU : ∀ a b (x : Kin E), ∀ᵐ k : ℝ, ‖U a b x k‖ = ‖x k‖)
    (m n : ℕ) (f : Weyl.H) :
    ∀ᵐ k : ℝ, ‖⟪Ω,compressed U Ω m n (tensor f Ω) k⟫_ℂ‖ ≤ ‖f k‖ := by
  filter_upwards [compressed_norm_ae hΩ hU m n (tensor f Ω), tensor_ae f Ω] with k hk ht
  refine (norm_inner_le_norm _ _).trans ?_
  rw [hΩ, one_mul]
  rwa [ht, norm_smul, hΩ, mul_one] at hk

#print axioms factor_self
#print axioms factor_norm
#print axioms factor_comp
#print axioms compressed_vacuum
#print axioms compressed_norm_ae
#print axioms amplitude_le

end ADM.Gowdy.VolumeUVZeno
