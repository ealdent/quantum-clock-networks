import ShiftDecay

/-! # Pointwise order supplies simultaneous bounds for both quadratures -/
noncomputable section
namespace ADM.Quantum.ShiftBound
open TorusSpace Wheeler HJ Filter Half Weight
open Shear (Frequencies gain)
open scoped Topology ContDiff
open Weight.OrderTest
set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 1100000

variable {G : L → Prop} {A : L} (q : Observes G A) (ℓ : domain G →ₗ[ℂ] ℂ)

def mean : R →ₗ[ℝ] ℝ := Complex.reLm.comp ((ℓ.restrictScalars ℝ).comp (readout q))

theorem mean_apply (f : R) : mean q ℓ f = (ℓ (readout q f)).re := rfl

def moment (f : R) : ℝ := (ℓ (square (readout q f))).re

theorem reading_positive (hp : DensityPositive A) (ho : OrderPositive ℓ) :
    Positive (mean q ℓ) := by
  intro f hf
  obtain ⟨x,hx,e⟩ := ho (readout q f) (fun z =>
    ⟨_,KernelTrace.mean_nonneg (f*region.read z A) (fun x => by
       rw [map_mul]
       exact mul_nonneg (hf x) (hp z x).le),readout_val q f z⟩)
  rw [mean_apply,e,Complex.ofReal_re]
  exact hx

theorem moment_nonneg (ho : OrderPositive ℓ) (f : R) : 0 ≤ moment q ℓ f := by
  obtain ⟨x,hx,e⟩ := ho.squares (readout q f)
  rw [moment,e,Complex.ofReal_re]
  exact hx

theorem moment_estimate (ho : OrderPositive ℓ) {n : ℕ} {f : R} (hf : Harmonic n f) (m : ℕ) :
    ((n:ℝ)^m)^2 * moment q ℓ f ≤ (ℓ (label (q.energy m))).re := by
  obtain ⟨x,hx,e⟩ := ho _ (order_bound q hf m)
  have t := congrArg Complex.re e
  have sm (c : ℝ) (p : domain G) : ℓ (c • p) = c • ℓ p := map_smul (ℓ.restrictScalars ℝ) c p
  rw [map_sub ℓ,sm,Complex.sub_re,Complex.smul_re,smul_eq_mul,Complex.ofReal_re] at t
  exact sub_nonneg.mp (t.symm ▸ hx)

def FiniteCost (r : ℝ) : Prop :=
  ∀ h : R, ∃ C : ℝ, 0 ≤ C ∧ ∀ n f, Harmonic n f →
    (mean q ℓ (test r f h))^2 ≤ C * moment q ℓ f

theorem simultaneous (ho : OrderPositive ℓ) :
    ∃ K : Frequencies, ∀ j f, Harmonic (K.seq j) f →
      (strength j (K.seq j))^2 * moment q ℓ f ≤ 1 := by
  let E (j : ℕ) := (ℓ (label (q.energy (2*(j+1)+1+1)))).re
  have h (j : ℕ) : ∀ᶠ n : ℕ in atTop, E j ≤ (n:ℝ)^2 := by
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (E j)),
      eventually_ge_atTop 1] with n hn hp
    have : (1:ℝ) ≤ n := by exact_mod_cast hp
    exact le_trans hn (by nlinarith)
  obtain ⟨K,hK⟩ := Shear.choose_freq _ h
  refine ⟨K,fun j f hf => ?_⟩
  have k := (moment_estimate q ℓ ho hf (2*(j+1)+1+1)).trans (hK j)
  have he : 0 < (K.seq j:ℝ) := by exact_mod_cast K.pos j
  rw [pow_succ _ (2*(j+1)+1),mul_pow] at k
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos he)
  rw [one_mul,mul_right_comm]
  exact k

theorem along_of_cost {r : ℝ} (hc : FiniteCost q ℓ r) {K : Frequencies}
    (hk : ∀ j f, Harmonic (K.seq j) f → (strength j (K.seq j))^2 * moment q ℓ f ≤ 1)
    (f : ℕ → R) (hf : ∀ n, Harmonic n (f n)) :
    Along K (response (mean q ℓ) r f) := by
  intro h
  obtain ⟨C,hC,b⟩ := hc h
  refine ⟨Real.sqrt C,fun j => ?_⟩
  rw [response,LinearMap.comp_apply,← Real.sqrt_sq_eq_abs,mul_pow]
  apply Real.sqrt_le_sqrt
  refine (mul_le_mul_of_nonneg_left (b _ _ (hf _)) (sq_nonneg _)).trans ?_
  rw [mul_left_comm]
  exact mul_le_of_le_one_right hC (hk _ _ (hf _))

theorem cost_vanish {r : ℝ} (hp : DensityPositive A) (ho : OrderPositive ℓ)
    (hr : r ≠ 0) (hc : FiniteCost q ℓ r) : ℓ (readout q 1) = 0 := by
  obtain ⟨K,hK⟩ := simultaneous q ℓ ho
  have h := zero (reading_positive q ℓ hp ho) hr
    (along_of_cost q ℓ hc hK mode fun _ => .inl rfl)
    (along_of_cost q ℓ hc hK partner fun _ => .inr rfl)
  obtain ⟨x,_,e⟩ := ho (readout q 1) (fun z =>
    ⟨_,(avg_pos (region.read z A) (hp z)).le,by rw [readout_val,one_mul]⟩)
  rw [mean_apply,e,Complex.ofReal_re] at h
  rw [e,h,Complex.ofReal_zero]

theorem one_eq (h : G A) : readout q 1 = label h := by
  apply OrderTest.ext
  intro z
  rw [readout_val,one_mul,label_val]
  rfl

variable (hG : ∀ {a}, Low a → G a)

theorem inverse_pos : DensityPositive metric.w := by
  intro z x
  rw [← factor_sq,map_pow,map_pow]
  exact pow_pos (factor_pos z x) 2

theorem inverse_zero (ho : OrderPositive ℓ) (hc : FiniteCost (inverse_observed hG) ℓ 1) :
    ℓ (label (hG InverseNull.inverse_low)) = 0 := by
  rw [← one_eq (inverse_observed hG)]
  exact cost_vanish _ _ inverse_pos ho one_ne_zero hc

theorem low_ideal (ho : OrderPositive ℓ) (hc : FiniteCost (inverse_observed hG) ℓ 1) :
    InverseNull.ideal hG ≤ LinearMap.ker ℓ :=
  (InverseNull.ideal_iff ho hG).mpr (inverse_zero ℓ hG ho hc)

#print axioms reading_positive
#print axioms moment_estimate
#print axioms simultaneous
#print axioms along_of_cost
#print axioms cost_vanish
#print axioms inverse_zero
#print axioms low_ideal
end ADM.Quantum.ShiftBound
