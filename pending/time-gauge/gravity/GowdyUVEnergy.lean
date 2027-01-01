import GowdyUVStep

/-!
# A monotone energy and a sharp antilinear bound

The exact oscillator with frequency squared k²+1/(4t²) has decreasing
normalized energy. The determinant constraint converts the resulting
quadratic form inequality into a second-order bound for β.
-/

noncomputable section
namespace ADM.Gowdy.UV
open Set
set_option maxHeartbeats 970000

def excess (k t : ℝ) := 1 / (4*k^2*t^2)

variable {k s t : ℝ}

def energy (f : Mode k) (t : ℝ) := y f t ^ 2 + v f t ^ 2 + excess k t * y f t ^ 2

theorem excess_nonneg (k t : ℝ) : 0 ≤ excess k t := by unfold excess; positivity

theorem energy_deriv (f : Mode k) (hk : 0 < k) (ht : 0 < t) :
    HasDerivAt (energy f) (-(y f t ^ 2 / (2*k^2*t^3))) t := by
  have dh : HasDerivAt (excess k) (-(1/(2*k^2*t^3))) t := by
    convert (hasDerivAt_const t (1:ℝ)).div (((hasDerivAt_id' t).pow 2).const_mul (4*k^2))
      (by change 4*k^2*t^2 ≠ 0; positivity) using 1
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, Pi.pow_apply]
    field_simp
    ring
  have a := (y_deriv_k f hk ht).pow 2
  have b := (v_deriv f hk ht).pow 2
  convert (a.add b).add (dh.mul a) using 1
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, Pi.pow_apply, excess]
  field_simp
  ring

theorem energy_decreases (f : Mode k) (hk : 0 < k) : AntitoneOn (energy f) (Ioi 0) := by
  refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioi (0:ℝ))
    (fun _ hx => (energy_deriv f hk hx).continuousAt.continuousWithinAt)
    (fun _ hx => (energy_deriv f hk (interior_subset hx)).hasDerivWithinAt) ?_
  intro t ht
  have ht' : 0 < t := interior_subset ht
  exact neg_nonpos.mpr (by positivity)

def Step.contracts (M : Step) (ε : ℝ) : Prop :=
  ∀ x r : ℝ, M.top x r ^ 2 + M.bot x r ^ 2 ≤ (1+ε)*x^2 + r^2

theorem scaled_contracts (hk : 0 < k) (hs : 0 < s) (hst : s ≤ t) :
    (scaled k s t).contracts (excess k s) := by
  intro a b
  have ht := hs.trans_le hst
  have h := energy_decreases (launch k s a b) hk hs ht hst
  unfold energy at h
  rw [(scaled_transfer hk hs ht a b).1, (scaled_transfer hk hs ht a b).2,
    (launch_data hk hs a b).1, (launch_data hk hs a b).2] at h
  nlinarith only [h, mul_nonneg (excess_nonneg k t) (sq_nonneg ((scaled k s t).top a b))]

namespace Step
variable {M : Step} {ε : ℝ}

theorem column_bounds (h : M.contracts ε) :
    M.a^2 + M.c^2 ≤ 1+ε ∧ M.b^2 + M.d^2 ≤ 1 := by
  constructor
  · simpa [top,bot] using h 1 0
  · simpa [top,bot] using h 0 1

theorem gram_lower (hd : M.det = 1) :
    1 ≤ (M.a^2 + M.c^2)*(M.b^2 + M.d^2) := by
  have e : (M.a^2 + M.c^2)*(M.b^2 + M.d^2) = M.det^2 + (M.a*M.b+M.c*M.d)^2 := by
    unfold det
    ring
  rw [e,hd,one_pow]
  exact le_add_of_nonneg_right (sq_nonneg _)

private theorem discriminant {A B C : ℝ} (ha : 0 ≤ A) (hc : 0 ≤ C)
    (h : ∀ x r : ℝ, 0 ≤ A*x^2 - 2*B*x*r + C*r^2) : B^2 ≤ A*C := by
  rcases ha.eq_or_lt with hz|hp
  · by_cases hb : B = 0
    · rw [hb,← hz]; simp
    · have e := h (C+1) B
      rw [← hz] at e
      nlinarith only [e, mul_nonneg hc (sq_nonneg B), sq_pos_of_ne_zero hb]
  · apply le_of_mul_le_mul_left _ hp
    nlinarith only [h B A]

/-- det(diag(1+ε,1) − MᵀM) ≥ 0. -/
theorem gram_upper (h : M.contracts ε) (hd : M.det = 1) :
    M.a^2 + M.c^2 + (1+ε)*(M.b^2+M.d^2) ≤ 2+ε := by
  obtain ⟨hu,hv⟩ := column_bounds h
  have e := discriminant (B := M.a*M.b + M.c*M.d)
    (sub_nonneg.mpr hu) (sub_nonneg.mpr hv) (by
      intro x r
      have d := h x r
      unfold top bot at d
      linear_combination d)
  have hd' := congrArg (fun x : ℝ => x^2) hd
  simp only [det,one_pow] at hd'
  linear_combination e + hd'

theorem beta_second_order (h : M.contracts ε) (hd : M.det = 1) (he : 0 ≤ ε) :
    ‖M.beta‖ ≤ ε/2 := by
  obtain ⟨hu,_⟩ := column_bounds h
  have e := (gram_lower hd).trans
    (mul_le_mul_of_nonneg_right hu (by positivity))
  have hv : 1-ε ≤ M.b^2 + M.d^2 := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < 1 + ε)
    nlinarith only [e, sq_nonneg ε]
  have hi := gram_upper h hd
  have hh := M.beta_energy
  rw [hd] at hh
  nlinarith only [hh,hi,mul_le_mul_of_nonneg_left hv he,he,norm_nonneg M.beta]

end Step

theorem beta_bound (hk : 0 < k) (hs : 0 < s) (ht : 0 < t) :
    ‖(scaled k s t).beta‖ ≤ excess k (min s t) / 2 := by
  rcases le_total s t with h|h
  · rw [min_eq_left h]
    exact Step.beta_second_order (scaled_contracts hk hs h) (scaled_det hk hs ht) (excess_nonneg _ _)
  · rw [min_eq_right h]
    have e := Step.beta_second_order (scaled_contracts hk ht h) (scaled_det hk ht hs) (excess_nonneg _ _)
    rw [scaled_reverse hk ht hs]
    have d := (scaled k t s).adj_beta_sq
    exact le_trans (le_of_sq_le_sq d.le (norm_nonneg _)) e

#print axioms energy_deriv
#print axioms energy_decreases
#print axioms scaled_contracts
#print axioms Step.gram_lower
#print axioms Step.gram_upper
#print axioms Step.beta_second_order
#print axioms beta_bound

end ADM.Gowdy.UV
