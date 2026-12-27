import Formal.ClockInterveneQuadrature

/-! One accessible off-diagonal discrepancy of size r can be exposed
by a *single* pair of local energy-conserving binary comparisons with
at least r difference in agreement. No global tomography is needed. -/
noncomputable section
namespace ClockNetwork.Intervene.Visibility
open Sector PairTest Carrier Complex Finset
open scoped ComplexConjugate

variable {L R : Type}
open scoped Classical

theorem axis {d : ℂ} (nz : d ≠ 0) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ (d * conj z).re = ‖d‖ := by
  refine ⟨d / (‖d‖ : ℂ),by simp [div_self (norm_ne_zero_iff.mpr nz)],?_⟩
  rw [map_div₀,conj_ofReal,← mul_div_assoc,mul_conj,normSq_eq_norm_sq,ofReal_pow,pow_two,
    mul_div_cancel_right₀ _ (ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr nz)),ofReal_re]

variable [Fintype L] [Fintype R]

/-- Rotating the two local phases oppositely leaves the specified
entry alone and changes the sign of the other (crossed) entry. -/
theorem cancel {ρ : Table (L × R)} (s : State ρ)
    (p q : L) (r t : R) (z : ℂ) :
    agree ρ (probe p q z) (probe r t 1) +
      agree ρ (probe p q (z*I)) (probe r t (-I)) =
      1 + 2*(ρ (p,r) (q,t) * conj z).re := by
  rw [main_pair s,main_pair s]
  simp [mul_re,mul_im]
  ring

theorem entry_detected {H : L → ℝ} {K : R → ℝ} {ρ σ : Table (L × R)}
    (s : State ρ) (u : State σ) {x y : L × R} (ne : x ≠ y)
    (a : H x.1 = H y.1) (b : K x.2 = K y.2) (d : ρ x y ≠ σ x y) :
    ∃ A B, Available H A ∧ Available K B ∧
      ‖ρ x y - σ x y‖ ≤ agree ρ A B - agree σ A B := by
  obtain ⟨z,k,e⟩ := axis (sub_ne_zero.mpr d)
  rw [sub_mul,sub_re] at e
  rcases x with ⟨p,r⟩
  rcases y with ⟨q,t⟩
  change H p = H q at a
  change K r = K t at b
  by_cases l : p = q
  · subst q
    have j : r ≠ t := fun h => ne (by rw [h])
    refine ⟨_,_,single_available H p,probe_available b j k,?_⟩
    rw [first_conditional s,first_conditional u]
    linarith
  by_cases j : r = t
  · subst t
    refine ⟨_,_,probe_available a l k,single_available K r,?_⟩
    rw [second_conditional s,second_conditional u]
    linarith
  by_cases g : ‖ρ (p,r) (q,t) - σ (p,r) (q,t)‖ ≤
      agree ρ (probe p q z) (probe r t 1) - agree σ (probe p q z) (probe r t 1)
  · exact ⟨_,_,probe_available a l k,probe_available b j norm_one,g⟩
  refine ⟨_,_,probe_available a l (show ‖z * I‖ = 1 by simp [k]),
    probe_available b j (show ‖-I‖ = 1 by simp),?_⟩
  linarith [cancel s p q r t z,cancel u p q r t z]

end ClockNetwork.Intervene.Visibility
