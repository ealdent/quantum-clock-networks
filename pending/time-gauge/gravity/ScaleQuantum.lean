import ScaleQuantumClock

/-! # Finite quantum evolution and a local probability clock

Import this module for the full package. The three results below separate
ordinary transition probabilities, first-order information obtainable
by interference, and an injective reading on an actual physical solution.
-/
noncomputable section

namespace ADM.Quantum.ScaleQuantum
open Set Filter ComplexConjugate
open scoped Topology ContDiff InnerProductSpace

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {H : ℝ → ι → ι → ℂ} {J K : Set ℝ} {κ s t : ℝ}
variable {ψ φ : ℝ → State ι}

variable {p q : ι}

namespace Window
variable (W : Window H J)

/-- The quadratic coefficient of a bare transition probability.
This two-sided limit needs only continuity of the matrix. -/
theorem quadratic_transition (κ : ℝ) (hs : s ∈ J) (hpq : p ≠ q) :
    Tendsto (fun t => probability p (W.U κ t s (ket q)) / (t - s) ^ 2)
      (𝓝[≠] s) (𝓝 (κ ^ 2 * ‖H s p q‖ ^ 2)) := by
  have h := hasDerivAt_iff_tendsto_slope.mp (W.transition_hasDerivAt κ hs p q)
  have e (t : ℝ) :
      probability p (W.U κ t s (ket q)) / (t - s) ^ 2 =
        ‖slope (fun u => W.U κ u s (ket q) p) s t‖ ^ 2 := by
    rw [probability, slope_def_module, W.U_self κ hs, ket_apply, if_neg hpq, sub_zero,
      norm_smul, norm_inv, Real.norm_eq_abs, mul_pow, inv_pow, sq_abs, div_eq_mul_inv, mul_comm]
  have he : κ ^ 2 * ‖H s p q‖ ^ 2 = ‖-Complex.I * (κ : ℂ) * H s p q‖ ^ 2 := by
    rw [norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs, mul_pow, sq_abs]
  simp_rw [e]
  rw [he]
  exact h.norm.pow 2

/-- Exact criterion for a nonzero first-order response at the chosen
coordinate. It does not rule out higher-order signals at a stationary point. -/
theorem sensitive_iff (κ : ℝ) (hs : s ∈ J) (p : ι) :
    (∃ x : State ι, ‖x‖ = 1 ∧
      deriv (fun t => probability p (W.U κ t s x)) s ≠ 0) ↔
    κ ≠ 0 ∧ ∃ q : ι, p ≠ q ∧ H s p q ≠ 0 := by
  constructor
  · rintro ⟨x, _, hn⟩
    rw [(W.probability_initial κ hs x p).deriv] at hn
    refine ⟨fun hκ => hn (by rw [hκ, mul_zero, zero_mul]), ?_⟩
    by_contra h
    have hdiag : hamiltonian (H s) x p = H s p p * x p := by
      rw [hamiltonian_apply, Finset.sum_eq_single p]
      · intro q _ hq
        have hz : H s p q = 0 := by_contra fun e => h ⟨q, hq.symm, e⟩
        rw [hz, zero_mul]
      · simp
    apply hn
    rw [hdiag, mul_assoc (H s p p), Complex.mul_conj', ← Complex.ofReal_pow, Complex.im_mul_ofReal,
      Complex.conj_eq_iff_im.mp (W.hermitian s hs p p).symm, zero_mul, mul_zero]
  · rintro ⟨hκ, q, hpq, hne⟩
    obtain ⟨z, _, hu, hd, _⟩ := W.balanced_clock hκ hs hpq hne
    exact ⟨balanced p q z, hu, by rwa [(W.balanced_hasDerivAt κ hs hpq z).deriv]⟩

end Window

/-- Application theorem from entry germs alone. The resulting common
window supports all initial states and one normalized kernel element
whose fixed p measurement gives an injective reading throughout it. -/
theorem local_clock
    (hC : ∀ i j, ContDiffAt ℝ ∞ (fun t => H t i j) s)
    (hH : ∀ᶠ t in 𝓝 s, ∀ i j, H t i j = conj (H t j i))
    (hκ : κ ≠ 0) (hpq : p ≠ q) (hne : H s p q ≠ 0) :
    ∃ ε > 0, ∃ W : Window H (Ioo (s - ε) (s + ε)), ∃ f : W.Physical κ,
      ‖f‖ = 1 ∧ probability p (f s) = 1 / 2 ∧
        InjOn (fun t => probability p (f t)) (Ioo (s - ε) (s + ε)) := by
  obtain ⟨r, hr, W⟩ := window_of_smooth hC hH
  have hs : s ∈ Ioo (s - r) (s + r) := ⟨sub_lt_self s hr, lt_add_of_pos_right s hr⟩
  obtain ⟨z, _, hu, _, ε, hε, hsub, _, hinj⟩ := W.balanced_clock hκ hs hpq hne
  let V := W.restrict isOpen_Ioo (convex_Ioo _ _) hsub
  have hs' : s ∈ Ioo (s - ε) (s + ε) := ⟨sub_lt_self s hε, lt_add_of_pos_right s hε⟩
  let f := (V.eval κ hs').symm (balanced p q z)
  have h₀ : f s = balanced p q z := (V.eval κ hs').apply_symm_apply _
  have e (t : ℝ) (ht : t ∈ Ioo (s - ε) (s + ε)) :
      W.U κ t s (balanced p q z) = f t := by
    rw [W.U_agree κ V hsub (eqOn_refl _ _) hs' ht, ← h₀, V.U_eval κ hs' ht]
  refine ⟨ε, hε, V, f, ((V.eval κ hs').symm.norm_map _).trans hu,
    by rw [h₀, probability_balanced hpq], ?_⟩
  intro t ht u hu' he
  apply hinj ht hu'
  dsimp only
  rw [e t ht, e u hu']
  exact he

#print axioms Window.quadratic_transition
#print axioms Window.sensitive_iff
#print axioms local_clock
end ADM.Quantum.ScaleQuantum
