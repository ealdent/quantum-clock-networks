import TorusCanonicalTestingMGF
import TorusCanonicalTrialsBound

/-! # Simultaneous exponential tails under a finite independent law -/
noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical.Trials
open scoped Classical
variable {ι : Type*} {n : ℕ} {p : ι → ℝ} {ε : ℝ}
variable [Fintype ι]

/-- Two-sided Hoeffding bound for any failure set excluded by simultaneous
coordinate accuracy. The threshold itself can count as a failure. -/
theorem hoeffding_mass (hp : ∀ i, 0 ≤ p i) (h1 : ∑ i, p i = 1) (hn : 0 < n)
    (he : 0 < ε) {S : Finset (Record ι n)}
    (hs : ∀ a, (∀ i, |empirical a i - p i| < ε) → a ∉ S) :
    mass p S ≤ 2 * (Fintype.card ι:ℝ) * Real.exp (-2*(n:ℝ)*ε^2) := by
  let Z (a : Record ι n) (i : ι) (t : ℝ) :=
    Real.exp (t*(n:ℝ)*(empirical a i-p i))
  let H (a : Record ι n) (i : ι) := Z a i (4*ε) + Z a i (-4*ε)
  have hH (a : Record ι n) (i : ι) : 0 ≤ H a i :=
    add_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
  have ht (a : Record ι n) (ha : a ∈ S) : Real.exp (4*(n:ℝ)*ε^2) ≤ ∑ i, H a i := by
    obtain ⟨i,hi⟩ := not_forall.mp (show ¬ ∀ i, |empirical a i-p i| < ε from
      fun h => hs a h ha)
    refine le_trans ?_ (Finset.single_le_sum (f:=H a) (fun j _ => hH a j) (Finset.mem_univ i))
    have hnb := mul_le_mul_of_nonneg_left (le_of_not_gt hi) (by positivity : 0 ≤ 4*ε*(n:ℝ))
    unfold H Z
    rcases le_total 0 (empirical a i-p i) with h|h
    · rw [abs_of_nonneg h] at hnb
      refine (Real.exp_le_exp.mpr ?_).trans (le_add_of_nonneg_right (Real.exp_pos _).le)
      linarith only [hnb]
    · rw [abs_of_nonpos h] at hnb
      refine (Real.exp_le_exp.mpr ?_).trans (le_add_of_nonneg_left (Real.exp_pos _).le)
      linarith only [hnb]
  have hsum (i : ι) : ∑ a : Record ι n, weight p a * H a i ≤
      2 * Real.exp (2*(n:ℝ)*ε^2) := by
    unfold H Z
    simp_rw [mul_add]
    rw [Finset.sum_add_distrib,two_mul]
    refine add_le_add ((empirical_exp hp h1 hn i (4*ε)).trans_eq ?_)
      ((empirical_exp hp h1 hn i (-4*ε)).trans_eq ?_) <;> congr 1 <;> ring
  apply le_of_mul_le_mul_right _ (Real.exp_pos (4*(n:ℝ)*ε^2))
  calc
    _ ≤ ∑ a ∈ S, weight p a * ∑ i, H a i := by
      rw [mass,Finset.sum_mul]
      exact Finset.sum_le_sum fun a ha => mul_le_mul_of_nonneg_left (ht a ha) (weight_nonneg hp a)
    _ ≤ ∑ a : Record ι n, weight p a * ∑ i, H a i :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) fun a _ _ =>
        mul_nonneg (weight_nonneg hp a) (Finset.sum_nonneg fun i _ => hH a i)
    _ ≤ ∑ _ : ι, 2 * Real.exp (2*(n:ℝ)*ε^2) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_le_sum fun i _ => hsum i
    _ = _ := by
      rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_assoc (2*(Fintype.card ι:ℝ)),
        ← Real.exp_add,show -2*(n:ℝ)*ε^2+4*(n:ℝ)*ε^2 = 2*n*ε^2 by ring]
      ring

theorem hoeffding (hp : ∀ i, 0 ≤ p i) (h1 : ∑ i, p i = 1) (hn : 0 < n)
    (he : 0 < ε) {bad : Record ι n → Prop}
    (hs : ∀ a, (∀ i, |empirical a i - p i| < ε) → ¬ bad a) :
    risk p bad ≤ 2 * (Fintype.card ι:ℝ) * Real.exp (-2*(n:ℝ)*ε^2) := by
  refine hoeffding_mass hp h1 hn he ?_
  exact fun a ha h => hs a ha (Finset.mem_filter.mp h).2

theorem hoeffding_concentration (hp : ∀ i, 0 ≤ p i) (h1 : ∑ i, p i = 1)
    (hn : 0 < n) (he : 0 < ε) :
    risk p (fun a : Record ι n => ε ≤ ‖empirical a - p‖) ≤
      2 * (Fintype.card ι:ℝ) * Real.exp (-2*(n:ℝ)*ε^2) :=
  hoeffding hp h1 hn he fun a ha => not_le.mpr ((close_iff he a p).mpr ha)

/-- A deterministic discrepancy δ between the finite input law and the
reference law adds to the required decoding radius. -/
theorem hoeffding_near (hp : ∀ i, 0 ≤ p i) (h1 : ∑ i, p i = 1)
    (hn : 0 < n) (he : 0 < ε) {q : ι → ℝ} {δ : ℝ} (hq : ∀ i, |p i-q i| ≤ δ)
    {bad : Record ι n → Prop}
    (hs : ∀ a, (∀ i, |empirical a i-q i| < ε+δ) → ¬ bad a) :
    risk p bad ≤ 2 * (Fintype.card ι:ℝ) * Real.exp (-2*(n:ℝ)*ε^2) := by
  refine hoeffding hp h1 hn he fun a ha => hs a fun i => ?_
  exact (abs_sub_le _ (p i) _).trans_lt (add_lt_add_of_lt_of_le (ha i) (hq i))

#print axioms hoeffding_mass
#print axioms hoeffding
#print axioms hoeffding_concentration
#print axioms hoeffding_near
end ADM.Quantum.Osgood.Quadratic.Canonical.Trials
