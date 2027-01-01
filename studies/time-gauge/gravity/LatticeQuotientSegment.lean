import LatticeQuotientControl

/-! Quantitative Grönwall inequality for the orbit gap. A segment may
be traversed in either direction and its endpoints may coincide. -/
noncomputable section
namespace ADM.Quantum.LatticeChart
open TorusSpace Filter Set
open LocalHessian (phase)
open LatticeCharge (Site)
open scoped Topology ContDiff NNReal
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 1100000

variable {S : Finset Site} {s c : ℝ}

variable {u : Chart S s c} {γ η : ℝ → Input S} {p q : ℝ}

private theorem affine_between {r : ℝ} (hr : r ∈ Icc (0:ℝ) 1) (p q : ℝ) :
    p + r * (q-p) ∈ uIcc p q := by
  rw [mem_uIcc]
  rcases le_total p q with hp|hp
  · exact Or.inl ⟨le_add_of_nonneg_right (mul_nonneg hr.1 (sub_nonneg.mpr hp)),
      by nlinarith [mul_nonneg (sub_nonneg.mpr hr.2) (sub_nonneg.mpr hp)]⟩
  · exact Or.inr ⟨by nlinarith [mul_nonneg (sub_nonneg.mpr hr.2) (sub_nonneg.mpr hp)],
      add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos hr.1 (sub_nonpos.mpr hp))⟩

/-- The Lipschitz estimate is only needed around one curve and the
closest images of its competitor. The competitor itself need not lie
in that neighborhood. -/
theorem orbit_comparison {K : ℝ≥0} {W : Set (Input S)}
    (hL : LipschitzOnWith K (canonicalField (-4/c) u.H) W)
    (hW : ∀ x ∈ W, Inside s u.t x)
    (hγ : ∀ t ∈ uIcc p q, UnitCharacteristic u γ t)
    (hη : ∀ t ∈ uIcc p q, UnitCharacteristic u η t)
    (hx : ∀ t ∈ uIcc p q, γ t ∈ W)
    (hy : ∀ t ∈ uIcc p q, ∀ a, Nearest (γ t) (η t) a → act a (η t) ∈ W) :
    ∃ a, Nearest (γ q) (η q) a ∧ ∀ b,
      Real.exp (-(2 * ‖euclidean S‖ * (K:ℝ) * |q-p|)) *
        squareGap (γ q) (η q) a ≤ squareGap (γ p) (η p) b := by
  let τ : ℝ → ℝ := fun r => p + r * (q-p)
  have hin {r} (hr : r ∈ Icc (0:ℝ) 1) : τ r ∈ uIcc p q := affine_between hr p q
  have ht (r : ℝ) : HasDerivAt τ (q-p) r := by
    simpa only [one_mul] using (((hasDerivAt_id' r).mul_const (q-p)).const_add p)
  let F := fun r a => squareGap (γ (τ r)) (η (τ r)) a
  let A := 2 * ‖euclidean S‖ * (K:ℝ)
  have hf : ∀ r ∈ Icc (0:ℝ) 1, ∀ a : Point,
      ContinuousAt (fun z : ℝ × Point => F z.1 z.2) (r,a) := by
    intro r hr a
    have ht' : ContinuousAt (fun z : ℝ × Point => τ z.1) (r,a) :=
      by unfold τ; fun_prop
    have h₁ := (hγ (τ r) (hin hr)).continuousAt.comp (f:=fun z : ℝ × Point => τ z.1) (x:=(r,a)) ht'
    have h₂ := (hη (τ r) (hin hr)).continuousAt.comp (f:=fun z : ℝ × Point => τ z.1) (x:=(r,a)) ht'
    exact squareGap_continuousAt h₁ h₂ continuousAt_snd
  have hp : ∀ a : Point, ∃ b ∈ angleBox, ∀ r, F r b = F r a := by
    intro a
    obtain ⟨b,hb,he⟩ := angleBox_rep (S:=S) a
    exact ⟨b,hb,fun r => by simp only [F,squareGap,he]⟩
  have hv : ∀ r ∈ Ico (0:ℝ) 1, ∀ a : Point, (∀ b, F r a ≤ F r b) →
      ∃ v : ℝ, HasDerivAt (fun w => F w a) v r ∧ v ≤ A * |q-p| * F r a := by
    intro r hr a hm
    have hi := hin (Ico_subset_Icc_self hr)
    obtain ⟨v,hd,he⟩ := nearest_deriv_bound hL hW (hγ _ hi) (hη _ hi) (a:=a) hm
      (hx _ hi) (hy _ hi _ hm)
    refine ⟨v*(q-p), hd.comp r (ht r), ?_⟩
    apply (le_abs_self _).trans
    rw [abs_mul]
    apply (mul_le_mul_of_nonneg_right he (abs_nonneg _)).trans
    change A * F r a * |q-p| ≤ _
    exact le_of_eq (by ring)
  obtain ⟨a,ha,hb⟩ := minimum_comparison F (A * |q-p|) hf hp hv
  have h0 : τ 0 = p := by simp [τ]
  have h1 : τ 1 = q := by simp [τ]
  refine ⟨a,?_,?_⟩
  · simpa only [F,h1,Nearest] using ha
  · simpa only [A,F,h0,h1] using hb

#print axioms orbit_comparison
end ADM.Quantum.LatticeChart
