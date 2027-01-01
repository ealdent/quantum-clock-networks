import TorusFormLogWeight
import TorusFormPolar

/-! # No uniform energy-relative form bound on the neutral torus blocks -/
noncomputable section
namespace ADM.Quantum.TorusForm
open Filter Set
open LatticeCharge (Site)
open TorusQuantum
open ScaleTT (waveSites waveSites_freq waveSites_disjoint widthConstant widthConstant_pos)
open scoped Topology ComplexConjugate
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 990000

variable {S T : Finset Site} {N L n m : ℕ} {c : ℝ}
variable (b : ScaleTT.Frame) (ρ : Width) (hc : c ≠ 0) (r : ℝ)

/-- Directly the normalized, neutral finite matrix from the model. -/
def H (S : Finset Site) (L : ℕ) : Block S L → Block S L → ℂ :=
  (model b ρ hc S).block L r

theorem H_hermitian (i j : Block S L) : H b ρ hc r S L i j = conj (H b ρ hc r S L j i) :=
  global_hermitian b ρ hc S r i.val j.val

theorem H_vac (i : Block S L) : H b ρ hc r S L i (vac S L) = column b ρ hc r i := rfl

/-- Equal occupation intensities, equal unit weighted norm, unbounded
expectation difference. The two tests depend on the chosen block. -/
theorem contrast_unbounded (r unit : ℝ) (hu : 0 < unit) (B : ℝ) :
    ∃ N, ∀ {S : Finset Site}, bands N ⊆ S → ∀ {L : ℕ}, 3 ≤ L →
      ∀ (b : ScaleTT.Frame), b.unit = unit → ∀ (ρ : Width) {c : ℝ} (hc : c ≠ 0)
        (p : ℝ), p ≤ 2 →
      ∃ y z : Block S L → ℂ, sq (power p) y = 1 ∧ sq (power p) z = 1 ∧
        intensity y = intensity z ∧
        2*B < expectation (H b ρ hc r S L) y - expectation (H b ρ hc r S L) z := by
  obtain ⟨N,hN⟩ := power_unbounded r unit hu B
  refine ⟨N,?_⟩
  intro S hs L hL b hb ρ c hc p hp
  obtain ⟨x,hx,ha,hr⟩ := hN hs hL b hb ρ hc p hp
  have hv : x (vac S L) = 0 := by
    by_contra he
    obtain ⟨n,_,h⟩ := (ha _ he).1
    exact h.ne_zero rfl
  obtain ⟨y,z,hy,hz,hi,he⟩ := opposite_phases (H b ρ hc r S L) (H_hermitian b ρ hc r)
    (power_vac p) hv hx
  exact ⟨y,z,hy,hz,hi,he.symm ▸ mul_lt_mul_of_pos_left hr zero_lt_two⟩

/-- Even a block-dependent diagonal subtraction cannot restore an absolute
bound. The offset may depend on all occupation intensities simultaneously. -/
theorem form_unbounded (r unit : ℝ) (hu : 0 < unit) (B : ℝ) :
    ∃ N, ∀ {S : Finset Site}, bands N ⊆ S → ∀ {L : ℕ}, 3 ≤ L →
      ∀ (b : ScaleTT.Frame), b.unit = unit → ∀ (ρ : Width) {c : ℝ} (hc : c ≠ 0)
        (p : ℝ), p ≤ 2 → ∀ offset : (Block S L → ℝ) → ℝ,
      ∃ y : Block S L → ℂ, sq (power p) y = 1 ∧
        B < |expectation (H b ρ hc r S L) y - offset (intensity y)| := by
  obtain ⟨N,hN⟩ := contrast_unbounded r unit hu B
  refine ⟨N,?_⟩
  intro S hs L hL b hb ρ c hc p hp offset
  obtain ⟨y,z,hy,hz,hi,he⟩ := hN hs hL b hb ρ hc p hp
  by_contra! hn
  have h₁ := (abs_le.mp (hn y hy)).2
  have h₂ := (abs_le.mp (hn z hz)).1
  rw [hi] at h₁
  linarith only [h₁,h₂,he]

/-- No cutoff-independent estimate, already at the fixed occupation ceiling 3. -/
theorem no_relative_form_bound (p : ℝ) (hp : p ≤ 2)
    (offset : ∀ S : Finset Site, (Block S 3 → ℝ) → ℝ) :
    ¬ ∃ K : ℝ, ∀ (S : Finset Site) (y : Block S 3 → ℂ),
      |expectation (H b ρ hc r S 3) y - offset S (intensity y)| ≤ K * sq (power p) y := by
  rintro ⟨K,hK⟩
  obtain ⟨N,hN⟩ := form_unbounded r b.unit b.positive K
  obtain ⟨y,hy,he⟩ := hN (Finset.Subset.refl (bands N)) le_rfl b rfl ρ hc p hp (offset _)
  have hh := hK _ y
  rw [hy,mul_one] at hh
  exact he.not_ge hh

/-- Any uniform vacuum bound would require summability of the reciprocal
envelope, weighted by shell number. The converse is not asserted. -/
theorem necessary_summability
    (D : ℕ → ℝ) (hD : ∀ n, 0 < D n)
    (W : ∀ S : Finset Site, Block S 3 → ℝ)
    (hw : ∀ S i, 0 < W S i) (hd : ∀ S, Dominated D (W S))
    (h : ∃ K : ℝ, ∀ (S : Finset Site) (x : Block S 3 → ℂ), sq (W S) x = 1 →
      (read (column b ρ hc r) x).re ≤ K) :
    Summable (fun n : ℕ => ((n:ℝ)+1) / D n) := by
  by_contra hs
  have ht : Tendsto (testCost D) atTop atTop :=
    (not_summable_iff_tendsto_nat_atTop_of_nonneg
      (fun n : ℕ => div_nonneg (by positivity : 0 ≤ (n:ℝ)+1) (hD n).le)).mp hs
  obtain ⟨K,hK⟩ := h
  obtain ⟨N,hN⟩ := unbounded_of_cost r b.unit b.positive ht K
  obtain ⟨x,hx,_,he⟩ := hN (Finset.Subset.refl (bands N)) le_rfl b rfl ρ hc _ (hw _) (hd _)
  exact he.not_ge (hK _ x hx)

/-- Even the logarithmic enhancement of squared energy leaves a divergent
vacuum row. The conclusion concerns the actual quadratic form and allows
any occupation-diagonal subtraction. -/
theorem log_form_unbounded (r unit : ℝ) (hu : 0 < unit) (B : ℝ) :
    ∃ N, ∀ {S : Finset Site}, bands N ⊆ S → ∀ {L : ℕ}, 3 ≤ L →
      ∀ (b : ScaleTT.Frame), b.unit = unit → ∀ (ρ : Width) {c : ℝ} (hc : c ≠ 0)
        (offset : (Block S L → ℝ) → ℝ),
      ∃ y : Block S L → ℂ, sq logWeight y = 1 ∧
        B < |expectation (H b ρ hc r S L) y - offset (intensity y)| := by
  obtain ⟨N,hN⟩ := unbounded_of_cost r unit hu log_diverges B
  refine ⟨N,?_⟩
  intro S hs L hL b hb ρ c hc offset
  obtain ⟨x,hx,ha,hr⟩ := hN hs hL b hb ρ hc logWeight logWeight_pos log_bound
  have hv : x (vac S L) = 0 := by
    by_contra he
    obtain ⟨n,_,h⟩ := (ha _ he).1
    exact h.ne_zero rfl
  exact after_diagonal (H b ρ hc r S L) (H_hermitian b ρ hc r)
    logWeight_vac hv hx hr offset

#print axioms log_form_unbounded
#print axioms H_hermitian
#print axioms contrast_unbounded
#print axioms form_unbounded
#print axioms no_relative_form_bound
#print axioms necessary_summability

end ADM.Quantum.TorusForm
