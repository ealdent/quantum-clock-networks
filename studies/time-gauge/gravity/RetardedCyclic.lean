import RetardedLaw
import HalfLapseBoundary

/-! # The finite contradiction lives on the generated cyclic subspace

Seed, a single half-lapse and six scalar insertions suffice. No closure
under products of arbitrary test waves is needed for the measure result.
On test algebras there is also an algebraic square-positivity statement.
-/
noncomputable section
namespace ADM.Quantum.Retarded
open TorusSpace Wheeler HJ Conformal
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1200000

open MeasureTheory Weight

def Used (s a f : R) : Prop :=
   f = a*s ∨ f = a*1 ∨ f = a*a*s ∨ f = 1 ∨ f = s ∨ f = a*a*1

structure Stable (W : Submodule ℂ Wave) (u : Interaction) (Λ : ℝ) (s a : R) : Prop where
  start : seed ∈ W
  normal : ∀ p ∈ W, Half.halfH u Λ s p ∈ W
  insert : ∀ f, Used s a f → ∀ p ∈ W, mult (probe f) p ∈ W

variable {W : Submodule ℂ Wave} {u : Interaction} {Λ : ℝ} {s a : R}

theorem Stable.center_mem (h : Stable W u Λ s a) (e : ℂ) : center u Λ s e ∈ W :=
  W.sub_mem (h.normal _ h.start) (W.smul_mem _ h.start)

theorem Stable.pair_mem (h : Stable W u Λ s a) {f k : R} (hf : Used s a f)
    (hk : Used s a k) : insertPair u Λ s f k ∈ W := by
  apply h.insert _ hk
  rw [response,LinearMap.neg_apply,br_apply]
  exact W.neg_mem (W.sub_mem (h.normal _ (h.insert _ hf _ (h.normal _ h.start)))
    (h.insert _ hf _ (h.normal _ (h.normal _ h.start))))

theorem Stable.trial_mem (h : Stable W u Λ s a) : trial u Λ s a ∈ W := by
  have h₁ := h.pair_mem (f := a*s) (k := a*1) (.inl rfl) (.inr (.inl rfl))
  have h₂ := h.pair_mem (f := a*a*s) (k := 1) (.inr (.inr (.inl rfl)))
    (.inr (.inr (.inr (.inl rfl))))
  have h₃ := h.pair_mem (f := s) (k := a*a*1) (.inr (.inr (.inr (.inr (.inl rfl)))))
    (.inr (.inr (.inr (.inr (.inr rfl)))))
  exact W.sub_mem (W.sub_mem (W.add_mem h₁ h₁) h₂) h₃

/-- Even the real residual on every test cannot have zero mean. -/
theorem cyclic_no_law {Ω : Type*} [MeasurableSpace Ω] {s : R} (hs : s ≠ 0) :
    ∃ a, (a = sn 0 ∨ a = cs 0) ∧
      ∀ (W : Submodule ℂ Wave) (u : Interaction) (Λ : ℝ) (e : ℂ)
        (μ : Measure Ω) [NeZero μ] (σ : Ω → Q), Stable W u Λ s a →
        (∀ p ∈ W, MeanZero μ σ (residual u Λ s e p)) → False := by
  obtain ⟨a,ha,h⟩ := two_tests (Ω := Ω) hs
  exact ⟨a,ha,fun _ u Λ e μ _ σ w m =>
    h u Λ e μ σ (m _ (w.center_mem e)) (m _ w.trial_mem)⟩

/-- Purely algebraic square positivity forces the detector to be null,
even if the functional has no configuration measure. -/
theorem square_null {G : L → Prop} {ℓ : ↥(domain G) →ₗ[ℂ] ℂ} {e : ℂ}
    (hm : ∀ f, Used s a f → atom (probe f) ∈ domain G)
    (hp : SquarePositive ℓ) (he : Half.EigenEquation ℓ (Half.halfH u Λ s) e) :
    ∃ h : atom (detector s a) ∈ domain G, ℓ ⟨_,h⟩ = 0 := by
  have hs : Stable (domain G) u Λ s a := by
    refine ⟨seed_mem G,fun p h => (he ⟨p,h⟩).choose,?_⟩
    intro f hf p h
    rw [← waveMul_atom]
    exact waveMul_mem (hm f hf) h
  obtain ⟨hk,ek⟩ := Half.kinetic_null hp he (Half.halfH_base u Λ s)
    (Half.halfK_seed _) (Half.halfK_atom _ _) _ hs.trial_mem
  have hdet : atom (detector s a) ∈ domain G := by
    simpa only [kinetic_trial,neg_neg] using (domain G).neg_mem hk
  refine ⟨hdet,?_⟩
  have eq : (⟨_,hk⟩ : domain G) = (-1:ℂ) • (⟨_,hdet⟩ : domain G) := by
    apply Subtype.ext
    change Half.halfK s (trial u Λ s a) = (-1:ℂ) • atom (detector s a)
    rw [kinetic_trial]
    apply Subtype.ext
    funext z
    change -(atom (detector s a)).val z = (-1:ℂ) * (atom (detector s a)).val z
    ring
  rw [eq,map_smul,smul_eq_mul,neg_one_mul,neg_eq_zero] at ek
  exact ek

#print axioms Stable.center_mem
#print axioms Stable.trial_mem
#print axioms cyclic_no_law
#print axioms square_null
end ADM.Quantum.Retarded
