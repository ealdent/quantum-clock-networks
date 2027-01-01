import GowdyVolumeGramIntegrated

/-! # Finite positive-type constraints involving two different times

For distinct offsets, the divided differences are exactly the integrated
current. On the diagonal use the common energy bound, which only adds
a nonnegative diagonal matrix. This version needs no derivatives and
is closed under pointwise limits.
-/
noncomputable section
namespace ADM.Gowdy.VolumeGram
open History Filter MeasureTheory Set VolumeProp VolumeGraph VolumeSharp
open scoped Topology InnerProductSpace ComplexConjugate
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3200
set_option maxRecDepth 3200

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {N : ℕ} [NeZero N] (A : Lattice N E) (v : fixed A)
variable {s h t u k l D : ℝ}


def divided (L a b : ℝ) (G : ℝ → ℝ → ℝ → ℂ) (p q : ℝ) : ℂ :=
  if p = q then (L * (b-a) : ℝ) else
    (G b p q - G a p q) / (Complex.I * ((q-p : ℝ) : ℂ))

def form (F : Finset ℝ) (w : ℝ → ℂ) (G : ℝ → ℝ → ℂ) : ℝ :=
  (∑ p ∈ F, ∑ q ∈ F, conj (w p) * w q * G p q).re

theorem divided_positive {a b c : ℝ} (hh : 0 ≤ h) (hab : a ≤ b) (hb : b ≤ h)
    (hD : 0 ≤ D) (hs : 0 < s) (hn : ‖v‖ = 1)
    (hi : (⟪v,(physical A).C 0 v⟫_ℂ).re ≤ D*s^2) (F : Finset ℝ)
    (hp : ∀ p ∈ F, s ≤ c+p) (w : ℝ → ℂ) :
    0 ≤ form F w (divided (ceiling D h) a b (fun t p q => K A v t (c+p) (c+q))) := by
  refine (integrated_positive A v hab F (fun p => c+p) w).trans ?_
  unfold form
  simp only [Complex.re_sum]
  refine Finset.sum_le_sum fun p hp' => Finset.sum_le_sum fun q hq' => ?_
  by_cases he : p = q
  · subst q
    have hu := integrated_bound A v hh hb (hab.trans hb) hD hs (hp p hp') (hp p hp') hn hi
    rw [abs_of_nonneg (sub_nonneg.mpr hab)] at hu
    rw [divided,if_pos rfl,mul_comm (conj (w p)) (w p),Complex.mul_conj,
      Complex.re_ofReal_mul,Complex.re_ofReal_mul,Complex.ofReal_re]
    exact mul_le_mul_of_nonneg_left ((Complex.re_le_norm _).trans hu) (Complex.normSq_nonneg _)
  · have hne : c+p ≠ c+q := fun h => he (add_left_cancel h)
    rw [divided,if_neg he,integrated_eq A v a b (hs.trans_le (hp p hp')).ne'
      (hs.trans_le (hp q hq')).ne' hne,add_sub_add_left_eq_sub]

theorem divided_closed {ι : Type*} {f : Filter ι} [f.NeBot]
    {G : ι → ℝ → ℝ → ℝ → ℂ} {g : ℝ → ℝ → ℝ → ℂ}
    {L a b : ℝ} {F : Finset ℝ} {w : ℝ → ℂ}
    (ha : ∀ p ∈ F, ∀ q ∈ F, Tendsto (fun i => G i a p q) f (𝓝 (g a p q)))
    (hb : ∀ p ∈ F, ∀ q ∈ F, Tendsto (fun i => G i b p q) f (𝓝 (g b p q)))
    (hp : ∀ᶠ i in f, 0 ≤ form F w (divided L a b (G i))) :
    0 ≤ form F w (divided L a b g) := by
  have he (p) (h₁ : p ∈ F) (q) (h₂ : q ∈ F) :
      Tendsto (fun i => divided L a b (G i) p q) f (𝓝 (divided L a b g p q)) := by
    by_cases hn : p = q
    · simp only [divided,if_pos hn]
      exact tendsto_const_nhds
    · simp only [divided,if_neg hn]
      exact ((hb p h₁ q h₂).sub (ha p h₁ q h₂)).div_const _
  have hsum := tendsto_finset_sum F fun p h₁ => tendsto_finset_sum F fun q h₂ =>
    (he p h₁ q h₂).const_mul (conj (w p) * w q)
  exact ge_of_tendsto ((Complex.continuous_re.tendsto _).comp hsum) hp


#print axioms divided
#print axioms form
#print axioms divided_positive
#print axioms divided_closed
end ADM.Gowdy.VolumeGram
