import GowdyVolumeGramJoint
import GowdyVolumeGramIncrement

/-! # Uniform estimates for reduced quantum kernels

For momenta at least s > 0, an initial energy bound D s² controls all
fibre overlaps through any upper time h, including arbitrarily early
times. The estimate is Lipschitz in time and one-half Hölder in the two
momenta. No bound on the operator norms of the regulators is required.

The Gram identity and the integrated-current identity give finite
positive-type conditions that pass to pointwise limits.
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


theorem positive_closed {ι β : Type*} {f : Filter ι} [f.NeBot]
    {G : ι → β → β → ℂ} {g : β → β → ℂ} {F : Finset β} {w : β → ℂ}
    (ht : ∀ p ∈ F, ∀ q ∈ F, Tendsto (fun i => G i p q) f (𝓝 (g p q)))
    (hp : ∀ᶠ i in f, 0 ≤ (∑ p ∈ F, ∑ q ∈ F, conj (w p) * w q * G i p q).re) :
    0 ≤ (∑ p ∈ F, ∑ q ∈ F, conj (w p) * w q * g p q).re := by
  have hsum := tendsto_finset_sum F fun p h₁ => tendsto_finset_sum F fun q h₂ =>
    (ht p h₁ q h₂).const_mul (conj (w p) * w q)
  exact ge_of_tendsto ((Complex.continuous_re.tendsto _).comp hsum) hp

theorem offset_time (hh : 0 ≤ h) (ht : t ≤ h) (hu : u ≤ h)
    (hD : 0 ≤ D) (hs : 0 < s) (hk : 0 ≤ k) (hl : 0 ≤ l) (hn : ‖v‖ = 1)
    (hi : (⟪v,(physical A).C 0 v⟫_ℂ).re ≤ D*s^2) :
    ‖K A v t (s+k) (s+l) - K A v u (s+k) (s+l)‖ ≤ ceiling D h * |k-l| * |t-u| := by
  simpa only [add_sub_add_left_eq_sub] using time_bound A v hh ht hu hD hs
    (le_add_of_nonneg_right hk) (le_add_of_nonneg_right hl) hn hi

theorem offset_positive {a b : ℝ} (hh : 0 ≤ h) (hab : a ≤ b) (hb : b ≤ h)
    (hD : 0 ≤ D) (hs : 0 < s) (hn : ‖v‖ = 1)
    (hi : (⟪v,(physical A).C 0 v⟫_ℂ).re ≤ D*s^2) (F : Finset ℝ)
    (hp : ∀ p ∈ F, 0 ≤ p) (w : ℝ → ℂ) :
    0 ≤ form F w (divided (ceiling D h) a b (fun t p q => K A v t (s+p) (s+q))) :=
  divided_positive A v hh hab hb hD hs hn hi F
    (fun p h => le_add_of_nonneg_right (hp p h)) w


#print axioms positive_closed
#print axioms offset_time
#print axioms offset_positive
end ADM.Gowdy.VolumeGram
