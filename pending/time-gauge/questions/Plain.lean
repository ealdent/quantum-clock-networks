import Ripples
import Soft
import Tally
import Mathlib.Analysis.Convex.PathConnected

/- A free quantum field in the flat space `X` with any number of dimensions, such as our own three. Here all that is asked of the smooth functions and the smooth moments is proven. What is left are the textbook facts about the waves of the field and its vacuum. -/
namespace Plain
open Set Filter Topology MeasureTheory Layers Drawn Ripples
open scoped ContDiff

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]

/-- The smooth functions on the space. -/
def All (X : Type*) [NormedAddCommGroup X] [InnerProductSpace ℝ X] : Set (X → ℝ) := {f | ContDiff ℝ ∞ f}

theorem smooth : Smooth (All X) where
  cont := fun f (h : ContDiff ℝ ∞ f) => h.continuous
  mul := fun f (h : ContDiff ℝ ∞ f) g (k : ContDiff ℝ ∞ g) => h.mul k
  root := fun f (h : ContDiff ℝ ∞ f) pos => (h.inv fun x => (pos x).ne').sqrt fun x => (inv_pos.mpr (pos x)).ne'
  bump := fun p O hO => by
    obtain ⟨u, C, su, cC, hC, uo, one⟩ := Bump.exists_bump p hO
    exact ⟨u, su ⊤, C, cC, hC, uo, one⟩

variable [MeasurableSpace X] [BorelSpace X] {I : Set ℝ} {o : ℝ} {m : Measure X} [IsFiniteMeasureOnCompacts m] [m.IsOpenPosMeasure] {K Q : Type*} [AddCommGroup K] [Module ℝ K] [AddCommGroup Q] [Module ℝ Q]
  {see see' see'' : K → ℝ × X → ℝ} {σ μ : K →ₗ[ℝ] K →ₗ[ℝ] ℝ} {ask : Moment I o (All X) → Q ≃ₗ[ℝ] K} {push : Test (All X) → Q} {lapse : Moment I o (All X) → X → ℝ}
  {J : Type*} [NormedAddCommGroup J] [InnerProductSpace ℂ J] {W : K → J ≃ₗᵢ[ℂ] J} {Ω : J} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- **The bare questions about a free quantum field have one account only: the flat spacetime with its light**, with any number of dimensions. For the whole line `I` this is the spacetime of special relativity. For a stretch `I` it is a universe that expands evenly, with a beginning or an end, if time is measured by how far light gets. -/
theorem only [Nontrivial J] (l : Waves I m see see' see'' σ ask push lapse) (oI : IsOpen I) (cI : I.OrdConnected) (ho : o ∈ I) (w : Kicks.Weyl W σ) (e : Vacuum.Rest W μ Ω)
    (way : ∀ T U : Moment I o (All X), (∀ x, T.1.1 x ≤ U.1.1 x) → ∃ c : ℝ → Moment I o (All X), c 0 = T ∧ c 1 = U ∧ ∀ s, ∃ v v' : K → V, Vacuum.Carries v v' σ μ (fun q t => ask (c t) q) s)
    {M : Type*} [TopologicalSpace M] [PartialOrder M] [T2Space M] {P : Moment I o (All X) → Set M} (a : Account (field W ask) P) (n : Nudges P) :
    ∃ θ : Even.Event I X ≃ₜ M, (∀ p q, p ≤ q ↔ θ p ≤ θ q) ∧ ∀ T p, p ∈ Even.upto T.1 ↔ θ p ∈ P T :=
  Ripples.only smooth (Soft.fine oI ho) l oI cI ho w e way a n

/-- **The bare questions also fix how long it takes.** Now let the field have a mass `M`, and let `a (t, x)` say how much time passes at an event. So the universe may grow or shrink, and at different rates from place to place. Take any other account by a universe with the light of flat space, with its own moments `T'`, mass `M'` and lengths of time `a'`. The questions `push χ` ask for the value of the field in it, too, with the weight `χ` on the places. Then between any two occasions a clock at rest that is driven by the mass ticks equally often in both accounts, at every place. -/
theorem lasts [Nontrivial J] [Nontrivial X] (l : Waves I m see see' see'' σ ask push lapse) (oI : IsOpen I) (cI : I.OrdConnected) (ho : o ∈ I) (w : Kicks.Weyl W σ) (e : Vacuum.Rest W μ Ω)
    (way : ∀ T U : Moment I o (All X), (∀ x, T.1.1 x ≤ U.1.1 x) → ∃ c : ℝ → Moment I o (All X), c 0 = T ∧ c 1 = U ∧ ∀ s, ∃ v v' : K → V, Vacuum.Carries v v' σ μ (fun q t => ask (c t) q) s)
    {M : ℝ} {a : ℝ × X → ℝ} (sw : Tally.Swings I see M a)
    {I' : Set ℝ} {o' : ℝ} (oI' : IsOpen I') (cI' : I'.OrdConnected) (ho' : o' ∈ I') {T' : Moment I o (All X) → Even.Cut I' o' X} (acc : Account (field W ask) fun T => Even.upto (T' T)) (f : Even.Fine T')
    {see₂ : K → ℝ × X → ℝ} (along : ∀ h T, Continuous fun x => see₂ h ((T' T).1 x, x)) (pair : ∀ T χ h, σ (ask T (push χ)) h = ∫ x, see₂ h ((T' T).1 x, x) * χ.1 x ∂m)
    (tells : ∀ x, ∀ t ∈ I', ∀ s ∈ I', (∀ h, see₂ h (t, x) = see₂ h (s, x)) → t = s) {M' : ℝ} {a' : ℝ × X → ℝ} (sw' : Tally.Swings I' see₂ M' a')
    (T U : Moment I o (All X)) (x : X) :
    ∫ t in T.1.1 x..U.1.1 x, M * a (t, x) = ∫ t in (T' T).1 x..(T' U).1 x, M' * a' (t, x) := by
  have first := Ripples.account smooth (Soft.fine oI ho) l oI cI ho w e way
  have : PreconnectedSpace X := ⟨(convex_univ (𝕜 := ℝ)).isPreconnected⟩
  have far : ∃ ρ > 0, ∀ (x : X) (d : ℝ), 0 < d → d < ρ → ∃ y, dist x y = d := ⟨1, one_pos, fun x d hd _ => by
    obtain ⟨v, hv⟩ := exists_norm_eq X hd.le
    exact ⟨x + v, by rw [dist_eq_norm, sub_add_cancel_left, norm_neg, hv]⟩⟩
  exact Tally.ticks far (T := fun T : Moment I o (All X) => T.1) oI cI ho oI' cI' ho'
    { same := fun h T => alike smooth (l.along h T).1 (along h T) fun χ => (l.pair T χ h).symm.trans (pair T χ h)
      tells := fun x t ht s hs h => apart l x ht hs h
      tells' := tells
      order := fun T U => Even.nowhere.symm.trans (((first.order T U).symm.trans (acc.order T U)).trans Even.nowhere)
      fine := Soft.fine oI ho
      fine' := f
      two := fun x t ht s hs h => Soft.two cI ho x ht hs h } sw sw' T U x

#print axioms smooth
#print axioms only
#print axioms lasts
end Plain
