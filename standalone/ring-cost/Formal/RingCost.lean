import Formal.RingAssemble
import Formal.RingUncovered

/-!
The cost lower bound for ungrouped physical trials. Take a single
strict gap over every preassignment below the threshold, independently
of the protocol, branching alphabet, or horizon. Convex mixtures and
limits of scalar scores retain that gap.
-/
noncomputable section
namespace RingCost
open RingStation RingGraph RingObservation RingAffine RingGap RingScore
open MeasureTheory

universe u v
variable {E L : Type} [Fintype E] [DecidableEq E] [Nonempty E] [Fintype L] [DecidableEq L]
    (R : RingHaar.Ring E)

def threshold (n : ℕ) := (n+1)/2

theorem ceiling (n : ℕ) : n ≤ 2 * threshold n ∧ 2 * threshold n < n+2 := by
  unfold threshold
  omega

def fixed (X : Links E L) : Set ℝ :=
  {x | ∃ (V : Type u) (T : History V) (H : V → States E (Input L)) (s : V → ℝ) (o : V),
    Trial (basis R X) R T H s o ∧ x = s o}

def atMost (k : ℕ) : Set ℝ :=
  {x | ∃ n ≤ k, ∃ X : Links E (Fin n), x ∈ fixed.{u} R X}

/-- Preassignment, independent finite shared randomness, and arbitrary
    score limits. A limit need not itself be realized by a protocol. -/
def scores (k : ℕ) := closure (convexHull ℝ (atMost.{u} R k))

theorem fixed_gap (many : 4 ≤ Fintype.card E) (X : Links E L)
    (low : Fintype.card L < threshold (Fintype.card E)) :
    ∃ δ : ℝ, 0 < δ ∧ fixed.{u} R X ⊆ Set.Iic (optimum (Fintype.card E) - δ) := by
  by_cases cover : ∃ C, Covers R C ∧ Connected X C
  · obtain ⟨C,c,d⟩ := cover
    obtain ⟨δ,p,b⟩ := RingAssemble.covered_gap.{u} many c d low
    refine ⟨δ,p,?_⟩
    rintro x ⟨_,_,_,_,_,h,rfl⟩
    exact b h
  · obtain ⟨δ,p,b⟩ := RingUncovered.uncovered_gap.{u} many cover
    refine ⟨δ,p,?_⟩
    rintro x ⟨_,_,_,_,_,h,rfl⟩
    exact b h

abbrev Alloc (E : Type) [Fintype E] :=
  Σ n : Fin (threshold (Fintype.card E)), Links E (Fin n.val)

theorem uniform (many : 4 ≤ Fintype.card E) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ k < threshold (Fintype.card E),
      scores.{u} R k ⊆ Set.Iic (optimum (Fintype.card E) - δ) := by
  have all (X : Alloc E) :
      ∃ δ : ℝ, 0 < δ ∧ fixed.{u} R X.2 ⊆ Set.Iic (optimum (Fintype.card E) - δ) :=
    fixed_gap.{u} R many X.2 (by rw [Fintype.card_fin]; exact X.1.isLt)
  choose gap pos bound using all
  have ne : (Finset.univ : Finset (Alloc E)).Nonempty :=
    ⟨⟨⟨0,by unfold threshold; omega⟩,fun i => Fin.elim0 i⟩,Finset.mem_univ _⟩
  obtain ⟨X,_,min⟩ := Finset.univ.exists_min_image gap ne
  refine ⟨gap X,pos X,?_⟩
  intro k hk
  apply closure_minimal _ isClosed_Iic
  apply convexHull_min _ (convex_Iic _)
  rintro x ⟨n,hn,Y,ok⟩
  let A : Alloc E := ⟨⟨n,hn.trans_lt hk⟩,Y⟩
  exact (bound A ok : x ≤ _).trans (sub_le_sub_left (min A (Finset.mem_univ _)) _)

theorem lower (many : 4 ≤ Fintype.card E) {k : ℕ}
    (attain : optimum (Fintype.card E) ∈ scores.{u} R k) :
    threshold (Fintype.card E) ≤ k := by
  obtain ⟨δ,p,b⟩ := uniform.{u} R many
  by_contra! low
  exact (sub_lt_self _ p).not_ge (b k low attain)

omit [Nonempty E] in
theorem member {n k : ℕ} (hn : n ≤ k) {X : Links E (Fin n)} {x : ℝ}
    (h : x ∈ fixed.{u} R X) : x ∈ scores.{u} R k :=
  subset_closure (subset_convexHull ℝ _ (show x ∈ atMost.{u} R k from ⟨n,hn,X,h⟩))

theorem no_limit (many : 4 ≤ Fintype.card E)
    (k : ℕ → ℕ) (low : ∀ i, k i < threshold (Fintype.card E))
    (s : ℕ → ℝ) (h : ∀ i, s i ∈ scores.{u} R (k i)) :
    ¬ Filter.Tendsto s Filter.atTop (nhds (optimum (Fintype.card E))) := by
  obtain ⟨δ,p,b⟩ := uniform.{u} R many
  intro tends
  exact (sub_lt_self _ p).not_ge (isClosed_Iic.mem_of_tendsto tends
    (Filter.Eventually.of_forall (fun i => b _ (low i) (h i))))

/-- Arbitrary independent randomization over assignments and strategies,
    provided the scalar payoff is integrable. -/
theorem randomized_gap (many : 4 ≤ Fintype.card E) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {Ω : Type v} [MeasurableSpace Ω] (μ : Measure Ω)
      [IsProbabilityMeasure μ] (s : Ω → ℝ), Integrable s μ →
      (∀ᵐ i ∂μ, ∃ k < threshold (Fintype.card E), s i ∈ scores.{u} R k) →
      (∫ i, s i ∂μ) ≤ optimum (Fintype.card E) - δ := by
  obtain ⟨δ,p,b⟩ := uniform.{u} R many
  refine ⟨δ,p,?_⟩
  intro Ω _ μ _ s ok h
  have d := integral_mono_ae ok (integrable_const (optimum (Fintype.card E) - δ))
    (h.mono (fun _ z => by obtain ⟨k,l,y⟩ := z; exact b k l y))
  simpa using d

theorem four (n : Fintype.card E = 4) {k : ℕ}
    (attain : optimum (Fintype.card E) ∈ scores.{u} R k) : 2 ≤ k := by
  simpa [threshold,n] using lower.{u} R (by omega) attain

theorem five (n : Fintype.card E = 5) {k : ℕ}
    (attain : optimum (Fintype.card E) ∈ scores.{u} R k) : 3 ≤ k := by
  simpa [threshold,n] using lower.{u} R (by omega) attain

end RingCost
