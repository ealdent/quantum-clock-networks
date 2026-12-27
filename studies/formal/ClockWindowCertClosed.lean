import Formal.ClockWindowCertLower

/-!
Allow zero weights and repeated times for compactness. For each
fixed number of nodes the possible bounded radii form a compact
projection. Strict positivity will be recovered by compression.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.WindowCert
open Readout Resonance Register Offset Apparatus Grouped

open FiniteDial Real
variable {A G I : Type} [Fintype A]
variable {E : I → ℝ} {a L H r : ℝ} {ω : G → ℝ}

abbrev Plan (n : ℕ) := ℝ × (Fin n → ℝ) × (Fin n → ℝ)

def box (U : ℝ) (n : ℕ) : Set (Plan n) :=
  Set.Icc 0 U ×ˢ stdSimplex ℝ (Fin n) ×ˢ {t | ∀ i, t i ∈ Set.Icc 0 U}

def legal (ω : G → ℝ) (n : ℕ) : Set (Plan n) :=
  {x | ∀ i, x.2.2 i ≤ x.1} ∩ {x | ∑ i, x.2.1 i • curve ω (x.2.2 i) = 0}

def spans (ω : G → ℝ) (U : ℝ) (n : ℕ) :=
  Prod.fst '' (box U n ∩ legal ω n)

theorem continuous_curve (ω : G → ℝ) : Continuous (curve ω) := by
  apply continuous_pi
  intro g
  unfold curve
  fun_prop

theorem compact (ω : G → ℝ) (U : ℝ) (n : ℕ) : IsCompact (spans ω U n) := by
  have b : IsCompact (box U n) :=
    isCompact_Icc.prod ((isCompact_stdSimplex _).prod
      (isCompact_pi_infinite (fun _ => isCompact_Icc)))
  have q : IsClosed (legal ω n) := by
    apply IsClosed.inter
    · rw [Set.setOf_forall]
      exact isClosed_iInter fun i => isClosed_le (by fun_prop) (by fun_prop)
    · apply isClosed_eq _ continuous_const
      apply continuous_finset_sum
      intro j _
      exact Continuous.smul (by fun_prop) ((continuous_curve ω).comp (by fun_prop))
  exact (b.inter_right q).image continuous_fst

theorem sufficient_plan {U : ℝ} {n : ℕ} (h : r ∈ spans ω U n) :
    r ∈ Set.Icc 0 U ∧ feasible ω r := by
  obtain ⟨⟨r,p,t⟩,⟨⟨b,q,g⟩,⟨d,v⟩⟩,rfl⟩ := h
  refine ⟨b,?_⟩
  change ∑ i, p i • curve ω (t i) = 0 at v
  change 0 ∈ convexHull ℝ (curve ω '' Set.Icc 0 r)
  rw [← v]
  exact (convex_convexHull ℝ _).sum_mem (fun i _ => q.1 i) q.2
    fun i _ => subset_convexHull ℝ _ ⟨t i,⟨(g i).1,d i⟩,rfl⟩

end ClockNetwork.WindowCert
