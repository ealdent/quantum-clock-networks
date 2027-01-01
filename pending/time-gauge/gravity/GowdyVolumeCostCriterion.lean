import GowdyVolumeCostBound

/-! # Exact localization criterion relative to the ground subtraction -/
noncomputable section
namespace ADM.Gowdy.VolumeCost
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open History MeasureTheory Set VolumeFlow VolumeProp VolumeTrace VolumeEscape VolumeSubtract
open VolumeTight
open scoped InnerProductSpace ENNReal
variable {ι : Type*} {E : ι → Type} [∀ i, NormedAddCommGroup (E i)]
  [∀ i, InnerProductSpace ℂ (E i)] [∀ i, CompleteSpace (E i)]
  {u : Filter ι} {A : ∀ i, Model (E i)} {X : ∀ i, Kin (E i)} {a b : ℝ}
  (d e : ∀ i, Cut (A i))

theorem zero_iff (A : ∀ i, Model (E i)) :
    Localized u A X 0 ↔ TightPosition u X := by
  rw [localized_iff]
  simp only [Dynamics.self]

theorem reverse (h : ComparableAction u d e a b) : ComparableAction u d e b a := by
  obtain ⟨M,hM⟩ := h
  refine ⟨M,?_⟩
  filter_upwards [hM] with i hi
  unfold Cut.action at *
  rw [intervalIntegral.integral_symm,intervalIntegral.integral_symm (a := a) (b := b),
    neg_sub_neg,abs_sub_comm]
  exact hi

theorem compare (he : ∀ᶠ i in u, ∀ t, (d i).amount t ≤ (e i).amount t)
    (hn : ∀ᶠ i in u, ‖X i‖ = 1) (hk : ScaleTight u X) (h₀ : TightPosition u X)
    (hb : Localized u (fun i => (d i).model) X b) :
    ComparableAction u d e 0 b := by
  have h := (zero_iff (fun i => (d i).model)).mpr h₀
  rcases le_total 0 b with h' | h'
  · exact bounded d e h' (he.mono fun i hi t _ => hi t) hn hk h.1 hb.2
  · exact reverse d e (bounded d e h' (he.mono fun i hi t _ => hi t) hn hk hb.1 h.2)

variable [∀ i, Nontrivial (E i)]

/-- Exact classification relative to the ground subtraction. Its own
localization at the other slice remains a dynamical question. -/
theorem criterion (b : ℝ) (hn : ∀ᶠ i in u, ‖X i‖ = 1) (hk : ScaleTight u X)
    (h₀ : TightPosition u X) :
    Localized u (fun i => (d i).model) X b ↔
      Localized u (fun i => (optimal (A i)).model) X b ∧
      ComparableAction u d (fun i => optimal (A i)) 0 b := by
  have ht := transfer (X := X) (b := b) d (fun i => optimal (A i)) (hn.mono fun _ h => h.le)
  constructor
  · intro hb
    have h := compare d (fun i => optimal (A i)) (Eventually.of_forall
      (fun i => maximal (A i) (d i))) hn hk h₀ hb
    exact ⟨(ht h).mp hb,h⟩
  · exact fun h => (ht h.2).mpr h.1

#print axioms zero_iff
#print axioms reverse
#print axioms compare
#print axioms criterion

end ADM.Gowdy.VolumeCost
