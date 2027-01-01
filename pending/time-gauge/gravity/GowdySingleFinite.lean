import GowdySingleLocal

/-! # A fixed finite list of launched harmonics on every compact set away
from equal-area pairs. The list is independent of the required precision. -/
noncomputable section
namespace ADM.Gowdy.Single
open MeasureTheory Weyl Physical Product Filter UV
open scoped InnerProductSpace ComplexConjugate Topology Interval
set_option maxHeartbeats 820000
set_option synthInstance.maxHeartbeats 325000
set_option synthInstance.maxSize 2600
set_option maxRecDepth 3200

open Set

theorem areas_inj : Function.Injective areas := by
  intro z w h
  exact Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h))

def signal (i : ℕ) (r : Pair) (z : Point) : ℝ :=
  readout (Fock.transfer z.1 z.2 i) r

theorem transfer_cont (i : ℕ) :
    Continuous (fun z : Point => (Fock.transfer z.1 z.2 i).a) ∧
    Continuous (fun z : Point => (Fock.transfer z.1 z.2 i).b) ∧
    Continuous (fun z : Point => (Fock.transfer z.1 z.2 i).c) ∧
    Continuous (fun z : Point => (Fock.transfer z.1 z.2 i).d) := by
  simp only [continuous_iff_continuousAt]
  refine ⟨fun z => ?_, fun z => ?_, fun z => ?_, fun z => ?_⟩
  · simpa only [Function.comp_def,trans_areas] using
      (trans_cont i (areas_pos z)).1.comp (areas_cont.continuousAt (x := z))
  · simpa only [Function.comp_def,trans_areas] using
      (trans_cont i (areas_pos z)).2.1.comp (areas_cont.continuousAt (x := z))
  · simpa only [Function.comp_def,trans_areas] using
      (trans_cont i (areas_pos z)).2.2.1.comp (areas_cont.continuousAt (x := z))
  · simpa only [Function.comp_def,trans_areas] using
      (trans_cont i (areas_pos z)).2.2.2.comp (areas_cont.continuousAt (x := z))

theorem signal_cont (i : ℕ) (r : Pair) : Continuous (signal i r) :=
  (continuous_const.mul (transfer_cont i).2.2.2).add (continuous_const.mul (transfer_cont i).2.1)

theorem global_separate {z w : Point} (ha : ∀ i, Same i (areas z) (areas w)) :
    z = w ∨ z.1 = z.2 ∧ w.1 = w.2 := by
  have h : Endpoints.Agrees z.2 z.1 w.2 w.1 := by
    intro i l _
    have h1 := readout_sq (ha i) (0,1)
    have h2 := readout_sq (ha i) (1,-l)
    simp only [trans_areas,Fock.transfer,readout,zero_mul,one_mul,zero_add] at h1 h2
    simp only [Endpoints.response,Endpoints.power,
      scaled_reverse (freq_pos i) z.1.property z.2.property,
      scaled_reverse (freq_pos i) w.1.property w.2.property,
      Step.adj, neg_sq, mul_neg, ← neg_mul, h1,h2]
  rcases (Endpoints.identify z.2.property z.1.property w.2.property w.1.property).mp h with he|he
  · exact Or.inl (Prod.ext (Subtype.ext he.2) (Subtype.ext he.1))
  · exact Or.inr ⟨Subtype.ext he.1.symm,Subtype.ext he.2.symm⟩

def Separates (S : Finset ℕ) (K : Set Point) : Prop :=
  ∀ z ∈ K, ∀ w ∈ K, (∀ i ∈ S, ∀ r ∈ axes, signal i r z ^ 2 = signal i r w ^ 2) → z = w

#print axioms global_separate
#print axioms transfer_cont

end ADM.Gowdy.Single
