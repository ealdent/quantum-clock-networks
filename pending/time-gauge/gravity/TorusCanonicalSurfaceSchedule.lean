import TorusCanonicalSurfacePulse

/-! # A common particle cutoff for any countable menu of graph pulses -/
noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical.Surface
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate
open LatticeCharge (Site)
open AntiWick.Infinite (neutral End)
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window)
open TorusSpace (R)
open ADM.Slice (kick kick_unitary kick_norm)
open ADM.Slice.Tidal
open ADM.Slice.GraphFlux (Spacelike Data Index creator creator_sum creator_zero pulse
  pulse_norm inverseAt wave flipIndex probeFactor arm chance)
open Fock.Lift (Reserve)
set_option synthInstance.maxHeartbeats 320000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 1500000
set_option maxRecDepth 3900
variable {E : Fock.Lift.Scheme} {s c a : ℝ} {u : Atlas s c}
  {ρ : TorusQuantum.Width} {w : Window u a} {J : Reserve E} {D : Layout J}
  {K : Set Fock.Space} {ε C : ℝ}

variable (P : Apparatus ρ w D)

/-- Uniform over clock readings and frames. The input can range over an arbitrary
compact set, and the real pulse strength over an arbitrary bounded interval. -/
def Fires (N : ℝ → ℕ) (q : Source) : Prop :=
  ∀ C : ℝ, ∀ {K : Set Fock.Space} {ε : ℝ}, IsCompact K → 0 < ε →
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ β : ScaleTT.Frame, Pair.Matched s β →
      ∀ t : Reading a, ∀ x ∈ K, ∀ l : ℝ, |l| ≤ C → pulseGap P q (N h) h β t l x < ε

theorem schedule {ι : Type} [Countable ι] (q : ι → Source) :
    ∃ N : ℝ → ℕ, Tendsto N (𝓝[>] 0) atTop ∧ ∀ i, Fires P N (q i) := by
  classical
  letI := physical_countable
  letI : SecondCountableTopology Fock.Space :=
    (P.initial 0).isometry.isEmbedding.secondCountableTopology
  obtain ⟨L,hL⟩ := exists_seq_tendsto (atTop : Filter (Finset ι))
  let I := ι × ℝ × {β : ScaleTT.Frame // Pair.Matched s β} × Reading a
  let ok := fun (n : ℕ) (u : I) => u.1 ∈ L n ∧ |u.2.1| ≤ (n:ℝ)
  let err := fun n h (u : I) x => if ok n u then
    gap P (q u.1) n h u.2.2.1.val u.2.2.2 u.2.1 x else 0
  have hl : ∀ n h u x v, err n h u x ≤ err n h u v + 2 * dist x v := by
    intro n h u x v
    unfold err
    by_cases ho : ok n u
    · rw [if_pos ho,if_pos ho]
      exact gap_lip P _ _ _ _ _ _ x v
    rw [if_neg ho,if_neg ho]
    positivity
  have hp : ∀ n x, ∀ ε : ℝ, 0 < ε → ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ u, err n h u x < ε := by
    intro n x ε he
    filter_upwards [(eventually_all_finset (L n)).mpr fun i _ =>
      gap_limit P (q i) n n (isCompact_singleton (x:=x)) he] with h hh u
    unfold err
    split_ifs with ho
    · exact hh u.1 ho.1 _ u.2.2.1.property u.2.2.2 x rfl u.2.1 ho.2
    exact he
  obtain ⟨N,hN,hclose⟩ := chooseScale err hl hp
  refine ⟨N,hN,?_⟩
  intro i C K ε hK he
  have hreal : Tendsto (fun h => (N h:ℝ)) (𝓝[>] (0:ℝ)) atTop :=
    tendsto_natCast_atTop_atTop.comp hN
  filter_upwards [hclose K hK _ (half_pos he),
    (hL.comp hN).eventually (eventually_ge_atTop ({i}:Finset ι)),
    hreal.eventually (eventually_ge_atTop C),hN.eventually ((q i).cutoff C hK (half_pos he))]
    with h hh hi hl hf β hm t x hx l hamp
  let u : I := (i,l,⟨β,hm⟩,t)
  have hok : ok (N h) u := ⟨Finset.singleton_subset_iff.mp hi,hamp.trans hl⟩
  have hg := hh u x hx
  rw [show err (N h) h u x = gap P (q i) (N h) h β t l x from if_pos hok] at hg
  exact (pulse_bound P (q i) (N h) h β t l x).trans_lt
    ((add_lt_add hg (hf x hx l hamp)).trans_eq (add_halves _))

#print axioms schedule
end ADM.Quantum.Osgood.Quadratic.Canonical.Surface
