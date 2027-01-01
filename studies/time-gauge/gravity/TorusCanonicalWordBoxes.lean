import TorusCanonicalWordUniform
/-! # One common number schedule for every bounded Fourier box -/

noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical.Surface.Coherent
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate Real
open AntiWick.Infinite (neutral End)
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window)
open TorusSpace (R)
open ADM.Slice.Tidal
open ADM.Slice.GraphFlux (Spacelike Data Index probeFactor)
open ADM.Slice.GraphFlux.ProperNormal.Horizon
open ADM.Slice.Pointer (Ports Gate)
open ADM.Slice.Block (join)
open Fock.Lift (Reserve)
open Pair.Sample (IsPOVM ev)
set_option synthInstance.maxHeartbeats 330000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 1000000
set_option maxRecDepth 3900
variable {E : Fock.Lift.Scheme} {s c a : ℝ} {u : Atlas s c}
  {ρ : TorusQuantum.Width} {w : Window u a} {J : Reserve E} {D : Layout J}
  {K : Set Fock.Space} {ε C h : ℝ} {P : Apparatus ρ w D}
  {N : ℝ → ℕ} {n m : ℕ} {b : Trial} {α : ℝ} {β : ScaleTT.Frame}
  {l v : Word}


def InBox (m : ℕ) (q : Source) : Prop := ∃ z : Box m, array z = q.array

theorem inBox_mono {q : Source} (hq : InBox m q) (hm : m ≤ n) : InBox n q := by
  obtain ⟨z,hz⟩ := hq
  refine ⟨fun k => ⟨array z k,?_⟩,hz⟩
  rw [_root_.Metric.mem_closedBall,dist_zero_right]
  exact (box_bound z k).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm) (decay_nonneg _))

theorem ideal_of_array {z : Box m} {q : Source} (hz : array z = q.array) (r : ℝ) :
    boxIdeal z r = q.ideal r := by
  change Fock.Pulse.U (array z) (box_sum z) (box_zero z) r = Fock.Pulse.U q.array q.sum q.zero r
  congr

def Uniform (P : Apparatus ρ w D) (N : ℝ → ℕ) : Prop :=
  ∀ m : ℕ, ∀ C : ℝ, ∀ K : Set Fock.Space, ∀ ε : ℝ, IsCompact K → 0 < ε →
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ β : ScaleTT.Frame, Pair.Matched s β →
      ∀ t : Reading a, ∀ x ∈ K, ∀ q : Source, InBox m q →
        ∀ l : ℝ, |l| ≤ C → pulseGap P q (N h) h β t l x < ε

theorem Uniform.fires (hU : Uniform P N) (q : Source) : Fires P N q := by
  obtain ⟨m,hm⟩ := (exhausted q).exists
  intro C K ε hK he
  filter_upwards [hU m C K ε hK he] with h hh β ha t x hx
  exact hh β ha t x hx q hm

theorem Uniform.calibrated (hU : Uniform P N) (b : Trial) : Calibrated P N b :=
  ⟨hU.fires _,hU.fires _⟩

theorem uniform_sources (P : Apparatus ρ w D) :
    ∃ N : ℝ → ℕ, Tendsto N (𝓝[>] 0) atTop ∧ Uniform P N := by
  classical
  letI := physical_countable
  letI : SecondCountableTopology Fock.Space :=
    (P.initial 0).isometry.isEmbedding.secondCountableTopology
  let I := Source × ℝ × {β : ScaleTT.Frame // Pair.Matched s β} × Reading a
  let ok := fun (n : ℕ) (u : I) =>
    (∃ z : Box n, array z = u.1.array) ∧ |u.2.1| ≤ (n:ℝ)
  let err := fun n h (u : I) x => if ok n u then
    gap P u.1 n h u.2.2.1.val u.2.2.2 u.2.1 x else 0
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
    filter_upwards [gap_box P n n n (isCompact_singleton (x:=x)) he] with h hh u
    unfold err
    split_ifs with ho
    · exact hh _ u.2.2.1.property u.2.2.2 x rfl u.1 ho.1 u.2.1 ho.2
    exact he
  obtain ⟨N,hN,hclose⟩ := chooseScale err hl hp
  refine ⟨N,hN,?_⟩
  intro m C K ε hK he
  have hreal : Tendsto (fun h => (N h:ℝ)) (𝓝[>] (0:ℝ)) atTop :=
    tendsto_natCast_atTop_atTop.comp hN
  filter_upwards [hclose K hK _ (half_pos he),hN.eventually (eventually_ge_atTop m),
    hreal.eventually (eventually_ge_atTop C),hN.eventually (cutoff_box m C hK (half_pos he))]
    with h hh hi hl hf β hm t x hx q hq l hamp
  let u : I := (q,l,⟨β,hm⟩,t)
  have hok : ok (N h) u := ⟨inBox_mono hq hi,hamp.trans hl⟩
  have hg := hh u x hx
  rw [show err (N h) h u x = gap P q (N h) h β t l x from if_pos hok] at hg
  obtain ⟨z,hz⟩ := hq
  have hu := hf x hx z l hamp
  rw [field_of_array hz,ideal_of_array hz] at hu
  exact (pulse_bound P q (N h) h β t l x).trans_lt
    ((add_lt_add hg hu).trans_eq (add_halves _))

#print axioms inBox_mono
#print axioms ideal_of_array
#print axioms Uniform.fires
#print axioms Uniform.calibrated
#print axioms uniform_sources

end ADM.Quantum.Osgood.Quadratic.Canonical.Surface.Coherent
