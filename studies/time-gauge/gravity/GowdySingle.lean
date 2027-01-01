import GowdySingleInference

/-!
# One calibrated readout of both area endpoints

The same site list and detector family work for the exact angular product
and for its normalized finite occupation truncation. Every outcome is a
physical POVM effect. In the reverse direction any consistent family of
readers on an infinite parameter set must launch weakly escaping states.
See GowdySingle.md for the scope of the geometric cost measurement.
-/
noncomputable section
namespace ADM.Gowdy.Single
open MeasureTheory Weyl Physical Product Filter UV Operator
open scoped InnerProductSpace ComplexConjugate Topology Interval
set_option maxHeartbeats 1050000
set_option synthInstance.maxHeartbeats 325000
set_option synthInstance.maxSize 2600
set_option maxRecDepth 3200

open Endpoints.Tomography (UniqueDiagonal)

/-- Exact criterion. At each known launch radius the same preassigned
instrument and table work throughout K and at every target accuracy.
Each harmonic in S is a paired sine and cosine mode of the physical field. -/
theorem single_observation (K : Set Point) :
    (∃ (S : Finset ℕ) (T : ℝ → Reader), 0 ∈ S ∧
      UniformRate K (prepared S) T ∧ UniformRate K (finiteInput S) T ∧
      ∀ r, Nonempty (Supported S (T r).device)) ↔
      IsCompact (closure K) ∧ UniqueDiagonal (closure K) := by
  constructor
  · rintro ⟨S,T,_,h,_⟩
    exact (single_iff K).mp ⟨S,T,h⟩
  rintro ⟨hc,hu⟩
  obtain ⟨d⟩ := design hc
  have h : UniformRate K (prepared d.sites) (d.reader hc) := by
    intro δ hd
    obtain ⟨C,hC,hb⟩ := d.uniform_rate hc hu hd
    exact ⟨C,hC,fun r hr z hz => hb r hr z (subset_closure hz)⟩
  exact ⟨d.sites,d.reader hc,d.first,h,h.truncate,fun r => ⟨d.reader_support hc r⟩⟩

/-- Allowing arbitrary physical inputs and finite instrument families
cannot extend the domain beyond that of the finite construction. -/
theorem arbitrary_iff (K : Set Point) :
    (∃ (x : ℝ → fixed) (T : ℝ → Reader), Resolves atTop K x T) ↔ FiniteShot K := by
  constructor
  · rintro ⟨x,T,h⟩
    exact ((readable_iff _).mp h.readable).finite
  intro h
  obtain ⟨S,T,hs⟩ := h.resolves
  exact ⟨_,_,hs⟩

/-- One fixed finite list of harmonics and the same physical preparation
and reader achieve all identifiable reports on any compact K. The inverse
implication even allows arbitrary finite continuous detector laws. -/
theorem universal {K : Set Point} (hc : IsCompact K) :
    ∃ (S : Finset ℕ) (T : ℝ → Reader), 0 ∈ S ∧
      (∀ r, Nonempty (Supported S (T r).device)) ∧
      Reports K (finiteInput S) T elapsed ∧
      Reports K (finiteInput S) T (idealGamma S) ∧
      (∀ δ : ℝ, 0 < δ → ∃ B : ℝ, 0 < B ∧ ∀ r : ℝ, 1 ≤ r →
        ∀ z ∈ K, spectralRisk S z r δ ≤ B / r) ∧
      (∀ η : ℝ, 0 < η → UniformRate {z ∈ K | η ≤ |elapsed z|} (finiteInput S) T) ∧
      ∀ (Y : Type*) [MetricSpace Y] (f : Point → Y),
        (Learns K f ↔ Identifiable K f) ∧ (Identifiable K f ↔ Reports K (finiteInput S) T f) := by
  obtain ⟨S,T,hS,hT,_,h,hD⟩ := all_compact hc
  refine ⟨S,T,hS,hD,h.elapsed_rate hT hc,
    h.reports hT hc (normalized_cost K S),fun _ hd => spectral_rate S hc hd,
    fun _ hη => h.away hη,?_⟩
  intro Y _ f
  have h₁ : Identifiable K f → Reports K (finiteInput S) T f := h.reports hT hc
  have h₂ : Reports K (finiteInput S) T f → Learns K f :=
    fun hR => hR.learns (fun _ hr => finiteInput_unit S hr)
  exact ⟨⟨Learns.identifiable,h₂ ∘ h₁⟩,⟨h₁,Learns.identifiable ∘ h₂⟩⟩

#print axioms universal
#print axioms single_observation
#print axioms arbitrary_iff

end ADM.Gowdy.Single
