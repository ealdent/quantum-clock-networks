import TorusCanonicalSurfaceBase

/-! # A finite formula for the programmed TT transitions -/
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

open scoped Classical
open ADM.Slice.WaveSharp (Momentum)
open ADM.Slice.WaveSharp.Particles (amp)
open Fock (incl embed slots WaveMode)
open Fock.Convention (convert V VCore packet packet_sum packet_zero)
open Fock.Bounded (project project_entry)
open AntiWick (basis basis_left)

theorem turn_clip (n : ℕ) (x : Fock.Space) :
    VCore (project n x) = project n (V x) := by
  apply embed.injective
  apply incl.injective
  apply lp.ext
  funext μ
  rw [Fock.Convention.VCore_embed,Fock.Convention.V_coeff,project_entry,project_entry,
    Fock.Convention.V_coeff]
  split <;> simp

/-- Signed waves acquire the existing quarter-turn convention, before evaluating
the matrix on the selected occupation list. Both number projections survive. -/
theorem Source.chart_field (q : Source) (n : ℕ) :
    convert (q.field n) = Fock.Bounded.B n (packet q.array)
      (packet_sum q.sum) (packet_zero q.zero) := by
  apply ContinuousLinearMap.ext
  intro x
  rw [Fock.Convention.convert_eq,field,Fock.Bounded.B_apply,Fock.Bounded.B_apply,
    ← Fock.Convention.VCore_embed,turn_clip,Fock.Convention.V_field,turn_clip,
    LinearIsometryEquiv.apply_symm_apply]

def cutKet (n : ℕ) (ν σ : Fock.Occ) : ℂ :=
  if σ.card ≤ n then if σ = ν then 1 else 0 else 0

theorem cutKet_eq (n : ℕ) (ν : Multiset WaveMode) (σ : Fock.Occ) :
    incl (embed (project n (waveBasis ν))) σ = cutKet n (slots ν) σ := by
  rw [project_entry,waveBasis_apply,Fock.tower_basis,← basis_left,
    orthonormal_iff_ite.mp (basis Momentum).orthonormal]
  rfl

/-- Explicit creation and annihilation weights. k is just an enumerator for a
signed physical direction and polarization, via Fock.code.symm. -/
def entryTerm (A : Fock.Mode → ℂ) (n : ℕ) (μ ν : Fock.Occ) (k : Momentum) : ℂ :=
  A (Fock.code.symm k) * (amp (μ.count k) * cutKet n ν (μ.erase k)) +
  conj (A (Fock.code.symm k)) * (amp (μ.count k + 1) * cutKet n ν (k ::ₘ μ))

theorem entryTerm_zero (A : Fock.Mode → ℂ) (n : ℕ) (μ ν : Fock.Occ) {k : Momentum}
    (hk : k ∉ μ.toFinset ∪ ν.toFinset) : entryTerm A n μ ν k = 0 := by
  simp only [Finset.mem_union,Multiset.mem_toFinset,not_or] at hk
  have hn : k ::ₘ μ ≠ ν := by
    intro h
    exact hk.2 (h ▸ Multiset.mem_cons_self k μ)
  simp [entryTerm,Multiset.count_eq_zero_of_notMem hk.1,cutKet,hn]

/-- The response of the graph source on a given pair of selected occupations.
There is no infinite sum over physical modes. -/
def entry (A : Fock.Mode → ℂ) (n : ℕ) (μ ν : Multiset WaveMode) : ℂ :=
  if (slots μ).card ≤ n then
    ∑ k ∈ (slots μ).toFinset ∪ (slots ν).toFinset, entryTerm (packet A) n (slots μ) (slots ν) k
  else 0

#print axioms turn_clip
#print axioms Source.chart_field
#print axioms cutKet_eq
#print axioms entryTerm_zero
end ADM.Quantum.Osgood.Quadratic.Canonical.Surface
