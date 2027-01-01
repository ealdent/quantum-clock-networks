import TorusCanonicalSurfaceMatrix

/-! # Compile graph amplitudes into charge-balanced physical transitions -/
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

def alphabet (L : Finset (Multiset WaveMode)) : Finset Fock.Mode :=
  L.biUnion fun μ => μ.toFinset.image Fock.waveLabel

theorem alphabet_ne {L : Finset (Multiset WaveMode)} {k : Fock.Mode}
    (hk : k ∈ alphabet L) : k.1 ≠ 0 := by
  obtain ⟨_,_,hs⟩ := Finset.mem_biUnion.mp hk
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hs
  exact Fock.label_ne i

theorem in_alphabet {L : Finset (Multiset WaveMode)} {μ : Multiset WaveMode} {k : Momentum}
    (hμ : μ ∈ L) (hk : k ∈ (slots μ).toFinset) : Fock.code.symm k ∈ alphabet L := by
  obtain ⟨i,hi,rfl⟩ := Multiset.mem_map.mp (Multiset.mem_toFinset.mp hk)
  exact Finset.mem_biUnion.mpr ⟨μ,hμ,Finset.mem_image.mpr
    ⟨i,Multiset.mem_toFinset.mpr hi,(Fock.decode_encode i).symm⟩⟩

theorem entry_congr {L : Finset (Multiset WaveMode)} {A B : Fock.Mode → ℂ}
    (h : ∀ k ∈ alphabet L, A k = B k) (n : ℕ) (μ ν : L) :
    entry A n μ.val ν.val = entry B n μ.val ν.val := by
  unfold entry
  split
  · refine Finset.sum_congr rfl fun k hk => ?_
    have hm : Fock.code.symm k ∈ alphabet L :=
      (Finset.mem_union.mp hk).elim (in_alphabet μ.property) (in_alphabet ν.property)
    simp only [entryTerm,Fock.Convention.packet,h _ hm]
  rfl

/-- No radiative operator, pulse or target probability enters this definition.
Only the finitely many signed TT coefficients in the apparatus's alphabet
affect its value. -/
def program (P : Apparatus ρ w D) (n : ℕ) (h : ℝ) (A : Fock.Mode → ℂ) : instruments :=
  let L := D.labels (P.level h)
  Stationary.detector w (∑ μ : L, ∑ ν : L,
    entry A n μ.val ν.val • Stationary.bankLetter J (P.level h) L μ ν)
    (P.degree h) (P.band h)

theorem program_congr (P : Apparatus ρ w D) (n : ℕ) (h : ℝ) {A B : Fock.Mode → ℂ}
    (he : ∀ k ∈ alphabet (D.labels (P.level h)), A k = B k) :
    program P n h A = program P n h B := by
  unfold program
  dsimp only
  exact congrArg (fun X => Stationary.detector w X (P.degree h) (P.band h))
    (Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ =>
      congrArg (fun z : ℂ => z • Stationary.bankLetter J (P.level h) _ μ ν)
        (entry_congr he n μ ν))

theorem program_eq (P : Apparatus ρ w D) (q : Source) (n : ℕ) (h : ℝ) :
    program P n h q.array = generator P q n h := by
  unfold generator Apparatus.fixed Apparatus.encoded
  rw [Stationary.carrierOp_letters]
  simp only [q.matrix]
  rfl

/-- Each occupation in the six-graviton realization before the clock dial has
exact zero charge, at a cost of exactly six added quanta. -/
theorem six_resources (R : ℕ) (μ : Multiset WaveMode) :
    AntiWick.Infinite.momentum (occupation Fock.six R μ) = 0 ∧
    (occupation Fock.six R μ).card = μ.card + 6 :=
  ⟨occupation_charge _ _ _,occupation_count _ _ _⟩

#print axioms program_congr
#print axioms program_eq
#print axioms six_resources
end ADM.Quantum.Osgood.Quadratic.Canonical.Surface
