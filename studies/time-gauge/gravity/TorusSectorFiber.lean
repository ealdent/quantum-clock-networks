import TorusSectorUniform

/-! # The conserved quantum values select the classical constraint surface -/
noncomputable section
namespace ADM.Quantum.AntiWick.Infinite.Packet.Sector
open Filter Set
open LatticeCharge (Site idx)
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open TorusSpace
open MeasureTheory Charge
open TorusAtlas.Clip.Defect (Escaped limitFilter Concentrated large_sections small_h)
open TorusQuantum (Mode)
variable {K : Set Labels} {ψ : ℝ → ↥neutral} {x : ↥neutral} {h C B : ℝ}

variable (t : ℝ) (q : I → ℝ)
open SymbolTest (test)

def fiber (K : Set Labels) := {z ∈ K | ∀ j, test t j z = -q j}

theorem cut_many (hc : IsCompact K) (hp : Supported K ψ)
    (hz : ∀ j, Tendsto ((miss t j (q j)).eval ψ) (𝓝[>] 0) (𝓝 0)) (L : Finset I) :
    let A := {z ∈ K | ∀ j ∈ L, test t j z = -q j}
    IsCompact A ∧ Supported A ψ := by
  induction L using Finset.induction_on with
  | empty => simpa using And.intro hc hp
  | @insert i S _ ih =>
    let D := {z ∈ K | ∀ j ∈ S, test t j z = -q j}
    let G := miss t i (q i)
    have he : {z ∈ K | ∀ j ∈ insert i S, test t j z = -q j} =
        D ∩ {z | G.f z = 0} := by
      ext z
      simp only [D,G,mem_inter_iff,mem_setOf_eq,miss_zero,Finset.forall_mem_insert]
      tauto
    dsimp only
    rw [he]
    exact ⟨ih.1.inter_right (isClosed_eq G.cont continuous_const),
      ih.2.cut G ih.1 (fun z _ => miss_nonneg ..) (hz i)⟩

theorem support_iff (hc : IsCompact K) (hb : Controlled K t) (hp : Supported K ψ) :
    (∀ j, Escaped ψ j (q j)) ↔ Supported (fiber t q K) ψ := by
  constructor
  · intro ht
    have hz := fun j => (meter_iff t j (q j) hc hb hp).mp (ht j)
    simpa [fiber] using (cut_many t q hc hp hz Finset.univ).2
  · intro ht j
    refine (meter_iff t j (q j) hc hb hp).mpr
      (ht.zero _ (miss_nonneg t j (q j)) (fun z hz => ?_))
    exact (miss_zero _ _ _ _).mpr (hz.2 j)

#print axioms cut_many
#print axioms support_iff

end ADM.Quantum.AntiWick.Infinite.Packet.Sector
