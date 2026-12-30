import TorusQuantumSpeed

/-! # Exact matrix compatibility does not imply compatible time evolution -/
noncomputable section
namespace ADM.Quantum.TorusQuantum
open TorusSpace Wheeler Filter Set
open LatticeCharge (Site)
open ScaleQuantum Bargmann
open scoped Topology ContDiff ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 970000

variable {S T : Finset Site} {s c r : ℝ}
variable (b : ScaleTT.Frame) (ρ : Width) (hc : c ≠ 0)

open ScaleTT (waveSites)
variable {N n : ℕ}

theorem outside (k : S ⊆ T) {μ : ScaleTT.Occ T} (hm : 0 < μ.card)
    (hs : ∀ i ∈ μ, i.1.val ∉ S) (ν : Occ S) : wave μ ≠ ν.map (modeIn k) := by
  intro he
  obtain ⟨i,hi⟩ := Multiset.card_pos_iff_exists_mem.mp hm
  have h : (Sum.inr i : Mode T) ∈ ν.map (modeIn k) := by
    rw [← he]
    exact Multiset.mem_map.mpr ⟨i,hi,rfl⟩
  obtain ⟨j,_,hj⟩ := Multiset.mem_map.mp h
  cases j with
  | inl => cases hj
  | inr j =>
    have he' : siteIn k j.1 = i.1 := congrArg Prod.fst (Sum.inr.inj hj)
    exact hs i hi (by rw [← he']; exact j.1.property)

/-- Even evolution of the common vacuum leaves the embedded subspace
for every sufficiently small nonzero time, as soon as a fresh test
triangle is added. Each cutoff uses its exact global propagator. -/
theorem leakage (r : ℝ) (k : S ⊆ T) (hn : 0 < n) (hT : waveSites n hn ⊆ T)
    (hS : Disjoint (waveSites n hn) S) (hN : 3 ≤ N) :
    ∃ p : (model b ρ hc T).Basis N, (∀ ν : Occ S, p.val ≠ ν.map (modeIn k)) ∧
      ∀ᶠ t in 𝓝[≠] r, 0 < probability p ((model b ρ hc T).launch N r t) := by
  obtain ⟨μ,hm,hs,p,hp,hpv,_,he,_⟩ := clock b ρ hc hn hT hN r
  refine ⟨p,?_,(model b ρ hc T).transition_pos p hpv
    (lt_of_lt_of_le (mul_pos (speedRate_pos hc r b.positive) (by exact_mod_cast hn)) he)⟩
  rw [hp]
  exact outside k (by omega) (fun i hi => Finset.disjoint_left.mp hS (hs i hi))

#print axioms outside
#print axioms leakage

end ADM.Quantum.TorusQuantum
