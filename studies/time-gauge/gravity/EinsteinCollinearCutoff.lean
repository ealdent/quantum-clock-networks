import EinsteinCollinearCatalog

/-! # Finite regrouping without a symmetry factor

Each contributing unordered support has a unique orientation. Its six
ordered terms occur once each, including when a polarization repeats
on distinct rays. -/
noncomputable section
namespace ADM.Quantum.EinsteinVertex
open TorusSpace Filter Finset LatticeTT
open scoped Topology
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2200
set_option maxHeartbeats 1500000

namespace Collinear

open HJ.Flow.DeSitter.Torus
open TensorForm (Ray forward_ne Forward)

def cutoff (e : Catalog) (s : Finset Site) : Finset (Ordered e) :=
  (s.powerset.finite_toSet.preimage (Set.injOn_of_injective (support_injective e))).toFinset

theorem mem_cutoff {e : Catalog} {s : Finset Site} {g : Ordered e} :
    g ∈ cutoff e s ↔ g.val.support ⊆ s := by
  rw [cutoff,Set.Finite.mem_toFinset,Set.mem_preimage,Finset.mem_coe,mem_powerset]

theorem cutoff_mono (e : Catalog) {s t : Finset Site} (h : s ⊆ t) :
    cutoff e s ⊆ cutoff e t :=
  fun _ hg => mem_cutoff.mpr (Subset.trans (mem_cutoff.mp hg) h)

theorem cutoff_tendsto (e : Catalog) : Tendsto (cutoff e) atTop atTop := by
  refine tendsto_atTop.2 fun S => ?_
  filter_upwards [eventually_ge_atTop (S.biUnion fun g => g.val.support)] with s hs
  intro g hg
  exact mem_cutoff.mpr (fun a ha => hs (mem_biUnion.mpr ⟨g,hg,ha⟩))

abbrev Slots := Site × Site × Site

def slots (p : Slots) : Finset Site := {p.1,p.2.1,p.2.2}

def six (g : Triad) : Finset Slots :=
  {(g.a,g.b,g.d),(g.a,g.d,g.b),(g.b,g.a,g.d),
    (g.b,g.d,g.a),(g.d,g.a,g.b),(g.d,g.b,g.a)}

theorem slots_eq (g : Triad) (s : Finset Site) (hg : g.support ⊆ s) :
    (s ×ˢ s ×ˢ s).filter (fun p => slots p = g.support) = six g := by
  have ab : g.a ≠ g.b := fun h => g.ab (congrArg Prod.fst h)
  have ad : g.a ≠ g.d := fun h => g.ad (congrArg Prod.fst h)
  have bd : g.b ≠ g.d := fun h => g.bd (congrArg Prod.fst h)
  have ha : g.a ∈ s := hg (by simp [Triad.support])
  have hb : g.b ∈ s := hg (by simp [Triad.support])
  have hd : g.d ∈ s := hg (by simp [Triad.support])
  ext ⟨x,y,z⟩
  simp only [mem_filter,mem_product,six,mem_insert,mem_singleton,Prod.mk.injEq]
  constructor
  · rintro ⟨_,h⟩
    have ea : g.a ∈ slots (x,y,z) := by rw [h]; simp [Triad.support]
    have eb : g.b ∈ slots (x,y,z) := by rw [h]; simp [Triad.support]
    have ed : g.d ∈ slots (x,y,z) := by rw [h]; simp [Triad.support]
    simp only [slots,mem_insert,mem_singleton] at ea eb ed
    grind
  · rintro (⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|
      ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩)
    all_goals refine ⟨by simp [ha,hb,hd],?_⟩
    all_goals ext u; simp only [slots,Triad.support,mem_insert,mem_singleton] <;> tauto

theorem sum_six {M : Type} [AddCommMonoid M] (g : Triad) (F : Slots → M) :
    ∑ p ∈ six g, F p = F (g.a,g.b,g.d) + F (g.a,g.d,g.b) +
      F (g.b,g.a,g.d) + F (g.b,g.d,g.a) + F (g.d,g.a,g.b) + F (g.d,g.b,g.a) := by
  have ab : g.a ≠ g.b := fun h => g.ab (congrArg Prod.fst h)
  have ad : g.a ≠ g.d := fun h => g.ad (congrArg Prod.fst h)
  have bd : g.b ≠ g.d := fun h => g.bd (congrArg Prod.fst h)
  rw [six]
  simp [ab,ad,bd,ab.symm,ad.symm,bd.symm,add_assoc]

theorem regroup {M : Type} [AddCommMonoid M] (e : Catalog) (s : Finset Site)
    (F : Slots → M) (hf : ∀ p, F p ≠ 0 → ∃ g : Ordered e, g.val.support = slots p) :
    ∑ p ∈ s ×ˢ s ×ˢ s, F p = ∑ g ∈ cutoff e s, ∑ p ∈ six g.val, F p := by
  classical
  calc
    _ = ∑ p ∈ s ×ˢ s ×ˢ s, ∑ g ∈ cutoff e s,
        if slots p = g.val.support then F p else 0 := by
      apply sum_congr rfl
      intro p hp
      by_cases h : F p = 0
      · simp [h]
      obtain ⟨g,hg⟩ := hf p h
      have t : g ∈ cutoff e s := by
        rw [mem_cutoff,hg]
        simp only [mem_product] at hp
        intro i hi
        simp only [slots,mem_insert,mem_singleton] at hi
        rcases hi with rfl|rfl|rfl
        · exact hp.1
        · exact hp.2.1
        · exact hp.2.2
      rw [sum_eq_single_of_mem g t,if_pos hg.symm]
      intro f _ hfg
      rw [if_neg (fun u => hfg (support_injective e (u.symm.trans hg.symm)))]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun g hg => ?_
      rw [← sum_filter,slots_eq g.val s (mem_cutoff.mp hg)]

#print axioms cutoff_tendsto
#print axioms slots_eq
#print axioms sum_six
#print axioms regroup
end Collinear
end ADM.Quantum.EinsteinVertex
