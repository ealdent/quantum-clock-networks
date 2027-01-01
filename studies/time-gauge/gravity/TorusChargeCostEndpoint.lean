import TorusChargeCostWindow

/-! # Exact simultaneous endpoint caps for neutral packets -/
noncomputable section
namespace ADM.Quantum.AntiWick.Infinite.Packet.Cost
open Filter MeasureTheory Set
open scoped Topology Real BigOperators ComplexConjugate InnerProductSpace ENNReal
open LatticeCharge (Site)
open TorusQuantum (Mode Occ)
open TorusSpace
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1150000

open Charge
variable {α β : Labels} {ψ : ℝ → ↥neutral}


open Capped
open TorusAtlas.Clip.Boundary (particles)

def Caps (α : Labels) (h : ℝ) (x : ↥neutral) : Prop :=
  ∀ μ, x.val μ ≠ 0 → (μ.card:ℝ) * h ≤ power α ∧ budget freq (h,μ) ≤ minimum α

theorem center_packet (hb : Center α β) :
    ∃ ψ : ℝ → ↥neutral, Localized β ψ ∧
      (∀ h, ψ h ∈ particles ∧ ⟪vacuum, ψ h⟫_ℂ = 0) ∧
      ∀ᶠ h in 𝓝[>] (0:ℝ), Caps α h (ψ h) := by
  let R := hb.finite.toFinset
  have hs (i : AllMode) : i ∈ R ↔ β i ≠ 0 := Set.Finite.mem_toFinset _
  obtain ⟨φ,hp,hm,_,hf,hc⟩ := exists_capped_packet R β hb.balanced hb.nonzero
    (fun i hi => not_not.mp (mt (hs i).mpr hi)) _ hb.power_lt
  have hfit := fits hb hp R hs (fun h μ hμ => (hm h μ hμ).2)
  choose F hF using fun h => show ∃ F : Finset AllOcc, ∀ μ ∉ F, (φ h).val μ = 0 from hf h
  let E (h : ℝ) := (F h).filter fun μ => budget freq (h,μ) ≤ minimum α
  have he : ∀ᶠ p in occupationLaw φ, p.2 ∈ E p.1 := by
    filter_upwards [hfit, nonzero_ae φ] with p ht hn
    exact Finset.mem_filter.mpr ⟨Classical.byContradiction (fun ha => hn (hF _ _ ha)),ht⟩

  obtain ⟨t,ht,_,hl⟩ := normalize_family hp (near E he)
  refine ⟨_,hl,fun h => ⟨⟨E (t h),?_⟩,?_⟩,?_⟩
  · intro μ hn
    exact Classical.byContradiction fun hμ => hn (selected hμ).1
  · change ⟪basis AllMode 0, (normalize (cut (E (t h)) (φ (t h)))).val⟫_ℂ = 0
    rw [basis_left]
    by_contra hμ
    exact Multiset.card_pos.mp (hm _ _ (selected hμ).2).1 rfl
  filter_upwards [ht,hc] with h hh hu μ hμ
  rw [hh,id_eq] at hμ
  have hmem := selected hμ
  exact ⟨hu _ hmem.2,(Finset.mem_filter.mp hmem.1).2⟩

/-- One family, finite at each scale, meets the particle and linear-frequency
hard caps simultaneously at their exact endpoints for all small h > 0. -/
theorem endpoint (ha : HasFirst α) :
    ∃ ψ : ℝ → ↥neutral, Localized α ψ ∧
      (∀ h, ψ h ∈ particles) ∧
      (α ≠ 0 → ∀ h, ⟪vacuum, ψ h⟫_ℂ = 0) ∧
      ∀ᶠ h in 𝓝[>] (0:ℝ), Caps α h (ψ h) := by
  by_cases hn : α = 0
  · subst α
    obtain ⟨hl,hf,hc⟩ := Escape.vacuum_endpoint
    refine ⟨_,hl,fun _ => hf,fun h => (h rfl).elim,Eventually.of_forall fun h μ hμ => ⟨hc h μ hμ,?_⟩⟩
    have he : μ = 0 := Classical.byContradiction fun hn => hμ (Escape.vacuum_off hn)
    simpa [budget,he] using minimum_nonneg 0
  obtain ⟨β,ht,hb⟩ := centers ha hn
  obtain ⟨ψ,hp,hf,hc⟩ := Escape.diagonal ht
    (fun _ x => x ∈ particles ∧ ⟪vacuum,x⟫_ℂ = 0) (Caps α) (fun n => center_packet (hb n))
  exact ⟨ψ,hp,fun h => (hf h).1,fun _ h => (hf h).2,hc⟩

#print axioms center_packet
#print axioms endpoint

end ADM.Quantum.AntiWick.Infinite.Packet.Cost
