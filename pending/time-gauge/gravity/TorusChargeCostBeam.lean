import TorusChargeCostPair

/-! # Physical neutral beam packets -/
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


namespace Sharp
open Capped
open TorusAtlas.Clip.Boundary (particles)

def Limits (B D h : ℝ) (x : ↥neutral) :=
  ∀ μ, x.val μ ≠ 0 → budget freq (h,μ) ≤ B ∧ D ≤ budget probe (h,μ)

variable {n m : ℕ} {B D : ℝ}

theorem beam (hn : 0 < n) (hm : 0 < m) (hb : actual n < B) (hd : D < lateral n) :
    ∃ ψ : ℝ → ↥neutral, Localized (center hn hm) ψ ∧ (∀ h, ψ h ∈ particles) ∧
      ∀ᶠ h in 𝓝[>] (0:ℝ), Limits B D h (ψ h) := by
  obtain ⟨φ,hp,hmodes,_,hf,_⟩ := exists_capped_packet _ _ (balance hn hm)
    (center_nonzero hn hm) (support hn hm) _ (lt_add_one _)
  have he (w : AllMode → ℝ) :
      Tendsto (budget w) (occupationLaw φ)
        (𝓝 (∑ i ∈ modes hn hm, ‖center hn hm i‖^2 * w i)) :=
    (slice_limit hp (modes hn hm) w).congr'
      ((nonzero_ae φ).mono fun p h => slice_eq _ _ p (hmodes _ _ h).2)
  have he₁ := he freq
  have he₂ := he probe
  rw [weight_energy] at he₁
  rw [weight_lateral] at he₂
  choose F hF using fun h => show ∃ F : Finset AllOcc, ∀ μ ∉ F, (φ h).val μ = 0 from hf h
  let E (h : ℝ) := (F h).filter fun μ => budget freq (h,μ) ≤ B ∧ D ≤ budget probe (h,μ)
  have hE : ∀ᶠ p in occupationLaw φ, p.2 ∈ E p.1 := by
    filter_upwards [he₁.eventually (gt_mem_nhds hb),he₂.eventually (lt_mem_nhds hd),
      nonzero_ae φ] with p hf' hp' h'
    exact Finset.mem_filter.mpr
      ⟨Classical.byContradiction (fun ha => h' (hF _ _ ha)),le_of_lt hf',le_of_lt hp'⟩
  obtain ⟨t,ht,_,hl⟩ := normalize_family hp (near E hE)
  refine ⟨_,hl,fun h => ⟨E (t h),?_⟩,?_⟩
  · intro μ hm'
    exact Classical.byContradiction fun hμ => hm' (selected hμ).1
  filter_upwards [ht] with h hh μ hμ
  rw [hh,id_eq] at hμ
  exact (Finset.mem_filter.mp (selected hμ).1).2

theorem packets (hn : 0 < n) (hb : actual n < B) (hd : D < lateral n) :
    ∃ ψ : ℝ → ↥neutral, Localized target ψ ∧ (∀ h, ψ h ∈ particles) ∧
      ∀ᶠ h in 𝓝[>] (0:ℝ), Limits B D h (ψ h) :=
  Escape.diagonal (centers_limit hn) (fun _ x => x ∈ particles) (Limits B D)
    (fun m => beam hn (Nat.succ_pos m) hb hd)

#print axioms packets

end Sharp

end ADM.Quantum.AntiWick.Infinite.Packet.Cost
