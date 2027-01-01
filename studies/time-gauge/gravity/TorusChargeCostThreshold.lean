import TorusChargeCostRigidity

/-! # The sharp endpoint is equivalent for hard caps and expectation limits -/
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


open TorusAtlas.Clip.Boundary (particles)

theorem vacuum_caps (α : Labels) (h : ℝ) : Caps α h vacuum := by
  intro μ hμ
  have he : μ = 0 := Classical.byContradiction fun hn => hμ (Escape.vacuum_off hn)
  have hp : 0 ≤ power α := tsum_nonneg fun _ => sq_nonneg _
  simpa [budget,he] using And.intro hp (minimum_nonneg α)

/-- An all-parameter cap is possible if we allow vacuum fallback outside
the small-h regime. Orthogonality to the vacuum persists eventually. -/
theorem global_endpoint (ha : HasFirst α) :
    ∃ ψ : ℝ → ↥neutral, Localized α ψ ∧
      (∀ h, ψ h ∈ particles) ∧
      (α ≠ 0 → ∀ᶠ h in 𝓝[>] (0:ℝ), ⟪vacuum, ψ h⟫_ℂ = 0) ∧
      ∀ h, Caps α h (ψ h) := by
  classical
  obtain ⟨φ,hp,hf,hv,hc⟩ := endpoint ha
  let ψ (h : ℝ) := if Caps α h (φ h) then φ h else vacuum
  have he : ψ =ᶠ[𝓝[>] 0] φ := hc.mono fun _ hh => if_pos hh
  have hu (h : ℝ) (hh : 0 < h) : ‖ψ h‖ = 1 := by
    unfold ψ
    split
    · exact hp.unit h hh
    exact Escape.vacuum_endpoint.1.unit h hh
  have hl : Localized α ψ := by
    refine Capped.localized_of_close hp hu (tendsto_const_nhds.congr' ?_)
    filter_upwards [he] with h hh
    simp [hh]
  refine ⟨ψ,hl,?_,fun hn => he.mono fun h hh => by rw [hh,hv hn],?_⟩
  · intro h
    unfold ψ
    split
    · exact hf h
    exact Escape.vacuum_endpoint.2.1
  intro h
  unfold ψ
  split
  · assumption
  exact vacuum_caps _ _

def Hard (α : Labels) (B : ℝ) : Prop :=
  ∃ ψ : ℝ → ↥neutral, Localized α ψ ∧ (∀ h, ψ h ∈ particles) ∧
    ∀ h μ, (ψ h).val μ ≠ 0 → (μ.card:ℝ) * h ≤ power α ∧ budget freq (h,μ) ≤ B

variable {B : ℝ}

theorem hard_iff : Hard α B ↔ HasFirst α ∧ minimum α ≤ B := by
  constructor
  · rintro ⟨ψ,hp,_,hc⟩
    haveI := probability_neBot hp.unit
    exact necessary hp ((nonzero_ae ψ).mono fun p h => (hc _ _ h).2).frequently
  rintro ⟨ha,hle⟩
  obtain ⟨ψ,hp,hf,_,hc⟩ := global_endpoint ha
  exact ⟨ψ,hp,hf,fun h μ hμ => ⟨(hc h μ hμ).1, (hc h μ hμ).2.trans hle⟩⟩

theorem mean_iff : (∃ ψ : ℝ → ↥neutral, Localized α ψ ∧ Within ψ B) ↔
    HasFirst α ∧ minimum α ≤ B := by
  constructor
  · rintro ⟨ψ,hp,hc⟩
    exact within_necessary hp hc
  rintro ⟨ha,hle⟩
  obtain ⟨ψ,hp,_,_,hc⟩ := endpoint ha
  refine ⟨ψ,hp,fun ε hε => ?_⟩
  filter_upwards [caps_within hp hc ε hε] with h hh E
  exact (hh E).trans (add_le_add_right hle _)

/-- Even allowing only a subsequence of bounded expectations, and all
localized states in the full Hilbert space, does not reduce the threshold. -/
theorem frequent_iff :
    (∃ ψ : ℝ → ↥neutral, Localized α ψ ∧
      ∃ᶠ h in 𝓝[>] (0:ℝ), MeanBound freq (ψ h).val h B) ↔ Hard α B := by
  constructor
  · rintro ⟨ψ,hp,hc⟩
    exact hard_iff.mpr (necessary_mean hp hc)
  intro H
  have hB := (minimum_nonneg α).trans (hard_iff.mp H).2
  obtain ⟨ψ,hp,_,hc⟩ := H
  refine ⟨ψ,hp,Eventually.frequently ?_⟩
  filter_upwards [self_mem_nhdsWithin] with h hh
  exact MeanBound.of_cap (hp.unit h hh) hB (fun μ hμ => (hc _ _ hμ).2)

theorem actual_iff : Within ψ B ↔
    (∀ᶠ h in 𝓝[>] (0:ℝ), Summable (fun μ => budget freq (h,μ) * ‖(ψ h).val μ‖^2)) ∧
    ∀ ε > 0, ∀ᶠ h in 𝓝[>] (0:ℝ),
      expectation (fun μ => budget freq (h,μ)) (ψ h).val ≤ B + ε := by
  constructor
  · intro hw
    have hs (ε : ℝ) (hε : 0 < ε) := (hw ε hε).and
      (show ∀ᶠ h in 𝓝[>] (0:ℝ), 0 < h from self_mem_nhdsWithin)
    constructor
    · filter_upwards [hs _ zero_lt_one] with h hh
      exact summable_of_sum_le (fun μ => mul_nonneg (budget_nonneg h hh.2 μ) (sq_nonneg _)) hh.1
    intro ε hε
    filter_upwards [hs ε hε] with h hh
    exact (summable_of_sum_le (fun μ => mul_nonneg (budget_nonneg h hh.2 μ)
      (sq_nonneg ‖(ψ h).val μ‖)) hh.1).tsum_le_of_sum_le hh.1
  rintro ⟨hs,hl⟩ ε hε
  filter_upwards [self_mem_nhdsWithin,hs,hl ε hε] with h hh ht hb E
  exact (ht.sum_le_tsum E (fun μ _ => mul_nonneg
    (budget_nonneg h hh μ) (sq_nonneg _))).trans hb

#print axioms global_endpoint
#print axioms hard_iff
#print axioms mean_iff
#print axioms frequent_iff
#print axioms actual_iff

end ADM.Quantum.AntiWick.Infinite.Packet.Cost
