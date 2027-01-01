import TorusSharpEscapeAt
import TorusChargeCostMean

/-! # The shear escape preserves localization and wave budgets -/
noncomputable section
namespace ADM.Quantum.Sharp.Free
open Filter
open scoped Topology Real InnerProductSpace ComplexConjugate
open AntiWick.Infinite (neutral)
open AntiWick.Infinite.Packet
open NormalField (Op)
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1000000

variable {h d : ℝ} {x : ↥neutral}

open AntiWick.Infinite (AllMode AllOcc)
open AntiWick.Infinite.Packet.Charge (budget MeanBound)
open AntiWick.Infinite.Packet.Cost (freq Within)
variable {α : Labels} {ψ φ : ℝ → ↥neutral} {y : ↥neutral} {C : ℝ}

theorem OnlyShear.zero_budget {μ : AllOcc} (hμ : OnlyShear μ)
    {w : AllMode → ℝ} (hw : ∀ i, w (mode i) = 0) (h : ℝ) :
    budget w (h,μ) = 0 := by
  rw [Charge.budget_eq]
  apply Finset.sum_eq_zero
  intro a ha
  obtain ⟨i,rfl⟩ := hμ _ (Multiset.mem_toFinset.mp ha)
  rw [hw,mul_zero]

theorem OnlyShear.freq_zero {μ : AllOcc} (hμ : OnlyShear μ) (h : ℝ) :
    budget freq (h,μ) = 0 := hμ.zero_budget Cost.freq_hom h

theorem WaveLe.support (hy : WaveLe y x) {μ : AllOcc} (hμ : y.val μ ≠ 0) :
    OnlyShear μ ∨ x.val μ ≠ 0 := by
  refine or_iff_not_imp_left.mpr fun hn => ?_
  exact norm_pos_iff.mp ((norm_pos_iff.mpr hμ).trans_le (hy μ hn))

theorem WaveLe.cap (hy : WaveLe y x) (hC : 0 ≤ C)
    (hc : ∀ μ, x.val μ ≠ 0 → budget freq (h,μ) ≤ C) :
    ∀ μ, y.val μ ≠ 0 → budget freq (h,μ) ≤ C := by
  intro μ hμ
  rcases hy.support hμ with hs|hs
  · rw [hs.freq_zero]; exact hC
  · exact hc μ hs

theorem WaveLe.mean_weighted (hy : WaveLe y x) (hh : 0 ≤ h)
    {w : AllMode → ℝ} (hw : ∀ i, w (mode i) = 0) (hpos : ∀ a, 0 ≤ w a)
    (hc : MeanBound w x.val h C) : MeanBound w y.val h C := by
  intro E
  refine (Finset.sum_le_sum ?_).trans (hc E)
  intro μ _
  by_cases hs : OnlyShear μ
  · rw [hs.zero_budget hw,zero_mul,zero_mul]
  have hp : 0 ≤ budget w (h,μ) := by
    rw [Charge.budget_eq]
    exact Finset.sum_nonneg fun i _ =>
      mul_nonneg (mul_nonneg hh (Nat.cast_nonneg _)) (hpos _)
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hy μ hs) 2) hp

theorem WaveLe.mean (hy : WaveLe y x) (hh : 0 ≤ h)
    (hc : MeanBound freq x.val h C) : MeanBound freq y.val h C :=
  hy.mean_weighted hh Cost.freq_hom Cost.freq_nonneg hc

theorem within_of_waveLe (hy : ∀ h > 0, WaveLe (φ h) (ψ h)) (hc : Within ψ C) :
    Within φ C := by
  intro ε hε
  filter_upwards [self_mem_nhdsWithin,hc ε hε] with h hh ha
  exact (hy h hh).mean (le_of_lt hh) ha

/-- Norm distance may go to zero at an arbitrary positive rate. The
requested growth of all centered errors is completely independent. -/
theorem escape_controlled (hp : Localized α ψ) (ρ : TorusQuantum.Width)
    (R ε : ℝ → ℝ) (hε : ∀ h > 0, 0 < ε h) (ht : Tendsto ε (𝓝[>] 0) (𝓝 0)) :
    ∃ z : ℝ → D, Localized α (fun h => j (z h)) ∧
      ∀ h > 0, ‖j (z h) - ψ h‖ ≤ ε h ∧ WaveLe (j (z h)) (ψ h) ∧
      ∀ (i : Fin 5) (a b : ℂ),
        R h < ‖(positionScale ρ h : ℂ) • j (Q i (z h)) - a • j (z h)‖ ∧
        R h < ‖(positionScale ρ h : ℂ)⁻¹ • j (P h i (z h)) - b • j (z h)‖ := by
  choose! z hz using fun h (hh : 0 < h) => escape_at ρ hh (hp.unit h hh) (hε h hh) (R h)
  refine ⟨z, Capped.localized_of_close hp (fun h hh => (hz h hh).1) ?_,
    fun h hh => (hz h hh).2⟩
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ ht
  filter_upwards [self_mem_nhdsWithin] with h hh
  exact (hz h hh).2.1

theorem escape_wave (hp : Localized α ψ) (ρ : TorusQuantum.Width) (R : ℝ → ℝ) :
    ∃ z : ℝ → D, Localized α (fun h => j (z h)) ∧
      ∀ h > 0, ‖j (z h) - ψ h‖ ≤ h ∧ WaveLe (j (z h)) (ψ h) ∧
      ∀ (i : Fin 5) (a b : ℂ),
        R h < ‖(positionScale ρ h : ℂ) • j (Q i (z h)) - a • j (z h)‖ ∧
        R h < ‖(positionScale ρ h : ℂ)⁻¹ • j (P h i (z h)) - b • j (z h)‖ :=
  escape_controlled hp ρ R id (fun _ hh => hh) nhdsWithin_le_nhds

theorem escape (hp : Localized α ψ) (ρ : TorusQuantum.Width) (R : ℝ → ℝ) :
    ∃ z : ℝ → D, Localized α (fun h => j (z h)) ∧
      ∀ h > 0, ‖j (z h) - ψ h‖ ≤ h ∧
      ∀ (i : Fin 5) (a b : ℂ),
        R h < ‖(positionScale ρ h : ℂ) • j (Q i (z h)) - a • j (z h)‖ ∧
        R h < ‖(positionScale ρ h : ℂ)⁻¹ • j (P h i (z h)) - b • j (z h)‖ := by
  obtain ⟨z,hz,he⟩ := escape_wave hp ρ R
  exact ⟨z,hz,fun h hh => ⟨(he h hh).1,(he h hh).2.2⟩⟩

theorem escape_within (hp : Localized α ψ) (hw : Within ψ C)
    (ρ : TorusQuantum.Width) (R : ℝ → ℝ) :
    ∃ z : ℝ → D, Localized α (fun h => j (z h)) ∧ Within (fun h => j (z h)) C ∧
      ∀ h > 0, ‖j (z h) - ψ h‖ ≤ h ∧
      ∀ (i : Fin 5) (a b : ℂ),
        R h < ‖(positionScale ρ h : ℂ) • j (Q i (z h)) - a • j (z h)‖ ∧
        R h < ‖(positionScale ρ h : ℂ)⁻¹ • j (P h i (z h)) - b • j (z h)‖ := by
  obtain ⟨z,hz,he⟩ := escape_wave hp ρ R
  exact ⟨z,hz,within_of_waveLe (fun h hh => (he h hh).2.1) hw,
    fun h hh => ⟨(he h hh).1,(he h hh).2.2⟩⟩

#print axioms WaveLe.cap
#print axioms WaveLe.mean_weighted
#print axioms escape_controlled
#print axioms escape_wave
#print axioms escape_within

end ADM.Quantum.Sharp.Free
