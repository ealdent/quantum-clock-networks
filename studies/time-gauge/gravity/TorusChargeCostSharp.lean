import TorusChargeCostAngle
import TorusChargeCostBeam
import TorusChargeCostSurplus

/-! # Optimality of the universal stress coefficient on physical packets -/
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
open TorusAtlas.Clip.Boundary (particles)
variable {C B D τ : ℝ}

theorem target_zero : tensor (flow target) 1 1 = 0 := by
  rw [target,(oneWave_data 0).2.2.1]
  simp [tensor]

theorem pressure_large (hp : Localized target ψ)
    (hl : ∀ᶠ h in 𝓝[>] (0:ℝ), Limits B D h (ψ h)) {A : ℝ} (ha : A < D) :
    ∀ᶠ x in escaping ψ, A < stress x 1 1 := by
  have hs : HasSum (fun i => ‖target i‖^2 * probe i) 0 := by
    have he : ∀ i, i ∉ ({low} : Finset AllMode) → target i = 0 := by
      intro i hi
      exact Pi.single_eq_of_ne (show i ≠ low from fun h => hi (Finset.mem_singleton.mpr h)) _
    simpa only [Finset.sum_singleton,low_probe,mul_zero] using finite_sum he probe
  have hm : ∀ᶠ p in occupationLaw ψ, D ≤ budget probe p := by
    filter_upwards [nonzero_ae ψ,(parameter ψ).eventually hl] with p hn hh
    exact (hh _ hn).2
  filter_upwards [(law_limit ψ).eventually hm,
    (retained_limit hp hs).eventually (gt_mem_nhds (sub_pos.mpr ha))] with x hx he
  change A < tail probe x
  rw [tail_eq]
  change slice (Active.modes x.1) probe x.2 < D - A at he
  change D ≤ budget probe x.2 at hx
  linarith

def cross (F : Finset Site) (a : AllMode) :=
  if a ∉ Active.modes F then probe a else 0

theorem cross_nonneg (F : Finset Site) (a : AllMode) : 0 ≤ cross F a := by
  unfold cross
  split
  · exact div_nonneg (mul_self_nonneg _) (size_nonneg _)
  exact le_rfl

theorem cross_eq (F : Finset Site) (p : ℝ × AllOcc) :
    budget (cross F) p = stress (F,p) 1 1 := by
  rw [budget_eq]
  change _ = tail probe (F,p)
  rw [tail]
  simp only [cross,mul_ite,mul_zero,← Finset.sum_filter]
  have he : p.2.toFinset.filter (fun a => a ∉ Active.modes F) = omitted (F,p) := by
    ext a
    simp [omitted]
  rw [he]
  rfl

theorem expected_large (hp : Localized target ψ) (hf : ∀ h, ψ h ∈ particles)
    (hl : ∀ᶠ h in 𝓝[>] (0:ℝ), Limits B D h (ψ h)) {A : ℝ} (ha : A < D) :
    ∀ᶠ y in sections, A < expected ψ (fun x => stress x 1 1) y := by
  obtain ⟨A',h₁,h₂⟩ := exists_between ha
  unfold sections
  rw [eventually_curry_iff]
  filter_upwards [escaping_iff.mp (pressure_large hp hl h₂)] with F hh
  by_contra hn
  have hfre : ∃ᶠ h in 𝓝[>] (0:ℝ), expected ψ (fun x => stress x 1 1) (F,h) ≤ A := by
    exact fun h => hn (h.mono fun _ ht => lt_of_not_ge ht)

  have hm : ∃ᶠ h in 𝓝[>] (0:ℝ), MeanBound (cross F) (ψ h).val h A := by
    refine (hfre.and_eventually (show ∀ᶠ h in 𝓝[>] (0:ℝ), 0 < h from self_mem_nhdsWithin)).mono ?_
    intro h he
    have hs : Summable (fun μ => budget (cross F) (h,μ) * ‖(ψ h).val μ‖^2) := by
      obtain ⟨G,hG⟩ := hf h
      exact summable_of_ne_finset_zero (s:=G) (fun μ hμ => by simp [hG μ hμ])
    have hb := MeanBound.of_hasSum (x:=(ψ h).val) he.2.le (cross_nonneg F) hs.hasSum
    intro E
    refine (hb E).trans ?_
    simp only [cross_eq]
    exact he.1
  obtain ⟨p,he,hg⟩ := ((frequent_budget hp.unit hm h₁).and_eventually hh).exists
  rw [cross_eq] at he
  exact hg.not_ge he


theorem stress_large (hp : Localized target ψ) (hC : 0 ≤ C)
    (hl : ∀ᶠ h in 𝓝[>] (0:ℝ), Limits B D h (ψ h)) {ε : ℝ} (he : C*(B-2) + ε < D) :
    ∀ᶠ x in escaping ψ, C * (energy x - 1) + ε < stress x 1 1 := by
  obtain ⟨A,ha,hA⟩ := exists_between he
  have hs : HasSum (fun i => ‖target i‖^2 * freq i) 1 := by
    rw [← (oneWave_data 0).2.1]
    exact (show Summable _ from (oneWave_data 0).1).hasSum
  have ht := ((((retained_limit hp hs).const_sub B).sub_const 1).const_mul C).add_const ε
  rw [show B - 1 - 1 = B - 2 by ring] at ht
  have hm : ∀ᶠ p in occupationLaw ψ, budget freq p ≤ B := by
    filter_upwards [nonzero_ae ψ,(parameter ψ).eventually hl] with p hn hh
    exact (hh _ hn).1
  filter_upwards [(law_limit ψ).eventually hm,
    ht.eventually (gt_mem_nhds ha),pressure_large hp hl hA] with x hx hd hf
  rw [energy,tail_eq]
  exact lt_of_le_of_lt (add_le_add_right (mul_le_mul_of_nonneg_left
    (sub_le_sub (sub_le_sub hx le_rfl) le_rfl) hC) _) (lt_trans hd hf)


/-- No smaller nonnegative universal coefficient works, even arbitrarily
near the threshold on finite-support states of the neutral Hilbert space.
The target's transverse stress is zero and its charge length is one. -/
theorem factor_two (hC : 0 ≤ C) (hC' : C < 2) (hτ : 0 < τ) :
    ∃ (B ε : ℝ) (ψ : ℝ → ↥neutral), 2 < B ∧ B < 2 + τ ∧ 0 < ε ∧
      Localized target ψ ∧ (∀ h, ψ h ∈ particles) ∧
      (∀ᶠ h in 𝓝[>] (0:ℝ), ∀ μ, (ψ h).val μ ≠ 0 → budget freq (h,μ) ≤ B) ∧
      Within ψ B ∧
      (∀ᶠ x in escaping ψ, C * (energy x - 1) + ε < stress x 1 1) ∧
      ∀ᶠ y in sections, C * (B - 2) + ε < expected ψ (fun x => stress x 1 1) y := by
  obtain ⟨n,B,D,hn,ha,hu,hl,hd⟩ := constants hC' hτ
  obtain ⟨ψ,hp,hf,hc⟩ := packets hn ha hd
  have hb : 2 < B := by
    have hr := radius_pos n
    have hs : radius n^2 = (n:ℝ)^2+1 := Real.sq_sqrt (by positivity)
    have he : (n:ℝ) < radius n := by nlinarith
    have ht := (one_lt_div (by positivity : (0:ℝ) < n)).mpr he
    unfold actual at ha
    linarith
  let ε := (D - C*(B-2))/2
  have he : C*(B-2) + ε < D := by unfold ε; linarith
  refine ⟨B,ε,ψ,hb,hu,half_pos (sub_pos.mpr hl),hp,hf,
    hc.mono (fun _ h μ hμ => (h μ hμ).1),?_,stress_large hp hC hc he,
    expected_large hp hf hc he⟩
  intro η hη
  filter_upwards [hc,self_mem_nhdsWithin] with h hh ht
  exact MeanBound.of_cap (hp.unit h ht) (by linarith)
    (fun μ hμ => (hh μ hμ).1.trans (le_add_of_nonneg_right hη.le))

#print axioms expected_large
#print axioms factor_two

end Sharp

end ADM.Quantum.AntiWick.Infinite.Packet.Cost
