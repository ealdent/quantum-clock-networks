import TorusFormCost
import Mathlib.Analysis.PSeries

/-! # Energy power bounds up to and including the harmonic threshold -/
noncomputable section
namespace ADM.Quantum.TorusForm
open Filter Set
open LatticeCharge (Site)
open TorusQuantum
open ScaleTT (waveSites waveSites_freq waveSites_disjoint widthConstant widthConstant_pos)
open scoped Topology ComplexConjugate
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 990000

variable {S T : Finset Site} {N L n m : ℕ} {c : ℝ}

def linear (n : ℕ) : ℝ := 16 * ((n:ℝ)+1)
def critical (n : ℕ) : ℝ := (linear n)^2

theorem linear_cost (N : ℕ) : testCost linear N = (N:ℝ) / 16 := by
  have he (n : ℕ) : ((n:ℝ)+1) / linear n = 1/16 := by
    unfold linear
    have hx : 0 < (n:ℝ)+1 := by positivity
    field_simp
  simp only [testCost,he,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  ring

theorem critical_cost (N : ℕ) :
    testCost critical N = (∑ n ∈ Finset.range N, 1 / ((n:ℝ)+1)) / 256 := by
  rw [testCost,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro n _
  have hh : 0 < (n:ℝ)+1 := by positivity
  unfold critical linear
  field_simp
  ring

theorem critical_diverges : Tendsto (testCost critical) atTop atTop := by
  simp only [show testCost critical = _ from funext critical_cost]
  exact Real.tendsto_sum_range_one_div_nat_succ_atTop.atTop_div_const (by norm_num)

theorem linear_bound : Dominated linear (power (S:=S) (L:=L) 1) := by
  intro n i hi
  rw [power,Real.rpow_one]
  exact hi.energy_le

theorem critical_bound {p : ℝ} (hp : p ≤ 2) : Dominated critical (power (S:=S) (L:=L) p) := by
  intro n i hi
  refine (Real.rpow_le_rpow_of_exponent_le (energy_ge i.val) hp).trans ?_
  rw [Real.rpow_two]
  exact pow_le_pow_left₀ ((by norm_num : (0:ℝ) ≤ 1).trans (energy_ge i.val)) hi.energy_le 2

/-- Any diagonal comparison weight satisfying a nonsummable reciprocal
shell bound fails to control the vacuum form. The cutoff is chosen before
the frame, its shear width, the branch and the occupation ceiling. -/
theorem unbounded_of_cost (r unit : ℝ) (hu : 0 < unit)
    {D : ℕ → ℝ} (hd : Tendsto (testCost D) atTop atTop) (B : ℝ) :
    ∃ N, ∀ {S : Finset Site}, bands N ⊆ S → ∀ {L : ℕ}, 3 ≤ L →
      ∀ (b : ScaleTT.Frame), b.unit = unit → ∀ (ρ : Width) {c : ℝ} (hc : c ≠ 0)
        (W : Block S L → ℝ), (∀ i, 0 < W i) → Dominated D W →
      ∃ x : Block S L → ℂ, sq W x = 1 ∧
        (∀ i, x i ≠ 0 → (∃ n < N, OnShell n i.val) ∧ column b ρ hc r i ≠ 0) ∧
        B < (read (column b ρ hc r) x).re := by
  have hC := widthConstant_pos r hu
  obtain ⟨N,hN⟩ := (hd.eventually (eventually_gt_atTop (B^2 / widthConstant r unit))).exists
  refine ⟨N,?_⟩
  intro S hs L hL b hb ρ c hc W hw hd
  refine shell_unit b ρ hc r hL hs hw hd ?_
  rw [hb,mul_comm]
  exact (div_lt_iff₀ hC).mp hN

/-- Simultaneous for every real squared-norm exponent p ≤ 2. -/
theorem power_unbounded (r unit : ℝ) (hu : 0 < unit) (B : ℝ) :
    ∃ N, ∀ {S : Finset Site}, bands N ⊆ S → ∀ {L : ℕ}, 3 ≤ L →
      ∀ (b : ScaleTT.Frame), b.unit = unit → ∀ (ρ : Width) {c : ℝ} (hc : c ≠ 0)
        (p : ℝ), p ≤ 2 →
      ∃ x : Block S L → ℂ, sq (power p) x = 1 ∧
        (∀ i, x i ≠ 0 → (∃ n < N, OnShell n i.val) ∧ column b ρ hc r i ≠ 0) ∧
        B < (read (column b ρ hc r) x).re := by
  obtain ⟨N,hN⟩ := unbounded_of_cost r unit hu critical_diverges B
  refine ⟨N,?_⟩
  intro S hs L hL b hb ρ c hc p hp
  exact hN hs hL b hb ρ hc _ (power_pos p) (critical_bound hp)

/-- At instantaneous matching, no pair participates in the witness. -/
theorem matched_unbounded (r unit : ℝ) (hu : 0 < unit) (B : ℝ) :
    ∃ N, ∀ {S : Finset Site}, bands N ⊆ S → ∀ {L : ℕ}, 3 ≤ L →
      ∀ (ρ : Width) {c : ℝ} (hc : c ≠ 0) (p : ℝ), p ≤ 2 →
      ∃ x : Block S L → ℂ, sq (power p) x = 1 ∧
        (∀ i, x i ≠ 0 → i.val.card = 3 ∧ ∃ n < N, OnShell n i.val) ∧
        B < (read (column (ScaleTT.Frame.instant r unit hu) ρ hc r) x).re := by
  obtain ⟨N,hN⟩ := power_unbounded r unit hu B
  refine ⟨N,?_⟩
  intro S hs L hL ρ c hc p hp
  obtain ⟨x,hx,hsu,hr⟩ := hN hs hL (ScaleTT.Frame.instant r unit hu) rfl ρ hc p hp
  refine ⟨x,hx,?_,hr⟩
  intro i hi
  obtain ⟨⟨n,hn,he⟩,hne⟩ := hsu i hi
  exact ⟨matched_triple ρ hc r unit hu i hne he,n,hn,he⟩

#print axioms critical_diverges
#print axioms unbounded_of_cost
#print axioms power_unbounded
#print axioms matched_unbounded

end ADM.Quantum.TorusForm
