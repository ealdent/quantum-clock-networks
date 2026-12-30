import ScaleTTWidthPair
import ScaleTTWidthTriple

/-! # A uniform vacuum obstruction for arbitrary diagonal widths

Fix the epoch and the common canonical unit. At every shell, either an
opposite pair grows at least quadratically in squared norm, or a triple
grows at least linearly. The frame may be chosen anew at each cutoff. -/
noncomputable section
namespace ADM.Quantum.ScaleTT
open TorusSpace LatticeChart
open LatticeCharge (Site)
open LatticeReduced (kineticCubic curvatureCubic dual)
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 2650
set_option maxHeartbeats 970000

/-- This lower bound for the squared norm per unit lattice scale depends
only on the epoch and the common normalization. -/
def widthConstant (r unit : ℝ) : ℝ := min (widthPairRate r unit) (widthTripleRate r unit)

theorem widthConstant_pos (r : ℝ) {unit : ℝ} (hu : 0 < unit) : 0 < widthConstant r unit :=
  lt_min (widthPairRate_pos r hu) (widthTripleRate_pos r hu)

variable {n : ℕ} (hn : 0 < n) {S : Finset Site} (hS : waveSites n hn ⊆ S)
  {s c r : ℝ} (b : Frame) (u : LatticeChart.Chart S s c)

include hS in
theorem width_dichotomy (h : Inside s u.t ((r,0,0) : Input S)) :
    (∃ i : ↥S, i.val ∈ waveSites n hn ∧
      widthPairRate r b.unit * (n:ℝ)^2 ≤ ‖matrix b u r {(i,true),(i,false)} 0‖^2) ∨
    (∃ μ : Occ S, μ.card = 3 ∧ (∀ i ∈ μ, i.1.val ∈ waveSites n hn) ∧
      widthTripleRate r b.unit * (n:ℝ) ≤ ‖matrix b u r μ 0‖^2) := by
  by_cases hb : ∀ i ∈ waveSites n hn, |b.widthDrift r i| ≤ (n:ℝ)/5000
  · exact Or.inr (width_triple_near hn hS b u h hb)
  push Not at hb
  obtain ⟨i,hi,hf⟩ := hb
  exact Or.inl ⟨⟨i,hS hi⟩,hi,width_pair_far b u h _ hf.le⟩

include hS in
/-- One normalized entry in the vacuum column has squared modulus at least
C n. The occupation is supported entirely on the indicated six sites. -/
theorem width_obstruction (h : Inside s u.t ((r,0,0) : Input S)) :
    ∃ μ : Occ S, (μ.card = 2 ∨ μ.card = 3) ∧ (∀ i ∈ μ, i.1.val ∈ waveSites n hn) ∧
      widthConstant r b.unit * (n:ℝ) ≤ ‖matrix b u r μ 0‖^2 := by
  rcases width_dichotomy hn hS b u h with ⟨i,hi,hp⟩ | ⟨μ,hm,hμ,ht⟩
  · refine ⟨{(i,true),(i,false)},Or.inl (Multiset.card_pair _ _),?_,?_⟩
    · intro j hj
      simp at hj
      rcases hj with rfl|rfl <;> exact hi
    have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
    exact le_trans (mul_le_mul (min_le_left _ _) (by nlinarith : (n:ℝ) ≤ (n:ℝ)^2)
      (by positivity) (widthPairRate_pos r b.positive).le) hp
  · exact ⟨μ,Or.inr hm,hμ,(mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)).trans ht⟩

/-- The constant is chosen before the shell, regulator, frame and chart.
In particular, no consistency of width choices across cutoffs is required. -/
theorem width_uniform (r unit : ℝ) (hu : 0 < unit) :
    ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ} (hn : 0 < n) {S : Finset Site}, waveSites n hn ⊆ S →
      ∀ {s c : ℝ} (b : Frame), b.unit = unit → ∀ u : LatticeChart.Chart S s c,
      Inside s u.t ((r,0,0) : Input S) →
      ∃ μ : Occ S, (μ.card = 2 ∨ μ.card = 3) ∧ (∀ i ∈ μ, i.1.val ∈ waveSites n hn) ∧
        C * (n:ℝ) ≤ ‖matrix b u r μ 0‖^2 := by
  refine ⟨widthConstant r unit,widthConstant_pos r hu,?_⟩
  intro n hn S hS s c b hb u h
  rw [← hb]
  exact width_obstruction hn hS b u h

#print axioms widthConstant_pos
#print axioms width_dichotomy
#print axioms width_obstruction
#print axioms width_uniform

end ADM.Quantum.ScaleTT
