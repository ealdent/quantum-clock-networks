import Formal.ClockDensityClock

/-!
Arbitrary interior targets can be met in their prescribed order with
arbitrarily large separations. The times are selected from the curve.
Nothing changes the Hamiltonian or prepares a new initial word.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Density
open Readout Resonance Register Offset Apparatus Grouped

theorem Repeats.sequence {f : ℝ → ℝ} (h : Repeats f) (r : ℕ → ℝ)
    (g : ∀ i, r i ∈ Set.Ioo (0:ℝ) 1) (T : ℝ) {d : ℝ} (p : 0 ≤ d) :
    ∃ τ : ℕ → ℝ, StrictMono τ ∧ T < τ 0 ∧
      (∀ i, τ i+d < τ (i+1)) ∧ ∀ i, f (τ i) = r i := by
  choose t l w using fun i s => h.hit (g i) s
  let τ : ℕ → ℝ := Nat.rec (t 0 T) fun i x => t (i+1) (x+d)
  have a (i : ℕ) : τ i+d < τ (i+1) := l _ _
  refine ⟨τ,strictMono_nat_of_lt_succ (fun i => lt_of_le_of_lt
    (le_add_of_nonneg_right p) (a i)),l 0 T,a,?_⟩
  rintro (_|i)
  · exact w 0 T
  exact w (i+1) (τ i+d)

theorem Repeats.finite {f : ℝ → ℝ} (h : Repeats f) {n : ℕ} (r : Fin n → ℝ)
    (g : ∀ i, r i ∈ Set.Ioo (0:ℝ) 1) (T : ℝ) {d : ℝ} (p : 0 ≤ d) :
    ∃ τ : Fin n → ℝ, (∀ i, T < τ i) ∧ (∀ i j, i < j → τ i + d < τ j) ∧
      ∀ i, f (τ i) = r i := by
  let s (i : ℕ) := if h : i < n then r ⟨i,h⟩ else 1/2
  have q (i : ℕ) : s i ∈ Set.Ioo (0:ℝ) 1 := by unfold s; split; exact g _; norm_num
  obtain ⟨t,b,j,u,z⟩ := h.sequence s q T p
  refine ⟨fun i => t i,fun i => j.trans_le (b.monotone (Nat.zero_le _)),
    fun i k w => (u i).trans_le (b.monotone (show i.val+1 ≤ k.val from w)),?_⟩
  intro i
  rw [z]
  simp [s]

end ClockNetwork.Density
