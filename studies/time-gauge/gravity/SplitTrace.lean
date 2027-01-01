import SplitTraceBlocks

/-! # Loss of every fixed coordinate under a bounded trace and a limiting recurrence -/
noncomputable section
namespace ADM.Split.Clock
open Finset Filter
open scoped Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

theorem telescope (d c : ℕ → ℕ → ℝ) (h0 : ∀ j, c 0 j = 0)
    (hr : ∀ k : ℕ, Tendsto (fun j =>
      ((k:ℝ)+1) * (d (k+1) j - d k j) + c k j - c (k+1) j) atTop (𝓝 0)) (m : ℕ) :
    Tendsto (fun j => ((m:ℝ)+1) * d (m+1) j - c (m+1) j - ∑ k ∈ range (m+1), d k j)
      atTop (𝓝 0) := by
  induction m with
  | zero =>
    refine (hr 0).congr' (Eventually.of_forall fun j => ?_)
    simp only [Nat.cast_zero,zero_add,one_mul,h0,add_zero,sum_range_one]
    ring
  | succ m ih =>
    have hs := ih.add (hr (m+1))
    rw [zero_add] at hs
    refine hs.congr' (Eventually.of_forall fun j => ?_)
    dsimp only
    rw [sum_range_succ _ (m+1),Nat.cast_succ]
    ring

private theorem triple_sum (d : ℕ → ℕ → ℝ) (h : ∀ k j, 0 ≤ d k j) {C : ℝ}
    (hB : ∀ m : ℕ, ∀ᶠ j in atTop, ∑ k ∈ range m, d k j ≤ C) (m : ℕ) :
    ∀ᶠ j in atTop, ∑ k ∈ range m, (d k j + d (k+1) j + d (k+2) j) ≤ 3*C := by
  filter_upwards [hB m,hB (m+1),hB (m+2)] with j h₀ h₁ h₂
  have hl (r : ℕ) : (∑ k ∈ range m, d (k+r) j) ≤ ∑ k ∈ range (m+r), d k j := by
    rw [Nat.add_comm m r,sum_range_add]
    simp only [Nat.add_comm r]
    exact le_add_of_nonneg_left (sum_nonneg fun _ _ => h _ _)
  rw [sum_add_distrib,sum_add_distrib]
  exact (add_le_add (add_le_add h₀ ((hl 1).trans h₁)) ((hl 2).trans h₂)).trans_eq (by ring)

/-- The recurrence and the trace bound are only required at each fixed cutoff. -/
theorem trace_index_zero (d c : ℕ → ℕ → ℝ) (h : ∀ k j, 0 ≤ d k j)
    (hB : ∃ C : ℝ, ∀ m : ℕ, ∀ᶠ j in atTop, ∑ k ∈ range m, d k j ≤ C)
    (h0 : ∀ j, c 0 j = 0)
    (hc : ∀ k j, |c (k+1) j| ≤ ((k:ℝ)+2) * (d k j + d (k+2) j))
    (hr : ∀ k : ℕ, Tendsto (fun j =>
      ((k:ℝ)+1) * (d (k+1) j - d k j) + c k j - c (k+1) j) atTop (𝓝 0))
    (q : ℕ) : Tendsto (d q) atTop (𝓝 0) := by
  obtain ⟨C,hC⟩ := hB
  apply tendsto_order.mpr
  refine ⟨fun _ ha => Eventually.of_forall fun j => ha.trans_le (h q j),?_⟩
  intro ε hε
  have he := half_pos hε
  let a := fun k j => d k j + d (k+1) j + d (k+2) j
  have ha : ∀ k j, 0 ≤ a k j := fun k j =>
    add_nonneg (add_nonneg (h _ _) (h _ _)) (h _ _)
  have hp (m : ℕ) (hm : q+1 ≤ m) :
      ∀ᶠ j in atTop, d q j - ε/2 ≤ ((m:ℝ)+2) * a m j := by
    filter_upwards [(telescope d c h0 hr m).eventually_const_lt (neg_neg_of_pos he)] with j hj
    have hq : d q j ≤ ∑ k ∈ range (m+1), d k j :=
      single_le_sum (f := fun k => d k j) (fun _ _ => h _ j) (mem_range.mpr (by omega))
    have hn := (neg_le_abs _).trans (hc m j)
    unfold a
    linarith [h (m+1) j]
  filter_upwards [dyadic_small ha (Nat.succ_pos q) hp (triple_sum d h hC) he] with j hj
  linarith

theorem trace_zero (d c : ℕ → ℕ → ℝ) (h : ∀ k j, 0 ≤ d k j)
    (hB : ∃ C : ℝ, ∀ m : ℕ, ∀ᶠ j in atTop, ∑ k ∈ range m, d k j ≤ C)
    (h0 : ∀ j, c 0 j = 0)
    (hc : ∀ k j, |c (k+1) j| ≤ ((k:ℝ)+2) * (d k j + d (k+2) j))
    (hr : ∀ k : ℕ, Tendsto (fun j =>
      ((k:ℝ)+1) * (d (k+1) j - d k j) + c k j - c (k+1) j) atTop (𝓝 0)) :
    Tendsto (d 0) atTop (𝓝 0) :=
  trace_index_zero d c h hB h0 hc hr 0

#print axioms telescope
#print axioms trace_index_zero
#print axioms trace_zero
end ADM.Split.Clock
