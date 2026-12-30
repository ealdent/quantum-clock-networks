import TorusStripeNode
import TorusStripeCrest

/-! # A four-dimensional Weyl invariant changes sign on one slice -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Stripe
open TorusSpace Filter Set Finset
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1300000
variable {s H p : ℝ} {u : Atlas s (-4*H)} {d : State} {z : Q}

open Spacetime (leaf Leaf Axis path riemann start)
open Homogeneous (ADMAt)
open Helix (constField eval_constField)
variable {γ : ℝ → State} {τ : ℝ} {b : Gauge u} {F : ℝ → Leaf}


theorem parity_cases (i j k l : Axis) :
    parity i j k l = 1 ∨ parity i j k l = -1 := by
  cases i <;> cases j <;> cases k <;> cases l <;> norm_num [parity,sig]

theorem one_term (T : Four) (h : ∀ i j k l, 0 ≤ T i j k l) (i j k l : Axis) :
    T i j k l ≤ ∑ a, ∑ b, ∑ c, ∑ d, T a b c d := by
  calc
    _ ≤ ∑ d, T i j k d := single_le_sum (f := T i j k) (fun _ _ => h _ _ _ _) (mem_univ l)
    _ ≤ ∑ c, ∑ d, T i j c d :=
      single_le_sum (f := fun c => ∑ d, T i j c d)
        (fun _ _ => sum_nonneg fun _ _ => h _ _ _ _) (mem_univ k)
    _ ≤ ∑ b, ∑ c, ∑ d, T i b c d :=
      single_le_sum (f := fun b => ∑ c, ∑ d, T i b c d)
        (fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => h _ _ _ _) (mem_univ j)
    _ ≤ ∑ a, ∑ b, ∑ c, ∑ d, T a b c d :=
      single_le_sum (f := fun a => ∑ b, ∑ c, ∑ d, T a b c d)
        (fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
          sum_nonneg fun _ _ => h _ _ _ _) (mem_univ i)

theorem nonneg_component {T : Four} (h : ∀ i j k l, parity i j k l = -1 → T i j k l = 0)
    (s : ℝ) (i j k l : Axis) : 0 ≤ term4 s T i j k l := by
  rcases parity_cases i j k l with he | he
  · rw [term4,he,one_mul]
    exact mul_nonneg (mul_pos (mul_pos (mul_pos (scale4_pos _ _) (scale4_pos _ _))
      (scale4_pos _ _)) (scale4_pos _ _)).le (sq_nonneg _)
  · simp [term4,h i j k l he]

theorem nonpos_component {T : Four} (h : ∀ i j k l, parity i j k l = 1 → T i j k l = 0)
    (s : ℝ) (i j k l : Axis) : 0 ≤ -term4 s T i j k l := by
  rcases parity_cases i j k l with he | he
  · simp [term4,h i j k l he]
  · rw [term4,he,neg_one_mul,neg_neg]
    exact mul_nonneg (mul_pos (mul_pos (mul_pos (scale4_pos _ _) (scale4_pos _ _))
      (scale4_pos _ _)) (scale4_pos _ _)).le (sq_nonneg _)

/-- The full contraction C^a_bcd C_a^bcd is strictly negative at the node and
strictly positive at the crest. Neither sign depends on a choice of normal observer. -/
theorem spacetime_gap (hg : ∀ᶠ t in 𝓝 0, ADMAt b γ t)
    (hi : γ 0 = data s H p) (hp : SmallWave p) (hne : p ≠ 0) :
    scalar4 b γ 0 node < 0 ∧ 0 < scalar4 b γ 0 0 := by
  have h := launch hg.self_of_nhds hi hp
  have hH := branch u
  rw [diagonal_form hg hi,diagonal_form hg hi]
  constructor
  · have he := one_term _ (nonpos_component h.node_even s) none (some 1) (some 0) (some 1)
    simp only [sum_neg_distrib] at he
    apply neg_pos.mp
    refine lt_of_lt_of_le ?_ he
    rw [term4,h.node_odd]
    norm_num [parity,sig,scale4]
    positivity
  · refine lt_of_lt_of_le ?_ (one_term _ (nonneg_component h.crest_odd s)
      none (some 0) none (some 0))
    rw [term4,h.crest_even]
    norm_num [parity,sig,scale4]
    positivity

#print axioms spacetime_gap

end ADM.Quantum.TorusAtlas.Stripe
