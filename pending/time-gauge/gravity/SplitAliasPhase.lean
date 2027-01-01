import SplitAliasPhaseBase

/-! # Joint translations of a smooth wave and the fixed positive lapse -/
noncomputable section
namespace ADM.Split.AliasPhase
open SplitLimit TorusSpace SplitADM Repeat Real
open KernelMove (D0)
open MixTest (cost)
open AliasCost (k profile f)
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 1000000
set_option maxRecDepth 3200

theorem admissible (j : ℕ) {A : ℝ} (hA : |A| ≤ 1/2) (q : Point) :
    MixTest.Admissible (translate q (profile j A)) (translate q f) := by
  obtain ⟨hu,hb,hf⟩ := AliasCost.admissible j hA
  refine ⟨fun x y h => ?_, fun x => hb (x+q), fun x => hf (x+q)⟩
  exact hu (x+q) (y+q) (by rw [Pi.add_apply, Pi.add_apply, h])

theorem joint (j : ℕ) (A δ : ℝ) :
    cost (-D0 (W.index j))
      (sample (W.index j) (translate (δ • axis 0) (profile j A)))
      (translate (δ • axis 0) f) =
    cost (-D0 (W.index j)) (sample (W.index j) (profile j A)) f *
      cos (((W.index j + 1 : ℕ):ℝ) * δ) := by
  have h : 2 * (k j:ℝ) + 1 = ((W.index j + 1 : ℕ):ℝ) := by
    unfold W.index AliasCost.k
    push_cast
    ring
  rw [shifted_profile, response le_rfl, ← h]
  simp only [Pi.smul_apply, axis, if_true, smul_eq_mul, mul_one, add_mul, one_mul, mul_assoc]

theorem finer {n j : ℕ} (hn : W.index j < n) (A : ℝ) (q : Point) :
    cost (-D0 n) (sample n (translate q (profile j A))) (translate q f) = 0 := by
  rw [shifted_profile, response hn.le, AliasCost.finer hn A, zero_mul]

def signal (j : ℕ) (A δ : ℝ) : ℝ :=
  cost (-D0 (W.index j))
    (sample (W.index j) (translate (δ • axis 0) (profile j A)))
    (translate (δ • axis 0) f)

theorem signal_eq (j : ℕ) (A δ : ℝ) :
    signal j A δ = cost (-D0 (W.index j)) (sample (W.index j) (profile j A)) f *
      cos (((W.index j + 1 : ℕ):ℝ) * δ) :=
  joint j A δ

theorem signal_zero (j : ℕ) (A : ℝ) :
    signal j A 0 = cost (-D0 (W.index j)) (sample (W.index j) (profile j A)) f := by
  rw [signal_eq, mul_zero, cos_zero, mul_one]

/-- Every choice of origin has an opposite response half a mesh away. -/
theorem opposite (j : ℕ) (A δ : ℝ) :
    signal j A (δ + mesh (W.index j) / 2) = -signal j A δ := by
  have h : ((W.index j + 1 : ℕ):ℝ) * (mesh (W.index j) / 2) = π := by
    have hn : 0 < ((W.index j + 1 : ℕ):ℝ) := by positivity
    rw [mesh]
    field_simp
  rw [signal_eq, signal_eq, mul_add, h, cos_add_pi, mul_neg]

theorem half_cell (j : ℕ) (A : ℝ) :
    signal j A (mesh (W.index j) / 2) =
      -cost (-D0 (W.index j)) (sample (W.index j) (profile j A)) f := by
  simpa only [zero_add, signal_zero] using opposite j A 0

theorem cancel (j : ℕ) (A δ : ℝ) :
    (signal j A δ + signal j A (δ + mesh (W.index j) / 2)) / 2 = 0 := by
  rw [opposite, add_neg_cancel, zero_div]

theorem cancel_zero (j : ℕ) (A : ℝ) :
    (cost (-D0 (W.index j)) (sample (W.index j) (profile j A)) f +
      cost (-D0 (W.index j))
        (sample (W.index j) (translate ((mesh (W.index j) / 2) • axis 0) (profile j A)))
        (translate ((mesh (W.index j) / 2) • axis 0) f)) / 2 = 0 := by
  simpa only [zero_add, signal_zero] using cancel j A 0

#print axioms admissible
#print axioms joint
#print axioms finer
#print axioms signal
#print axioms signal_eq
#print axioms signal_zero
#print axioms opposite
#print axioms half_cell
#print axioms cancel
#print axioms cancel_zero
end ADM.Split.AliasPhase
