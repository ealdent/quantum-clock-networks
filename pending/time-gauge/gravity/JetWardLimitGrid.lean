import JetWardLimitAlgebra
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! # Partition in the value of one test function -/
noncomputable section
namespace ADM.Quantum.JetWard.Regulated
open TorusSpace Filter Set
open scoped ContDiff Topology
set_option synthInstance.maxHeartbeats 230000
set_option maxHeartbeats 1050000

/-- All auxiliary masks live on the real line, even on the three-torus. -/
structure Pulse where
  val : ℝ → ℝ
  diff : ContDiff ℝ ∞ val
  off : ∀ t, 3 < |t| → val t = 0

namespace Pulse

def pull (p : Pulse) (u : R) : R :=
  ⟨fun x => p.val (eval x u),p.diff.comp (smooth u),
    fun i x => congrArg p.val (periodic u i x)⟩

@[simp] theorem eval_pull (p : Pulse) (u : R) (x : Point) :
    eval x (p.pull u) = p.val (eval x u) := rfl

def times (p : Pulse) : Pulse where
  val t := t * p.val t
  diff := contDiff_id.mul p.diff
  off t h := by rw [p.off _ h,mul_zero]

theorem times_pull (p : Pulse) (u : R) : p.times.pull u = u * p.pull u := by
  apply eval_ext
  intro x
  rw [map_mul]
  rfl

def mark : Pulse where
  val t := Real.smoothTransition (t+1) - Real.smoothTransition t
  diff := Real.smoothTransition.contDiff.comp (contDiff_id.add contDiff_const)
    |>.sub Real.smoothTransition.contDiff
  off t h := by
    rcases lt_abs.mp h with h|h
    · rw [Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ t+1),
        Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ t),sub_self]
    · rw [Real.smoothTransition.zero_of_nonpos (by linarith : t+1 ≤ 0),
        Real.smoothTransition.zero_of_nonpos (by linarith : t ≤ 0),sub_self]

theorem mark_on {t : ℝ} (h : mark.val t ≠ 0) : |t| ≤ 1 := by
  by_contra! hn
  apply h
  change Real.smoothTransition (t+1) - Real.smoothTransition t = 0
  rcases lt_abs.mp hn with g|g
  · rw [Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ t+1),
      Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ t),sub_self]
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith : t+1 ≤ 0),
      Real.smoothTransition.zero_of_nonpos (by linarith : t ≤ 0),sub_self]

def wide : Pulse where
  val t := Real.smoothTransition (9-t^2)
  diff := Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_id.pow 2))
  off t h := Real.smoothTransition.zero_of_nonpos (by nlinarith [sq_abs t])

theorem wide_full {t : ℝ} (h : |t| ≤ 5/2) : wide.val t = 1 :=
  Real.smoothTransition.one_of_one_le (by nlinarith [sq_abs t,abs_nonneg t])

def bridge : Pulse where
  val t := Real.smoothTransition (4-t^2)
  diff := Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_id.pow 2))
  off t h := Real.smoothTransition.zero_of_nonpos (by nlinarith [sq_abs t])

theorem bridge_full {t : ℝ} (h : |t| ≤ 3/2) : bridge.val t = 1 :=
  Real.smoothTransition.one_of_one_le (by nlinarith [sq_abs t,abs_nonneg t])

theorem bridge_on {t : ℝ} (h : bridge.val t ≠ 0) : |t| ≤ 2 := by
  by_contra! hn
  exact h (Real.smoothTransition.zero_of_nonpos (by nlinarith [sq_abs t]))

end Pulse

def zoom (h : R) (N j : ℕ) : R :=
  (N:ℝ) • h + ((N:ℝ) - (j:ℝ)) • (1:R)

theorem zoom_eval (h : R) (N j : ℕ) (x : Point) :
    eval x (zoom h N j) = (N:ℝ)*(eval x h+1)-j := by
  rw [zoom,map_add,map_smul,map_smul,map_one,smul_eq_mul,smul_eq_mul]
  ring

theorem coord_range {h : R} (hh : Coord h) (x : Point) : |eval x h| ≤ 1 := by
  cases hh with
  | sin => exact Real.abs_sin_le_one _
  | cos => exact Real.abs_cos_le_one _

theorem partition {h : R} (hh : Coord h) (N : ℕ) :
    ∑ j ∈ Finset.range (2*N+1), Pulse.mark.pull (zoom h N j) = (1:R) := by
  apply eval_ext
  intro x
  rw [map_sum,map_one]
  let b (j : ℕ) := Real.smoothTransition ((N:ℝ)*(eval x h+1)-j+1)
  have e (j : ℕ) : eval x (Pulse.mark.pull (zoom h N j)) = b j - b (j+1) := by
    rw [Pulse.eval_pull,zoom_eval]
    have he : (N:ℝ)*(eval x h+1)-((j+1:ℕ):ℝ)+1 = N*(eval x h+1)-j := by push_cast; ring
    simp only [b,he]
    rfl
  simp_rw [e]
  rw [Finset.sum_range_sub',show b 0 = 1 from ?_,show b (2*N+1) = 0 from ?_,sub_zero]
  · apply Real.smoothTransition.zero_of_nonpos
    push_cast
    nlinarith [(abs_le.mp (coord_range hh x)).2]
  · apply Real.smoothTransition.one_of_one_le
    push_cast
    nlinarith [(abs_le.mp (coord_range hh x)).1]

/-- A strong separation stated directly on cozero sets, with a strict gap. -/
def Apart (f g : R) : Prop :=
  ∃ (u : R) (r t : ℝ), r < t ∧
    (∀ x, eval x f ≠ 0 → |eval x u| ≤ r) ∧
    (∀ x, eval x g ≠ 0 → t ≤ |eval x u|)

theorem Apart.disjoint {f g : R} (h : Apart f g) :
    Disjoint (tsupport (fun x => eval x f)) (tsupport (fun x => eval x g)) := by
  obtain ⟨u,r,t,hrt,hf,hg⟩ := h
  have h₁ : tsupport (fun x => eval x f) ⊆ {x | |eval x u| ≤ r} :=
    closure_minimal (fun x hx => hf x hx)
      (isClosed_le (smooth u).continuous.abs continuous_const)
  have h₂ : tsupport (fun x => eval x g) ⊆ {x | t ≤ |eval x u|} :=
    closure_minimal (fun x hx => hg x hx)
      (isClosed_le continuous_const (smooth u).continuous.abs)
  exact Set.disjoint_left.mpr fun _ x y => hrt.not_ge (le_trans (h₂ y) (h₁ x))

#print axioms partition
#print axioms Apart.disjoint
end ADM.Quantum.JetWard.Regulated
