import SliceLinearSharpProducts
import SliceAccuracyTests

/-! # Exact physical pulse residual on any family with a repeated label -/
noncomputable section
namespace ADM.Slice.Accuracy.Duplicate
open Pair Cone
open scoped InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 330000
set_option synthInstance.maxSize 3700
set_option maxHeartbeats 1500000

variable {u ε : ℝ}

variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {F : ι → Frame} {a b c : ι}

/-- Three occupied slots. All other outcomes have zero effect. -/
def slots (a b c : ι) : Idx → ι
  | none => a
  | some true => b
  | some false => c

abbrev padded (a b c : ι) (hu : 0 < u) (hs : u ≤ 1/2) : Device ι :=
  groupDevice (device hu hs) (slots a b c)

theorem padded_a (hu : 0 < u) (hs : u ≤ 1/2) (hab : a ≠ b) (hac : a ≠ c) :
    (padded a b c hu hs).effect a = A u := by
  change (∑ j with slots a b c j = a,effect u j) = _
  rw [Finset.sum_filter,Fintype.sum_option,Fintype.sum_bool]
  simp [slots,effect,Ne.symm hab,Ne.symm hac]

theorem padded_b (hu : 0 < u) (hs : u ≤ 1/2) (hab : a ≠ b) (hbc : b ≠ c) :
    (padded a b c hu hs).effect b = B u true := by
  change (∑ j with slots a b c j = b,effect u j) = _
  rw [Finset.sum_filter,Fintype.sum_option,Fintype.sum_bool]
  simp [slots,effect,hab,Ne.symm hbc]

/-- All dependence on the chosen probes is in this real prefactor. -/
def amplitude (T : Test F) (a b : ι) : ℝ := raw T (a,b) + raw T (b,a)

theorem test_eq (hu : 0 < u) (hs : u ≤ 1/2)
    (hdup : Label F b = Label F c) (hdiff : Label F a ≠ Label F b)
    (T : Test F) :
    action (padded a b c hu hs).effect (raw T) =
      (amplitude T a b : ℂ) • (A u * (B u true + B u false)) := by
  have hac : a ≠ c := fun h => hdiff ((congrArg (Label F) h).trans hdup.symm)
  let s : ι → ι := fun i => if i = c then b else i
  have hL (i : ι) : Label F i = Label F (id (s i)) := by
    by_cases h : i = c
    · simpa [s,h] using hdup.symm
    simp [s,h]
  let U : Test (representatives F id) := ⟨T.z,fun _ => T.hz,T.k,T.m⟩
  have he (i j : ι) : raw T (i,j) = raw T (s i,s j) := raw_ungroup hL U i j
  have h₁ : raw T (a,c) = raw T (a,b) := by simpa [s,hac] using he a c
  have h₂ : raw T (c,a) = raw T (b,a) := by simpa [s,hac] using he c a
  have h₃ : raw T (b,c) = 0 := by simpa [s,raw_diag] using he b c
  have h₄ : raw T (c,b) = 0 := by simpa [s,raw_diag] using he c b
  refine (action_grouped (device hu hs) (slots a b c) (raw T)).trans ?_
  change (∑ i, ∑ j, ((raw T (slots a b c i,slots a b c j)):ℂ) •
    (effect u i * effect u j)) = _
  simp only [Fintype.sum_option,Fintype.sum_bool,slots,effect,raw_diag,h₁,h₂,h₃,h₄,
    Complex.ofReal_zero,zero_smul,add_zero,zero_add]
  rw [amplitude,Complex.ofReal_add,add_smul,← smul_add,← mul_add,← smul_add,← add_mul,
    grouped_product,grouped_reverse]

theorem test_bound (hu : 0 < u) (hs : u ≤ 1/2)
    (hdup : Label F b = Label F c) (hdiff : Label F a ≠ Label F b)
    (T : Test F) :
    ‖action (padded a b c hu hs).effect (raw T)‖ ≤ |amplitude T a b| * u^2 := by
  rw [test_eq hu hs hdup hdiff,norm_smul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (grouped_small hu hs) (abs_nonneg _)

#print axioms padded_a
#print axioms padded_b
#print axioms test_eq
#print axioms test_bound
end ADM.Slice.Accuracy.Duplicate
