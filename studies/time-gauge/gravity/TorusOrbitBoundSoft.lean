import TorusOrbitBoundWindow

/-! # Binary smooth upper approximation to minimum -/
noncomputable section
namespace ADM.Quantum.Osgood
open Filter Set MeasureTheory
open scoped Topology Uniformity InnerProductSpace ComplexConjugate
open AntiWick (Fock Invariant turn)
open AntiWick.Infinite (AllMode neutral component End)
open AntiWick.Infinite.Packet (Labels Localized Initialized)
open TorusAtlas (Atlas Ball Coord)
open TorusAtlas.Clip (Window)
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1100000
variable {F G U : ℝ → Detector} {T D C a s c : ℝ}
  {β : ScaleTT.Frame} {ρ : TorusQuantum.Width} {u : Atlas s c}
  {w : Window u a} {α : ℝ → Labels} {ψ : ℝ → ↥neutral}

open Real (exp log)
open AntiWick.Infinite (embed)
open LatticeCharge (Site)
open TorusQuantum (Mode)
variable {A ε η δ b t : ℝ} {R S : Finset Site}

variable {x y u₁ u₂ x' y' : ℝ}
open scoped ContDiff


def gap (δ x y : ℝ) := Real.sqrt ((x-y)^2 + δ^2)
def soft (δ x y : ℝ) := (x+y+δ-gap δ x y)/2
def share (δ x y : ℝ) := (1-(x-y)/gap δ x y)/2

theorem gap_sq (δ x y : ℝ) : gap δ x y ^ 2 = (x-y)^2 + δ^2 :=
  Real.sq_sqrt (by positivity)

theorem gap_diff (δ x y : ℝ) : |x-y| ≤ gap δ x y := by
  unfold gap
  exact Real.le_sqrt_of_sq_le (by rw [sq_abs]; exact le_add_of_nonneg_right (sq_nonneg _))

theorem gap_base (δ x y : ℝ) : δ ≤ gap δ x y :=
  Real.le_sqrt_of_sq_le (le_add_of_nonneg_left (sq_nonneg _))

theorem soft_window (hd : 0 < δ) (x y : ℝ) :
    min x y ≤ soft δ x y ∧ soft δ x y ≤ min x y + δ := by
  have h := gap_diff δ x y
  have h' : gap δ x y ≤ |x-y|+δ := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [gap_sq,add_sq,sq_abs]
    nlinarith [abs_nonneg (x-y)]
  rw [soft,min_def]
  split
  next hxy => rw [abs_of_nonpos (sub_nonpos.mpr hxy)] at h h'; constructor <;> linarith
  next hxy => rw [abs_of_pos (sub_pos.mpr (not_le.mp hxy))] at h h'; constructor <;> linarith

theorem share_range (hd : 0 < δ) (x y : ℝ) :
    0 ≤ share δ x y ∧ share δ x y ≤ 1 := by
  have h := hd.trans_le (gap_base δ x y)
  have e : |(x-y)/gap δ x y| ≤ 1 := by
    rw [abs_div,abs_of_pos h]
    exact (div_le_one h).mpr (gap_diff _ _ _)
  rw [abs_le] at e
  unfold share
  constructor <;> linarith

/-- The derivative-weighted average of the inputs is below the replacement
itself. Consequently no extra transport budget is consumed. -/
theorem share_below (hd : 0 < δ) (x y : ℝ) :
    share δ x y * x + (1-share δ x y) * y ≤ soft δ x y := by
  have h := hd.trans_le (gap_base δ x y)
  unfold share soft
  field_simp
  nlinarith only [gap_sq δ x y,mul_le_mul_of_nonneg_left (gap_base δ x y) hd.le]

private theorem gap_lip (hd : 0 < δ) (x y x' y' : ℝ) :
    |gap δ x y - gap δ x' y'| ≤ |x-x'|+|y-y'| := by
  have h : 0 < gap δ x y + gap δ x' y' :=
    add_pos (hd.trans_le (gap_base _ _ _)) (hd.trans_le (gap_base _ _ _))
  have sub_mul_add_eq_sub_sq (z w : ℝ) : (z-w)*(z+w) = z^2-w^2 := by ring
  apply le_of_mul_le_mul_right _ h
  rw [← abs_of_pos h,← abs_mul,sub_mul_add_eq_sub_sq,gap_sq,gap_sq,add_sub_add_right_eq_sub,
    ← sub_mul_add_eq_sub_sq,abs_mul,abs_of_pos h]
  have he : |x-y-(x'-y')| ≤ |x-x'|+|y-y'| := by
    rw [show x-y-(x'-y') = x-x'-(y-y') by ring]; exact abs_sub _ _
  exact mul_le_mul he ((abs_add_le _ _).trans
    (add_le_add (gap_diff _ _ _) (gap_diff _ _ _))) (abs_nonneg _) (by positivity)

theorem soft_lip (hd : 0 < δ) (x y x' y' : ℝ) :
    |soft δ x y - soft δ x' y'| ≤ |x-x'|+|y-y'| := by
  have h := abs_le.mp (gap_lip hd x y x' y')
  unfold soft
  rw [abs_le]
  constructor <;> linarith [le_abs_self (x-x'),le_abs_self (y-y'),neg_le_abs (x-x'),neg_le_abs (y-y')]

#print axioms share_below
#print axioms soft_lip
end ADM.Quantum.Osgood
