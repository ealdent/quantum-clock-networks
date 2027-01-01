import ModularTime.AreaLawFloor

/-! The rescaled resource problem. The inner variable is restricted only by the
outer one, and neither extremum is assumed attained. -/
noncomputable section
namespace ModularTime.Gowdy.HistoryReader.Shift
open Real Set
open scoped InnerProductSpace
set_option maxHeartbeats 1550000

def balance (z t : ℝ) := (t+z^2/t)/2

def payoff (D : ℝ → ℝ) (b u t : ℝ) :=
  balance (D (u/t)) t - balance b u

def innerValue (D : ℝ → ℝ) (b u : ℝ) := sInf (payoff D b u '' Ici u)

def value (D : ℝ → ℝ) (b : ℝ) := sSup (innerValue D b '' Ioi 0)

variable {D : ℝ → ℝ} {z t u b : ℝ}

theorem balance_sq (z : ℝ) (ht : 0 < t) :
    balance z t = z+(t-z)^2/(2*t) := by
  unfold balance
  field_simp
  ring

theorem balance_le (z : ℝ) (ht : 0 < t) : z ≤ balance z t := by
  rw [balance_sq z ht]
  exact le_add_of_nonneg_right (by positivity)

theorem balance_nonneg (z : ℝ) (ht : 0 < t) : 0 ≤ balance z t := by
  unfold balance
  positivity

theorem balance_self (ht : 0 < t) : balance t t = t := by
  rw [balance_sq _ ht]
  simp

theorem inner_le (D : ℝ → ℝ) (b : ℝ) (hu : 0 < u) (ht : u ≤ t) :
    innerValue D b u ≤ payoff D b u t := by
  apply csInf_le _ (mem_image_of_mem _ ht)
  refine ⟨-balance b u,?_⟩
  rintro _ ⟨x,hx,rfl⟩
  exact neg_le_sub_iff_le_add.mpr (by
    linarith only [balance_nonneg (D (u/x)) (hu.trans_le hx)])

theorem inner_ge {L : ℝ} (h : ∀ t, u ≤ t → L ≤ payoff D b u t) :
    L ≤ innerValue D b u := by
  apply le_csInf ((nonempty_Ici (a:=u)).image _)
  rintro _ ⟨t,ht,rfl⟩
  exact h t ht

theorem value_le {U : ℝ} (h : ∀ u, 0 < u → innerValue D b u ≤ U) :
    value D b ≤ U := by
  apply csSup_le ((nonempty_Ioi (a:=(0:ℝ))).image _)
  rintro _ ⟨u,hu,rfl⟩
  exact h u hu

theorem inner_weight (hu : 0 < u) :
    payoff D b u u = ((D 1)^2-b^2)/(2*u) := by
  rw [payoff,div_self hu.ne',balance,balance]
  field_simp
  ring

theorem inner_test (D : ℝ → ℝ) (b : ℝ) (hu : 0 < u) :
    innerValue D b u ≤ ((D 1)^2-b^2)/(2*u) :=
  (inner_le D b hu le_rfl).trans_eq (inner_weight hu)

end ModularTime.Gowdy.HistoryReader.Shift
