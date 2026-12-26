import ClockFlow.MeterOutput
import ClockFlow.FluxProcess

/-! Each recorded outcome has its own Choi matrix. Its two
indices are input-output cells in that order. -/
noncomputable section
namespace ClockFlow.Meter
open Matrix Finset Flux
open scoped ComplexConjugate ComplexOrder

variable {I L O : Type*}

def gap (e : I → ℝ) (x : I × I) := e x.1 - e x.2

def am (K : Obs I) (x : I × I) := K x.2 x.1

def Definite (e : I → ℝ) (D : O → Double I) :=
  ∀ s x y, D s x y ≠ 0 → gap e x = gap e y

variable [Fintype L] [DecidableEq O]

def flagged (K : L → Obs I) (tag : L → O) (s : O) (l : L) (x : I × I) :=
  if tag l = s then am (K l) x else 0

def table (K : L → Obs I) (tag : L → O) (s : O) : Double I :=
  Matrix.of fun x y => ∑ l, flagged K tag s l x * conj (flagged K tag s l y)

theorem displayed (K : L → Obs I) (tag : L → O) (s : O) (x y : I × I) :
    table K tag s x y =
      ∑ l, if tag l = s then am (K l) x * conj (am (K l) y) else 0 := by
  apply sum_congr rfl
  intro l _
  by_cases t : tag l = s <;> simp [flagged,t]

theorem definite {K : L → Obs I} {e : I → ℝ} {cost : L → ℝ}
    (law : Simple e cost K) (tag : L → O) : Definite e (table K tag) := by
  intro s x y n
  by_contra t
  apply n
  rw [displayed]
  apply sum_eq_zero
  intro l _
  by_cases u : am (K l) x = 0
  · simp [u]
  by_cases v : am (K l) y = 0
  · simp [v]
  apply False.elim
  apply t
  unfold gap
  linarith [law l x.2 x.1 u,law l y.2 y.1 v]

variable [Fintype I]

theorem table_pos (K : L → Obs I) (tag : L → O) (s : O) :
    (table K tag s).PosSemidef := by
  let G : Matrix (I × I) L ℂ := Matrix.of fun x l => flagged K tag s l x
  suffices table K tag s = G * Gᴴ by rw [this]; exact posSemidef_self_mul_conjTranspose _
  ext i j : 1
  rfl

theorem table_action (K : L → Obs I) (tag : L → O) (s : O) (M : Obs I) :
    act (table K tag s) M = ∑ l, if tag l = s then K l * M * (K l)ᴴ else 0 := by
  ext i j : 1
  change (∑ a, ∑ b, table K tag s (a,i) (b,j) * M a b) = _
  simp only [displayed,sum_mul,Matrix.sum_apply]
  rw [sum_comm]
  simp_rw [sum_comm (s := (univ : Finset I)) (t := (univ : Finset L))]
  apply sum_congr rfl
  intro l _
  by_cases h : tag l=s
  · simp only [h,if_true,am,Matrix.mul_apply,sum_mul,conjTranspose_apply,starRingEnd_apply]
    apply sum_congr rfl
    intro b _
    apply sum_congr rfl
    intro a _
    ring
  simp [h]

variable [Fintype O] [DecidableEq I]
def Normal (D : O → Double I) :=
  ∀ i j, (∑ s, ∑ a, D s (i,a) (j,a)) = (1 : Obs I) i j

theorem complete_iff (K : L → Obs I) (tag : L → O) : Complete K ↔ Normal (table K tag) := by
  have r (i j : I) : (∑ s, ∑ a, table K tag s (i,a) (j,a)) =
      (∑ l, (K l)ᴴ * K l) j i := by
    simp only [displayed,am]
    rw [sum_comm]
    apply Eq.trans (b := ∑ a, ∑ l, K l a i * conj (K l a j))
    · apply sum_congr rfl
      intro a _
      rw [sum_comm]
      simp
    rw [sum_comm]
    simp [Matrix.sum_apply,Matrix.mul_apply,mul_comm]
  constructor
  · intro h i j
    rw [r,h]
    simp [one_apply,eq_comm]
  intro n
  ext i j : 1
  rw [← r,n]
  simp [one_apply,eq_comm]

end ClockFlow.Meter
