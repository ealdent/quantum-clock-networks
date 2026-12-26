import Formal.ClockInterveneRegions

/-! Construct a minimal two-site positive block with a prescribed
complex entry. Combine two such blocks and a diagonal remainder. -/
noncomputable section
namespace ClockNetwork.Intervene.PairTest
open Sector Complex Finset
open scoped ComplexConjugate

def mag (z : ℂ) := (↑(Real.sqrt ‖z‖) : ℂ)
def lead (z : ℂ) := z / mag z

theorem mag_real (z : ℂ) : conj (mag z) = mag z := by simp [mag]

theorem norm_mag (z : ℂ) : ‖mag z‖ = Real.sqrt ‖z‖ := by
  simp [mag,abs_of_nonneg (Real.sqrt_nonneg _)]

theorem lead_mag (z : ℂ) : lead z * mag z = z := by
  by_cases e : z = 0
  · simp [lead,e]
  exact div_mul_cancel₀ _ (by exact ofReal_ne_zero.mpr (Real.sqrt_pos.2 (norm_pos_iff.mpr e)).ne')

theorem norm_lead (z : ℂ) : ‖lead z‖ = Real.sqrt ‖z‖ := by
  by_cases e : z = 0
  · simp [lead,e]
  have a := congrArg (fun c : ℂ => ‖c‖) (lead_mag z)
  dsimp only at a
  rw [norm_mul,norm_mag] at a
  exact mul_right_cancel₀ (Real.sqrt_pos.2 (norm_pos_iff.mpr e)).ne'
    (a.trans (Real.mul_self_sqrt (norm_nonneg z)).symm)

theorem conj_lead (z : ℂ) : lead z * conj (lead z) = (↑‖z‖ : ℂ) := by
  rw [mul_conj,normSq_eq_norm_sq,norm_lead,Real.sq_sqrt (norm_nonneg z)]

theorem sq_mag (z : ℂ) : mag z * mag z = (↑‖z‖ : ℂ) := by
  rw [mag,← ofReal_mul,Real.mul_self_sqrt (norm_nonneg z)]

variable {X : Type} [DecidableEq X]

def diagAt (p : X) (i j : X) : ℂ := if i = p ∧ j = p then 1 else 0

def offsetAt (p q : X) (i j : X) : ℂ := if i = p ∧ j = q then 1 else 0

def block (p q : X) (z : ℂ) : Table X :=
  fun i j => (↑‖z‖ : ℂ) * (diagAt p i j + diagAt q i j) +
    z * offsetAt p q i j + conj z * offsetAt q p i j

theorem diagAt_pos (p : X) : Positive (diagAt p) := by
  refine ⟨Unit,inferInstance,fun i _ => if i = p then 1 else 0,?_⟩
  intro i j
  by_cases h : i = p <;> by_cases k : j = p <;> simp [h,k,diagAt]

theorem block_pos {p q : X} (ne : p ≠ q) (z : ℂ) : Positive (block p q z) := by
  refine ⟨Unit,inferInstance,fun i _ => if i = p then lead z else if i = q then mag z else 0,?_⟩
  intro i j
  simp only [Fintype.sum_unique]
  have r := congrArg (⇑(conj : ℂ →+* ℂ)) (lead_mag z)
  rw [map_mul,mag_real,mul_comm] at r
  by_cases a : i = p <;> by_cases b : i = q <;>
    by_cases c : j = p <;> by_cases d : j = q <;>
    simp_all [block,diagAt,offsetAt,lead_mag,mag_real,conj_lead,sq_mag]

theorem block_mass [Fintype X] {p q : X} (ne : p ≠ q) (z : ℂ) :
    total (block p q z) = 2 * (↑‖z‖ : ℂ) := by
  have a (i : X) : offsetAt p q i i = 0 := if_neg (by rintro ⟨rfl,rfl⟩; contradiction)
  have b (i : X) : offsetAt q p i i = 0 := if_neg (by rintro ⟨rfl,rfl⟩; contradiction)
  simp [total,block,a,b,diagAt,← mul_sum,sum_add_distrib]
  ring

def build (p q r t : X) (z w : ℂ) : Table X :=
  block p q z + block r t w +
    fun i j => (↑(1-2*(‖z‖+‖w‖)) : ℂ) * diagAt p i j

theorem build_state [Fintype X] {p q r t : X} (a : p ≠ q) (b : r ≠ t)
    {z w : ℂ} (d : diamond z w) : State (build p q r t z w) := by
  unfold diamond at d
  constructor
  · have h : total (diagAt p) = 1 := by simp [total,diagAt]
    have f := block_mass a z
    have g := block_mass b w
    unfold total at *
    simp only [build,Pi.add_apply,sum_add_distrib,← mul_sum,f,g,h,ofReal_sub,
      ofReal_mul,ofReal_add,ofReal_one,ofReal_ofNat]
    ring
  exact plus_pos (plus_pos (block_pos a z) (block_pos b w))
    (scale_pos (diagAt_pos p) (by linarith))

end ClockNetwork.Intervene.PairTest
