import GowdySingleTape
import Mathlib.Tactic.Module

/-! # A finite binary instrument built out of unitary readouts

Each bit selects the sum or difference of the identity and one unitary,
divided by two. The branch maps act on a single input space. Their
squared norms sum to the input's squared norm even without commutativity. -/

noncomputable section
namespace ADM.Gowdy.Binary
open Filter
open scoped Topology
set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 2200

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The signs recorded by the two ports. -/
def sign (b : Bool) : ℝ := if b then 1 else -1

/-- The unnormalized branch at a single site. -/
def port (V : H ≃ₗᵢ[ℂ] H) (b : Bool) : H →L[ℂ] H :=
  (1/2 : ℝ) • (1 + sign b • V.toLinearIsometry.toContinuousLinearMap)

theorem port_apply (V : H ≃ₗᵢ[ℂ] H) (b : Bool) (x : H) :
    port V b x = (1/2 : ℝ) • (x + sign b • V x) := rfl

theorem port_true (V : H ≃ₗᵢ[ℂ] H) (x : H) :
    port V true x = (1/2 : ℝ) • (x + V x) := by
  simp [port_apply, sign]

theorem port_false (V : H ≃ₗᵢ[ℂ] H) (x : H) :
    port V false x = (1/2 : ℝ) • (x - V x) := by
  simp [port_apply, sign, sub_eq_add_neg]

private theorem half_pair (u v : H) :
    ‖(1/2 : ℝ) • (u + v)‖^2 + ‖(1/2 : ℝ) • (u - v)‖^2 =
      (‖u‖^2 + ‖v‖^2)/2 := by
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
  linarith only [parallelogram_law_with_norm ℂ u v]

theorem port_unit (V : H ≃ₗᵢ[ℂ] H) (x : H) :
    ∑ b, ‖port V b x‖^2 = ‖x‖^2 := by
  rw [Fintype.sum_bool, port_true, port_false, half_pair, LinearIsometryEquiv.norm_map]
  ring

/-- The symmetric part of the readout. -/
def part (V : H ≃ₗᵢ[ℂ] H) : H →L[ℂ] H :=
  (1/2 : ℝ) • (V.toLinearIsometry.toContinuousLinearMap +
    V.symm.toLinearIsometry.toContinuousLinearMap)

/-- The antisymmetric part accounts for the additional variance. -/
def skew (V : H ≃ₗᵢ[ℂ] H) : H →L[ℂ] H :=
  (1/2 : ℝ) • (V.toLinearIsometry.toContinuousLinearMap -
    V.symm.toLinearIsometry.toContinuousLinearMap)

theorem part_apply (V : H ≃ₗᵢ[ℂ] H) (x : H) :
    part V x = (1/2 : ℝ) • (V x + V.symm x) := rfl

theorem skew_apply (V : H ≃ₗᵢ[ℂ] H) (x : H) :
    skew V x = (1/2 : ℝ) • (V x - V.symm x) := rfl

theorem part_skew (V : H ≃ₗᵢ[ℂ] H) (x : H) :
    ‖part V x‖^2 + ‖skew V x‖^2 = ‖x‖^2 := by
  rw [part_apply, skew_apply, half_pair, LinearIsometryEquiv.norm_map,
    LinearIsometryEquiv.norm_map]
  ring

/-- The two rotated copies of a displaced vector yield the exact variance increment. -/
theorem port_pair (V : H ≃ₗᵢ[ℂ] H) (x y : H) :
    ∑ b, ‖port V b (y + sign b • x)‖^2 = ‖y + part V x‖^2 + ‖skew V x‖^2 := by
  have h₁ : port V true (y + sign true • x) =
      (1/2 : ℝ) • ((y + V x) + (x + V y)) := by
    rw [port_true, show sign true = 1 from rfl, one_smul, map_add]
    congr 1
    abel
  have h₂ : port V false (y + sign false • x) =
      (1/2 : ℝ) • ((y + V x) - (x + V y)) := by
    rw [port_false, show sign false = -1 from rfl, neg_one_smul, map_add, map_neg]
    congr 1
    abel
  have h₃ : ‖x + V y‖ = ‖y + V.symm x‖ := by
    rw [← V.symm.norm_map (x + V y), map_add, V.symm_apply_apply, add_comm]
  rw [Fintype.sum_bool, h₁, h₂, half_pair, h₃, ← half_pair, part_apply, skew_apply]
  have ha : (1/2 : ℝ) • ((y + V x) + (y + V.symm x)) =
      y + (1/2 : ℝ) • (V x + V.symm x) := by module
  rw [ha, add_sub_add_left_eq_sub]

variable (U : ℕ → H ≃ₗᵢ[ℂ] H)

/-- Composed amplitudes, with bit i assigned to site i. -/
def branch : ∀ N : ℕ, (Fin N → Bool) → (H →L[ℂ] H)
  | 0, _ => 1
  | N+1, e => branch N (Fin.init e) * port (U N) (e (Fin.last N))

def append {N : ℕ} (b : Bool) (e : Fin N → Bool) : Fin (N+1) → Bool :=
  Fin.snoc (α := fun _ : Fin (N+1) => Bool) e b

theorem sum_append (N : ℕ) (f : (Fin (N+1) → Bool) → ℝ) :
    ∑ e, f e = ∑ b, ∑ e : Fin N → Bool, f (append b e) := by
  rw [← Equiv.sum_comp (Fin.snocEquiv (fun _ : Fin (N+1) => Bool)) f, Fintype.sum_prod_type]
  rfl

theorem branch_append (N : ℕ) (b : Bool) (e : Fin N → Bool) (x : H) :
    branch U (N+1) (append b e) x = branch U N e (port (U N) b x) := by
  simp only [branch, append, Fin.init_snoc, Fin.snoc_last, ContinuousLinearMap.mul_apply]

theorem branch_unit (N : ℕ) (x : H) : ∑ e, ‖branch U N e x‖^2 = ‖x‖^2 := by
  induction N generalizing x with
  | zero => simp only [Fintype.sum_unique, branch, ContinuousLinearMap.one_apply]
  | succ N ih =>
    rw [sum_append N]
    simp only [branch_append, ih, port_unit]

/-- One instrument on the original system with a finite vector of binary outputs. -/
def joint (N : ℕ) : Single.Instrument (Fin N → Bool) H where
  branch := branch U N
  unit := branch_unit U N

def score {N : ℕ} (e : Fin N → Bool) : ℝ := ∑ i, sign (e i)

theorem score_append {N : ℕ} (b : Bool) (e : Fin N → Bool) :
    score (append b e) = score e + sign b := by
  rw [score, Fin.sum_univ_castSucc]
  simp only [append, Fin.snoc_castSucc, Fin.snoc_last, score]

/-- Arithmetic mean of the recorded signs. -/
def read {N : ℕ} (e : Fin N → Bool) : ℝ := score e / N

/-- Arithmetic mean of the symmetric parts of the unitaries. -/
def mean (N : ℕ) : H →L[ℂ] H :=
  (N : ℝ)⁻¹ • ∑ i ∈ Finset.range N, part (U i)

theorem mean_apply (N : ℕ) (x : H) :
    mean U N x = (N : ℝ)⁻¹ • ∑ i ∈ Finset.range N, (1/2 : ℝ) • (U i x + (U i).symm x) := by
  simp only [mean, ContinuousLinearMap.smul_apply, ContinuousLinearMap.sum_apply, part_apply]

#print axioms sign
#print axioms port
#print axioms port_apply
#print axioms port_true
#print axioms port_false
#print axioms port_unit
#print axioms part
#print axioms skew
#print axioms part_apply
#print axioms skew_apply
#print axioms part_skew
#print axioms port_pair
#print axioms branch
#print axioms append
#print axioms sum_append
#print axioms branch_append
#print axioms branch_unit
#print axioms joint
#print axioms score
#print axioms score_append
#print axioms read
#print axioms mean
#print axioms mean_apply

end ADM.Gowdy.Binary
