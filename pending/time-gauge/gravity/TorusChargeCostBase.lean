import TorusChargeEscapeWitness
import TorusChargeTight

/-! # The Euclidean transportation cost of neutral localization -/
noncomputable section
namespace ADM.Quantum.AntiWick.Infinite.Packet.Cost
open Filter MeasureTheory Set
open scoped Topology Real BigOperators ComplexConjugate InnerProductSpace ENNReal
open LatticeCharge (Site)
open TorusQuantum (Mode Occ)
open TorusSpace
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1150000

open Charge
variable {α β : Labels} {ψ : ℝ → ↥neutral}


/-- The five homogeneous modes carry zero translation frequency. -/
abbrev freq : AllMode → ℝ := powerWeight 0

theorem freq_nonneg (i : AllMode) : 0 ≤ freq i := powerWeight_nonneg _ _

@[simp] theorem freq_hom (g : Fin 5) : freq (.inl g) = 0 := rfl
@[simp] theorem freq_wave (i : Site) (d : Bool) : freq (.inr (i,d)) = wave i := by
  simp [freq,powerWeight]

theorem component_le (j : I) (i : AllMode) : |component j i| ≤ freq i := by
  rcases i with g|⟨i,d⟩
  · simp [component]
  cases d <;> simpa [component] using axis_le_wave i j

def HasFirst (α : Labels) : Prop := Summable (fun i => ‖α i‖^2 * freq i)
def first (α : Labels) := ∑' i, ‖α i‖^2 * freq i
def flow (α : Labels) (j : I) := ∑' i, ‖α i‖^2 * component j i

def size (v : I → ℝ) : ℝ := Real.sqrt (∑ j, v j ^ 2)
def proj (d v : I → ℝ) : ℝ := ∑ j, d j * v j
def direction (v : I → ℝ) : I → ℝ := fun j => v j / size v

def minimum (α : Labels) := first α + size (flow α)

theorem first_nonneg (α : Labels) : 0 ≤ first α :=
  tsum_nonneg (fun _ => mul_nonneg (sq_nonneg _) (freq_nonneg _))

theorem size_nonneg (v : I → ℝ) : 0 ≤ size v := Real.sqrt_nonneg _

theorem minimum_nonneg (α : Labels) : 0 ≤ minimum α :=
  add_nonneg (first_nonneg α) (size_nonneg _)

theorem size_sq (v : I → ℝ) : size v ^ 2 = ∑ j, v j ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _))

theorem size_eq_zero {v : I → ℝ} : size v = 0 ↔ v = 0 := by
  constructor
  · intro h
    funext j
    have hb := Finset.single_le_sum (f:=fun j => v j^2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ j)
    rw [← size_sq,h] at hb
    exact sq_eq_zero_iff.mp (le_antisymm (by simpa using hb) (sq_nonneg _))
  rintro rfl
  simp [size]

theorem direction_le (v : I → ℝ) : size (direction v) ≤ 1 := by
  apply le_of_sq_le_sq _ zero_le_one
  rw [size_sq]
  simp only [direction,div_pow,← Finset.sum_div,← size_sq]
  by_cases hv : size v = 0
  · simp [hv]
  rw [div_self (pow_ne_zero 2 hv),one_pow]

theorem direction_eq (v : I → ℝ) : proj (direction v) v = size v := by
  simp only [proj,direction,div_mul_eq_mul_div,← sq,← Finset.sum_div,← size_sq]
  by_cases hv : size v = 0
  · simp [hv]
  rw [sq,mul_div_cancel_right₀ _ hv]

theorem proj_bound {d : I → ℝ} (hd : size d ≤ 1) (v : I → ℝ) :
    |proj d v| ≤ size v := by
  apply le_of_sq_le_sq _ (size_nonneg v)
  rw [sq_abs]
  have hs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ d v
  rw [← size_sq,← size_sq] at hs
  exact hs.trans (mul_le_of_le_one_left (sq_nonneg _)
    (pow_le_one₀ (size_nonneg d) hd))

theorem size_component (i : AllMode) : size (fun j => component j i) = freq i := by
  rcases i with g|⟨i,d⟩
  · simp [size,component]
  cases d <;> simp [component,size,wave,Charge.wave,LatticeTT.freq,LatticeTT.freqSq]

def tilt (d : I → ℝ) (i : AllMode) := freq i + proj d (fun j => component j i)

theorem tilt_nonneg {d : I → ℝ} (hd : size d ≤ 1) (i : AllMode) : 0 ≤ tilt d i := by
  have h := (proj_bound hd (fun j => component j i)).trans_eq (size_component i)
  exact neg_le_iff_add_nonneg'.mp (abs_le.mp h).1

#print axioms direction_eq
#print axioms tilt_nonneg

end ADM.Quantum.AntiWick.Infinite.Packet.Cost
