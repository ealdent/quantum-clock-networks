import Formal.ClockWallFit
import Formal.ClockWallAccuracy

/-!
At each wall position retain the direction in the hidden color space.
Only the lengths of these vectors have to agree. Their gradients are
controlled on an n-cycle even if the full orbit is much longer.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Wall
open Token Circle Program Readout

variable {n q : ℕ} [NeZero n] [Fact (2 < n)] [NeZero q]

omit [NeZero n] [Fact (2 < n)] in
theorem polar (v : ZMod q → ℂ) :
    ∃ d : ZMod q → ℂ, weight d = 1 ∧ ∀ c, v c = radius v * d c := by
  by_cases k : weight v = 0
  · refine ⟨fun c => if c = 0 then 1 else 0,?_,?_⟩
    · simp [weight,apply_ite Complex.normSq]
    intro c
    have b := (sum_eq_zero_iff_of_nonneg (s:=univ)
      (f:=fun i => Complex.normSq (v i)) (fun _ _ => Complex.normSq_nonneg _)).mp k c (mem_univ c)
    simp [Complex.normSq_eq_zero.mp b,radius,k]
  have nz : radius v ≠ 0 := fun h => k (by rw [← radius_sq,h,map_zero])
  refine ⟨fun c => (radius v)⁻¹ * v c,?_,fun c => (mul_inv_cancel_left₀ nz (v c)).symm⟩
  rw [weight_scale,Complex.normSq_inv,radius_sq,inv_mul_cancel₀ k]

def lengths (v : Index n q → ℂ) (i : ZMod n) := radius (fun c => v (i,c))
def Aligned (d : Index n q → ℂ) := ∀ i, weight (fun c => d (i,c)) = 1

omit [Fact (2 < n)] in
theorem slopes (v : Index n q → ℂ) : weight (grad (lengths v)) ≤ kinetic v := by
  rw [kinetic,weight,weight,Fintype.sum_prod_type]
  refine sum_le_sum fun i _ => ?_
  have k := matching (fun c => v (i,c)) (fun c => v (i-1,c)) (Equiv.subRight 1)
  exact k

theorem choose_direction (v : Index n q → ℂ) :
    ∃ d, Aligned d ∧ ∃ a : ℂ, weight (fun r : Index n q => v r - a * d r) ≤
      max 1 (baseRate n)⁻¹ * kinetic v := by
  choose d hd k using fun i => polar (fun c => v (i,c))
  let a := avg (lengths v)
  refine ⟨fun r => d r.1 r.2,hd,a,?_⟩
  have t (i) : weight (fun c => v (i,c) - a * d i c) =
      Complex.normSq (lengths v i - a) := by
    have b : (fun c => v (i,c) - a * d i c) = fun c => (lengths v i - a) * d i c := by
      funext c; rw [sub_mul,← show v (i,c) = lengths v i * d i c from k i c]
    rw [b,weight_scale,hd,mul_one]
  rw [weight,Fintype.sum_prod_type]
  change (∑ i, weight (fun c => v (i,c) - a * d i c)) ≤ _
  simp only [t]
  exact (blank_variance _).trans (mul_le_mul (le_max_right ..) (slopes v)
    (positive _) (zero_le_one.trans (le_max_left ..)))

variable {B : Type} [Fintype B] (F : Board (graph n) B) (h : Program.Field (ZMod n))
variable (e : (n:ZMod q) ≠ 0) (u : Wave n q B)
include e

theorem aligned_fit : ∃ d : Index n q → ℂ, Aligned d ∧ ∃ a : ℂ,
    sqDistance u (history F h (fun r => a * d r)) ≤ amplification n * joint F h u := by
  obtain ⟨d,s,a,k⟩ := choose_direction (beta h u)
  exact ⟨d,s,a,fit F h e u _ (le_max_left ..) k⟩

end ClockNetwork.Wall
