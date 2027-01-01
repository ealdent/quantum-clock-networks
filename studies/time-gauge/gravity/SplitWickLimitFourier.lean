import SplitWickLimitFrame
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Data.ZMod.ValMinAbs
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! # Exact real Fourier samples and their discrete orthogonality

Use the real Hartley basis. The pair indexed by k and -k is the
orthogonal transformation of the normalized cosine and sine pair. This gives
one real mode for every signed frequency, including one zero mode.
-/
noncomputable section
namespace ADM.SplitWick.Wave.Cube
open scoped Real ComplexConjugate
set_option maxHeartbeats 700000

abbrev Site (n : ℕ) := Fin 3 → ZMod n
abbrev Frequency := Fin 3 → ℤ
abbrev Point := Fin 3 → ℝ

def cas (t : ℝ) : ℝ := Real.cos t + Real.sin t

def wave (x : Point) (k : Frequency) : ℝ := ∏ i, cas (k i * x i)

def angle {n : ℕ} (x : ZMod n) : ℝ := 2 * π * x.val / n

def point {n : ℕ} (x : Site n) : Point := fun i => angle (x i)

def axis (n : ℕ) [NeZero n] : Finset ℤ :=
  Finset.univ.image (ZMod.valMinAbs : ZMod n → ℤ)

def modes (n : ℕ) [NeZero n] : Finset Frequency :=
  Fintype.piFinset (fun _ : Fin 3 => axis n)

variable {n : ℕ} [NeZero n]

theorem mem_axis (k : ℤ) : k ∈ axis n ↔ -(n:ℤ) < 2*k ∧ 2*k ≤ n := by
  rw [axis,Finset.mem_image]
  constructor
  · rintro ⟨x,_,rfl⟩
    rw [mul_comm]
    exact x.valMinAbs_mem_Ioc
  intro h
  rw [mul_comm] at h
  exact ⟨k,Finset.mem_univ _,(ZMod.valMinAbs_spec _ _).mpr ⟨rfl,h⟩⟩

theorem mem_modes (k : Frequency) :
    k ∈ modes n ↔ ∀ i, -(n:ℤ) < 2*k i ∧ 2*k i ≤ n := by
  simp only [modes,Fintype.mem_piFinset,mem_axis]

private def h (x k : ZMod n) : ℝ :=
  (ZMod.stdAddChar (k*x)).re + (ZMod.stdAddChar (k*x)).im

private theorem sample (x k : ZMod n) : cas (k.valMinAbs * angle x) = h x k := by
  have he : ZMod.stdAddChar (k*x) =
      Complex.exp (((k.valMinAbs * angle x : ℝ):ℂ) * Complex.I) := by
    have hcast : ((k.valMinAbs * (x.val:ℤ) : ℤ) : ZMod n) = k*x := by
      rw [Int.cast_mul,ZMod.coe_valMinAbs,Int.cast_natCast,ZMod.natCast_zmod_val]
    rw [←hcast,ZMod.stdAddChar_coe,angle]
    push_cast
    congr 1
    ring
  rw [h,he,Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im,cas]

private theorem h_mul (x y k : ZMod n) :
    h x k * h y k =
      (ZMod.stdAddChar (k*(x-y))).re + (ZMod.stdAddChar (k*(x+y))).im := by
  rw [h,h,mul_sub,mul_add k x y,sub_eq_add_neg,AddChar.map_add_eq_mul,AddChar.map_add_eq_mul,
    AddChar.map_neg_eq_conj]
  simp only [Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im]
  ring

private theorem char_sum (u : ZMod n) :
    (∑ k : ZMod n, ZMod.stdAddChar (k*u)) = if u = 0 then (n:ℂ) else 0 := by
  rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar n),ZMod.card]
  split <;> simp

theorem axis_orth (x y : ZMod n) :
    (∑ k ∈ axis n, cas (k * angle x) * cas (k * angle y)) =
      if x = y then (n:ℝ) else 0 := by
  rw [axis,Finset.sum_image ZMod.injective_valMinAbs.injOn]
  simp only [sample,h_mul,Finset.sum_add_distrib,←Complex.re_sum,←Complex.im_sum,char_sum,
    sub_eq_zero]
  split_ifs <;> simp

theorem orth (x y : Site n) :
    (∑ k ∈ modes n, wave (point x) k * wave (point y) k) =
      if x = y then (n:ℝ)^3 else 0 := by
  simp only [wave,point,←Finset.prod_mul_distrib,modes]
  rw [Finset.sum_prod_piFinset (axis n)
    (fun i k => cas (k * angle (x i)) * cas (k * angle (y i)))]
  simp only [axis_orth,Fintype.prod_ite_zero,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  simp [funext_iff]

#print axioms mem_axis
#print axioms mem_modes
#print axioms axis_orth
#print axioms orth
end ADM.SplitWick.Wave.Cube

namespace ADM.SplitWick.Wave.Cube
variable {n : ℕ} [NeZero n]

private theorem swap (x k : ZMod n) :
    cas (k.valMinAbs * angle x) = cas (x.valMinAbs * angle k) := by
  rw [sample,sample,h,h,mul_comm k x]

theorem axis_dual (k l : ℤ) (hk : k ∈ axis n) (hl : l ∈ axis n) :
    (∑ x : ZMod n, cas (k * angle x) * cas (l * angle x)) =
      if k = l then (n:ℝ) else 0 := by
  obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hk
  obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp hl
  have he := axis_orth a b
  rw [axis,Finset.sum_image ZMod.injective_valMinAbs.injOn] at he
  simp only [ZMod.injective_valMinAbs.eq_iff]
  rw [←he]
  exact Finset.sum_congr rfl fun x _ => congrArg₂ (· * ·) (swap x a) (swap x b)

/-- The activated wave vectors are also orthonormal for normalized grid mean. -/
theorem dual (k l : Frequency) (hk : k ∈ modes n) (hl : l ∈ modes n) :
    (∑ x : Site n, wave (point x) k * wave (point x) l) =
      if k = l then (n:ℝ)^3 else 0 := by
  rw [modes,Fintype.mem_piFinset] at hk hl
  simp only [wave,point,←Finset.prod_mul_distrib]
  rw [←Fintype.prod_sum (fun (i : Fin 3) (x : ZMod n) =>
    cas (k i * angle x) * cas (l i * angle x))]
  simp only [fun i => axis_dual (k i) (l i) (hk i) (hl i),Fintype.prod_ite_zero,
    Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  simp [funext_iff]

#print axioms axis_dual
#print axioms dual
end ADM.SplitWick.Wave.Cube
