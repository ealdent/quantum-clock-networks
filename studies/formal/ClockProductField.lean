import Formal.ClockPointerField

/-!
Zero local penalties force the two registers to have their prescribed
product state, even if the underlying clock energy is degenerate. The
proof never divides by every setting weight. Clamped settings work.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Notebook
open Bell

variable {X : Type} [Fintype X]

variable (L R : Ket Label)
def preparation (u : Vector X) : Joint X := fun i j => (L.amp i * R.amp j) • u
variable (u : Vector X) (w : Joint X)

theorem mass_prepared : total (preparation L R u) = weight u := by
  have p (v : Ket Label) : ∑ i, Complex.normSq (v.amp i) = 1 := v.unit
  simp only [total,preparation,scaled,map_mul,mul_assoc,← mul_sum,← sum_mul,p,one_mul]

theorem pinned : field L (preparation L R u) = 0 ∧
    field R (reflect (preparation L R u)) = 0 := by
  constructor <;> apply (field_zero ..).mpr <;> intro i k j <;>
    simp only [reflect,preparation,smul_smul] <;> congr 1 <;> ring

theorem factor (f : field L w = 0) (g : field R (reflect w) = 0)
    {i j : Label} (a : L.amp i ≠ 0) (b : R.amp j ≠ 0) :
    w = preparation L R ((L.amp i * R.amp j)⁻¹ • w i j) := by
  have l := (field_zero ..).mp f
  have r := (field_zero ..).mp g
  funext k m
  have e : (L.amp i*R.amp j) • w k m = (L.amp k*R.amp m) • w i j := by
    rw [mul_smul,show R.amp j • w k m = R.amp m • w k j from r j m k,
       smul_comm (L.amp i),l i k j,mul_smul,smul_comm (R.amp m)]
  rw [preparation,smul_comm (L.amp k*R.amp m),← e,inv_smul_smul₀ (mul_ne_zero a b)]

structure Law (X : Type) where
  value : Vector X → ℝ
  nn : ∀ z, 0 ≤ value z
  closed : ∀ z, value z = 0 → ∀ a : ℂ, value (a • z) = 0

variable (H : Law X)

def core := ∑ i, ∑ j, H.value (w i j)

omit [Fintype X] in
theorem core_nn : 0 ≤ core w H := sum_nonneg fun _ _ => sum_nonneg fun _ _ => H.nn _

omit [Fintype X] in
theorem core_zero : core w H = 0 ↔ ∀ i j, H.value (w i j) = 0 := by
  rw [core,sum_eq_zero_iff_of_nonneg (fun _ _ => sum_nonneg fun _ _ => H.nn _)]
  simp only [sum_eq_zero_iff_of_nonneg (fun _ _ => H.nn _),mem_univ,forall_const]

def bare := core w H + (field L w + field R (reflect w))

theorem bare_nn : 0 ≤ bare L R w H := add_nonneg (core_nn ..) (add_nonneg (field_nn ..) (field_nn ..))

theorem bare_ground : bare L R w H = 0 ↔ ∃ z, H.value z = 0 ∧ w = preparation L R z := by
  rw [bare,add_eq_zero_iff_of_nonneg (core_nn ..) (add_nonneg (field_nn ..) (field_nn ..)),
    core_zero,add_eq_zero_iff_of_nonneg (field_nn ..) (field_nn ..)]
  constructor
  · rintro ⟨k,f,g⟩
    obtain ⟨i,a⟩ := L.start
    obtain ⟨j,b⟩ := R.start
    exact ⟨_,H.closed _ (k i j) _,factor L R w f g a b⟩
  rintro ⟨z,k,rfl⟩
  exact ⟨fun _ _ => H.closed z k _,pinned L R z⟩

end ClockNetwork.Notebook
