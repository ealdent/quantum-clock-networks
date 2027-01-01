import SliceFamilyCut

/-! # A finite measurable real grid and the compact family index -/
noncomputable section
namespace ADM.Slice.Mesh
open MeasureTheory Set
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3400
set_option maxHeartbeats 1000000

structure Grid (T δ : ℝ) where
  n : ℕ
  value : Fin n → ℝ
  cell : ℝ → Fin n
  measurable : Measurable cell
  bound : ∀ i, |value i| ≤ T
  error : ∀ z : ℝ, |z| ≤ T → |value (cell z) - z| ≤ δ

variable {T δ : ℝ}

/-- Uniform bins, using the lower endpoint as representative. Outside the
calibrated interval, the index saturates at the nearest extreme bin. -/
def uniform (hT : 0 < T) (hd : 0 < δ) : Grid T δ where
  n := ⌊2*T/δ⌋₊ + 1
  value i := -T + (i.val : ℝ)*δ
  cell z := ⟨min ⌊(z+T)/δ⌋₊ ⌊2*T/δ⌋₊, Nat.lt_succ_of_le (min_le_right _ _)⟩
  measurable := by
    apply Monotone.measurable
    intro x y h
    change min ⌊(x+T)/δ⌋₊ ⌊2*T/δ⌋₊ ≤ min ⌊(y+T)/δ⌋₊ ⌊2*T/δ⌋₊
    exact min_le_min (Nat.floor_mono (div_le_div_of_nonneg_right
      (add_le_add h (le_refl T)) hd.le)) le_rfl
  bound := by
    intro i
    have hi : (i.val : ℝ) ≤ 2*T/δ :=
      (Nat.cast_le.mpr (Nat.le_of_lt_succ i.isLt)).trans (Nat.floor_le (by positivity))
    exact abs_le.mpr ⟨le_add_of_nonneg_right (by positivity),
      by linarith only [(le_div_iff₀ hd).mp hi]⟩
  error := by
    intro z hz
    obtain ⟨hl,hu⟩ := abs_le.mp hz
    have he : ⌊(z+T)/δ⌋₊ ≤ ⌊2*T/δ⌋₊ :=
      Nat.floor_mono (div_le_div_of_nonneg_right (by linarith) hd.le)
    dsimp only
    rw [min_eq_left he]
    have h₁ := (le_div_iff₀ hd).mp (Nat.floor_le (div_nonneg
      (show 0 ≤ z+T by linarith) hd.le))
    have h₂ := (div_lt_iff₀ hd).mp (Nat.lt_floor_add_one ((z+T)/δ))
    exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem uniform_size (hT : 0 < T) (hd : 0 < δ) :
    (uniform hT hd).n = ⌊2*T/δ⌋₊ + 1 := rfl

theorem exists_grid (hT : 0 < T) (hd : 0 < δ) : Nonempty (Grid T δ) :=
  ⟨uniform hT hd⟩

namespace Grid

/-- A finite sample of the compact label, valid even on the tails. -/
def sample (g : Grid (2*T) δ) (η : ℝ) : Fin g.n := g.cell (Family.index T η)

theorem sample_measurable (g : Grid (2*T) δ) : Measurable g.sample :=
  g.measurable.comp (Family.index_continuous T).measurable

theorem sample_mem (g : Grid (2*T) δ) (i : Fin g.n) : g.value i ∈ Family.band T :=
  abs_le.mp (g.bound i)

theorem sample_error (g : Grid (2*T) δ) (hT : 0 < T) (η : ℝ) :
    |g.value (g.sample η) - Family.index T η| ≤ δ :=
  g.error _ (abs_le.mpr (Family.index_mem hT η))

theorem sample_cell (g : Grid (2*T) δ) {η : ℝ} (hη : |η| ≤ 2*T) :
    g.sample η = g.cell η := by
  rw [sample,Family.index,Fiber.clipped_eq hη]

end Grid

#print axioms uniform
#print axioms exists_grid
#print axioms Grid.sample_measurable
#print axioms Grid.sample_error
end ADM.Slice.Mesh
