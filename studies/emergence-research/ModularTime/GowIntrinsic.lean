import ModularTime.GowPosition
import ModularTime.GowBit

noncomputable section
namespace ModularTime.Gowdy
open Real Set Filter
open scoped Topology
variable {s t h a b : ℝ}
variable {A B : ℕ → ℝ} {L : ℝ}

theorem close.coefficient (v : close A B)
    (l : Tendsto (fun n => (A n-B n)/(tick n)^2) atTop (𝓝 L)) : L=0 := by
  by_contra n
  have m : 0 < L^2 := sq_pos_of_ne_zero n
  have r := (l.pow 2).eventually (lt_mem_nhds (half_lt_self m))
  unfold close finiteCost at v
  apply no_tick
  apply Summable.of_norm_bounded_eventually_nat (v.mul_left ((L^2/2)⁻¹))
  filter_upwards [r] with i p
  have a := tick_pos i
  rw [Real.norm_eq_abs,abs_of_pos a,le_inv_mul_iff₀ (by positivity)]
  apply (mul_le_mul_of_nonneg_right (le_of_lt p) a.le).trans_eq
  field_simp

theorem zero_contrast (p : 0 < s) (r : 0 < t) (c : contrast s t=0) : s=t := by
  unfold contrast at c
  have h : (t⁻¹)^2=(s⁻¹)^2 := by linarith
  exact (inv_injective ((sq_eq_sq₀ (inv_pos.mpr r).le (inv_pos.mpr p).le).mp h)).symm

theorem unique_coordinate (p : 0 < s) (r : 0 < t)
    (a : close A (base s)) (b : close A (base t)) : s=t :=
  zero_contrast p r ((a.flip.trans b).coefficient (base_scaled p r))

theorem bit_scaled (p : 0 < s) (r : 0 < t) :
    Tendsto (fun n => (bit (base s n)-bit (base t n))/(tick n)^2) atTop
      (𝓝 (exp (-1)*contrast s t)) := by
  apply ((gain_limit (base_limit s) (base_limit t)).mul (base_scaled p r)).congr
  intro n
  rw [← mul_div_assoc,gain_mul (show 0 < base s n from inv_pos.mpr (rate_pos _ _))
    (show 0 < base t n from inv_pos.mpr (rate_pos _ _))]

theorem unique_bit (p : 0 < s) (r : 0 < t)
    (a : close A (bit ∘ base s)) (b : close A (bit ∘ base t)) : s=t :=
  zero_contrast p r ((mul_eq_zero.mp
    ((a.flip.trans b).coefficient (bit_scaled p r))).resolve_left (exp_pos _).ne')

/-- The histories, their preparations and the areas of preparation may
all differ. At the cubic regularity threshold the observed powers fix
the current area, even up to weighted square-summable contamination. -/
theorem intrinsic {w u : Waves} {z y : ℝ}
    (i : 0 < z) (j : 0 < y) (p : 0 < s) (r : 0 < t)
    (hw : w.regular z) (hu : u.regular y)
    (e : close (w.powers s) (u.powers t)) : s=t :=
  unique_coordinate p r (Waves.measured p (Waves.move i p hw))
    (e.trans (Waves.measured r (Waves.move j r hu)))

theorem area_iff {w : Waves} {z : ℝ} (i : 0 < z) (p : 0 < s) (r : 0 < t)
    (hw : w.regular z) : close (w.powers s) (base t) ↔ s=t := by
  have v := Waves.measured p (Waves.move i p hw)
  exact ⟨unique_coordinate p r v, fun e => by rw [← e]; exact v⟩
end ModularTime.Gowdy

