import ModularTime.AreaMarkCharge
import ModularTime.AreaLawChord

/-! Uniform lower bound on the angular price for an arbitrary number of acceptable
marks. Its constant approaches the continuous bound after rescaling. -/
noncomputable section
namespace ModularTime.Gowdy.HistoryReader.Angles
open Real Finset MeasureTheory Read
open scoped InnerProductSpace
set_option maxHeartbeats 1550000

variable {q : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

def extend (p : Fin q → E) (j : ℕ) := atIndex p ((j:ℤ)-1)

omit [InnerProductSpace ℂ E] in
theorem extend_left (p : Fin q → E) : extend p 0=0 := by
  simp [extend,atIndex]

omit [InnerProductSpace ℂ E] in
theorem extend_right (p : Fin q → E) : extend p (q+1)=0 := by
  simp [extend,atIndex]

omit [InnerProductSpace ℂ E] in
theorem extend_agree (p : Fin q → E) (j : Fin q) : extend p (j.val+1)=p j := by
  simp [extend,atIndex,j.isLt]

omit [InnerProductSpace ℂ E] in
theorem extend_mass (p : Fin q → E) :
    Date.mass q (extend p) = mass p := by
  rw [Date.mass,← Fin.sum_univ_eq_sum_range (fun i => ‖extend p (i+1)‖^2)]
  simp only [extend_agree,mass]

theorem series_agree (p : Fin q → E) (t : ℝ) :
    angles (extend p) q t = series 0 p t := by
  rw [angles,← Fin.sum_univ_eq_sum_range
    (fun i => harmonic (-(i:ℤ)) t • extend p (i+1))]
  simp only [series,zero_sub,extend_agree]

theorem chord_bound (p : Fin q → E) (hq : 0 < q) :
    4*sin (halfStep q)^2*mass p ≤ ∫ t, ‖1-harmonic (-1) t‖^2*‖series 0 p t‖^2 ∂circle := by
  have ht := dirichlet hq (extend_left p) (extend_right p)
  rw [extend_mass,← edge_mean (extend_left p) (extend_right p)] at ht
  simpa only [series_agree] using ht

theorem angular_floor (p : Fin q → E) (hq : 0 < q) (hm : mass p=1) :
    4*sin (halfStep q)^2 ≤ moment p := by
  have ht := chord_bound p hq
  rw [hm,mul_one] at ht
  apply ht.trans
  have hc := (series_cont 0 p).norm.pow 2
  apply integral_mono (circle_int (((continuous_const.sub (harmonic_cont (-1))).norm.pow 2).mul hc))
    (circle_int ((continuous_id.pow 2).mul hc))
  intro t
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  have h : ‖1-harmonic (-1) t‖ ≤ |t| := by
    simpa [harmonic] using Marks.rotate_difference (-t)
  exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans_eq (sq_abs _)

end ModularTime.Gowdy.HistoryReader.Angles
