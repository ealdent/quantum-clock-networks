import ClockFlow.ChordMove
import ClockFlow.SignedSupport

/-! The timelike tube theorem in a null-coordinate square.
Agreement on a neighborhood of the diagonal propagates to the
whole interior. No mass gap or equation of motion is required. -/
noncomputable section
namespace ClockFlow.Tube
open Complex Filter Topology Set MeasureTheory Metric
variable {s : Set ℂ} {z w d : ℂ} {a b h x y : ℝ}
variable {F G : ℂ × ℂ → ℂ} {n : ℕ}


def point (a x : ℝ) : ℂ × ℂ :=
  let t := (projIcc 0 1 zero_le_one x).val
  (t,tilt a t)

theorem point_on (a : ℝ) (p : x ∈ Icc (0:ℝ) 1) : point a x = ((x:ℂ),(tilt a x:ℂ)) := by
  unfold point
  rw [projIcc_of_mem zero_le_one p]

theorem path (u : |a|<1) : Continuous (point a) := by
  let t := fun x : ℝ => (projIcc 0 1 zero_le_one x).val
  have k : Continuous t := continuous_subtype_val.comp continuous_projIcc
  have l (x : ℝ) : 0 < 1+a*(2*t x-1) := lower u (projIcc _ _ _ x).prop
  unfold point tilt
  change Continuous (fun x => ((t x:ℂ),ofReal ((1+a)*t x/(1+a*(2*t x-1)))))
  exact (continuous_ofReal.comp k).prodMk (continuous_ofReal.comp
    ((continuous_const.mul k).div (by fun_prop) (fun x => (l x).ne')))

theorem signed (n : ℕ) (l : Continuous F) (p : |a|<1) (L : ℂ →L[ℝ] ℝ) :
    L (moment n F a) = ∫ x in (0:ℝ)..1, x^n * L (F (point a x)) := by
  have u := l.comp (path p)
  have i : Continuous (fun x : ℝ => x^n • F (point a x)) :=
    (continuous_id.pow n).smul u
  have e : moment n F a = ∫ x in (0:ℝ)..1, x^n • F (point a x) := by
    unfold moment
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le zero_le_one] at hx
    simp [real_smul,point_on _ hx]
  rw [e,← L.intervalIntegral_comp_comm (i.intervalIntegrable _ _)]
  simp only [map_smul,smul_eq_mul]

theorem detect (g : Continuous F) (t : Continuous G) (p : |a|<1)
    (m : ∀ n, moment n F a=moment n G a) (L : ℂ →L[ℝ] ℝ) (k : x ∈ Ioo (0:ℝ) 1) :
    L (F (point a x))=L (G (point a x)) := by
  have u := L.continuous.comp (g.comp (path p))
  have w := L.continuous.comp (t.comp (path p))
  have e : Support.Moments (fun x => L (F (point a x))-L (G (point a x))) 0 (x/2) := by
    intro n
    have i := (continuous_id.pow n).mul u
    have j := (continuous_id.pow n).mul w
    simp only [Function.comp_def,id_eq] at i j
    simp_rw [mul_sub]
    rw [intervalIntegral.integral_sub (i.intervalIntegrable _ _) (j.intervalIntegrable _ _),
      ← signed n g p,← signed n t p,m n,sub_self,abs_zero,zero_mul]
  exact sub_eq_zero.mp (e.vanish (u.sub w) (half_pos k.1) x
    (Ioo_subset_Icc_self k) (half_lt_self k.1))

theorem square (l : Silent F G) (p : Face 1 F) (q : Face (-1) G)
    (u : x ∈ Ioo (0:ℝ) 1) (v : y ∈ Ioo (0:ℝ) 1) : F (x,y)=G (x,y) := by
  obtain ⟨a,h,rfl⟩ := reach u v
  have e := detect p.cont q.cont h (equal_moments l p q h) (x := x)
  rw [← point_on _ (Ioo_subset_Icc_self u)]
  exact Complex.ext (e reCLM u) (e imCLM u)

end ClockFlow.Tube
