import GowdyGeometryUnique
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# The homogeneous solutions and the two exceptional slopes

If the two curvature tests vanish on one slice of a periodic C² vacuum,
Cauchy uniqueness fixes the wave everywhere. The constraints then fix
the remaining metric field up to an additive constant.
-/

noncomputable section
namespace ADM.Gowdy
open MeasureTheory Set
open scoped Interval
set_option maxHeartbeats 760000

def homogeneous (a b : ℝ) (p : ℝ × ℝ) := a + b * Real.log p.1

def Special (φ γ : Field) : Prop :=
  ∃ a b d : ℝ, (b = 0 ∨ b = 2) ∧ ∀ p : ℝ × ℝ, 0 < p.1 →
    φ p = homogeneous a b p ∧ γ p = homogeneous d b p

variable {φ γ : Field} {s : ℝ}

theorem homogeneous_smooth (a b : ℝ) : Smooth2 (homogeneous a b) := by
  intro p hp
  exact (contDiffAt_const.add (contDiffAt_const.mul (contDiffAt_fst.log
    (show p.1 ≠ 0 from ne_of_gt hp)))).contDiffWithinAt

theorem homogeneous_t (a b : ℝ) (p : ℝ × ℝ) (hp : 0 < p.1) :
    dt (homogeneous a b) p = b / p.1 := by
  have h := ((Real.hasDerivAt_log hp.ne').const_mul b).const_add a
  exact h.deriv.trans (div_eq_mul_inv b p.1).symm

theorem homogeneous_x (a b : ℝ) (p : ℝ × ℝ) : dx (homogeneous a b) p = 0 :=
  (hasDerivAt_const p.2 (a + b * Real.log p.1)).deriv

theorem homogeneous_solves (a b : ℝ) : Solves (homogeneous a b) := by
  intro p hp
  have e := dt_congr (g := fun q => b/q.1) (homogeneous_t a b) p hp
  have d := dx_congr (g := 0) (fun q _ => homogeneous_x a b q) p hp
  have k : dt (fun q => b/q.1) p = (0 * p.1 - b * 1) / p.1^2 :=
    ((hasDerivAt_const p.1 b).div (hasDerivAt_id' p.1) hp.ne').deriv
  rw [wave, e, k, d, dx_zero, homogeneous_t a b p hp]
  field_simp
  ring

theorem homogeneous_vacuum (a b d : ℝ) :
    Vacuum (homogeneous a b) (homogeneous d (b^2/2)) := by
  apply (vacuum_iff_C2 (homogeneous_smooth _ _) (homogeneous_smooth _ _)).mpr
  intro p hp
  refine ⟨homogeneous_solves a b p hp, ?_, ?_⟩
  · rw [homogeneous_t _ _ p hp, energy, homogeneous_t _ _ p hp, homogeneous_x]
    field_simp
    ring
  · simp [homogeneous_x, flux]

private theorem const_positive {f : Field} (ht : ∀ p : ℝ × ℝ, 0 < p.1 →
    HasDerivAt (fun u => f (u,p.2)) 0 p.1) (hx : ∀ p : ℝ × ℝ, 0 < p.1 →
    HasDerivAt (fun y => f (p.1,y)) 0 p.2) (p : ℝ × ℝ) (hp : 0 < p.1) :
    f p = f (1,0) := by
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => f (t,p.2))
    (f' := fun _ => (0 : ℝ)) (a := 1) (b := p.1)
    (fun t hu => ht (t,p.2) (time_pos one_pos hp hu)) intervalIntegrable_const
  have d := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x => f (1,x))
    (f' := fun _ => (0 : ℝ)) (a := 0) (b := p.2) (fun x _ => hx (1,x) one_pos) intervalIntegrable_const
  exact (show f p = f (1,p.2) from by simpa [sub_eq_zero] using e.symm).trans
    (by simpa [sub_eq_zero] using d.symm)

theorem Exceptional.special (he : Exceptional φ s) (hφ : Smooth2 φ) (hγ : Regular γ)
    (h : Reduced φ γ) (hf : Periodic φ) (hs : 0 < s) : Special φ γ := by
  obtain ⟨A,b,hb,hv⟩ := he
  let a := A - b * Real.log s
  have h0 (x : ℝ) : φ (s,x) = homogeneous a b (s,x) := by
    rw [(hv x).1]
    unfold homogeneous a
    ring
  have h1 (x : ℝ) : dt φ (s,x) = dt (homogeneous a b) (s,x) := by
    rw [homogeneous_t a b (s,x) hs]
    exact (eq_div_iff hs.ne').mpr ((mul_comm _ _).trans (hv x).2)
  have e (p : ℝ × ℝ) (hp : 0 < p.1) : φ p = homogeneous a b p :=
    cauchy_unique hφ (homogeneous_smooth _ _) (fun q hq => (h q hq).1) (homogeneous_solves _ _)
      hf (fun _ _ _ => rfl) hs h0 h1 hp p.2
  have et (p : ℝ × ℝ) (hp : 0 < p.1) : dt φ p = b/p.1 :=
    (dt_congr e p hp).trans (homogeneous_t _ _ p hp)
  have ex (p : ℝ × ℝ) (hp : 0 < p.1) : dx φ p = 0 :=
    (dx_congr e p hp).trans (homogeneous_x _ _ p)
  have ct (p : ℝ × ℝ) (hp : 0 < p.1) :
      HasDerivAt (fun t => (γ - φ) (t,p.2)) 0 p.1 := by
    have d := (hγ.t p hp).sub (hφ.regular.t p hp)
    have eq : dt γ p - dt φ p = 0 := by
      rw [(h p hp).2.1, energy, et p hp, ex p hp]
      rcases hb with hb | hb <;> rw [hb] <;> field_simp <;> ring
    rw [eq] at d
    exact d
  have cx (p : ℝ × ℝ) (hp : 0 < p.1) :
      HasDerivAt (fun x => (γ - φ) (p.1,x)) 0 p.2 := by
    have d := (hγ.x p hp).sub (hφ.regular.x p hp)
    have eq : dx γ p - dx φ p = 0 := by simp [(h p hp).2.2, flux, ex p hp]
    rw [eq] at d
    exact d
  refine ⟨a,b,a+(γ - φ) (1,0),hb,fun p hp => ⟨e p hp,?_⟩⟩
  have d := const_positive (f := γ - φ) ct cx p hp
  rw [← d, Pi.sub_apply, e p hp]
  unfold homogeneous
  ring

#print axioms homogeneous_smooth
#print axioms homogeneous_t
#print axioms homogeneous_x
#print axioms homogeneous_solves
#print axioms homogeneous_vacuum
#print axioms Exceptional.special

end ADM.Gowdy
