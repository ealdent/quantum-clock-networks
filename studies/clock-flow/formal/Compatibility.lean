import ClockFlow.Gauge

/-! A two-contact test excludes crossing partitions, even if there are
untested terms and the energy has both signs. -/
noncomputable section
namespace ClockFlow.Bonds
open Finset Complex
open scoped ComplexConjugate
variable {V : Type*} [DecidableEq V] {L : Law V} {e f : Bond V} {d k t v : V → ℂ}

def Compatible (e f : Bond V) (d k : V → ℂ) : Prop :=
  d f.a = d f.b ∧ k e.a = k e.b ∧ ∀ j, d j = d f.a ∨ k j = k e.a

theorem Cut.conj_fixed (c : Cut L e d) (i : V) : conj (d i) = d i := by
  rcases c.binary i with h|h <;> simp [h]

theorem Cut.crossing (c : Cut L e d) (p : conj f.g = f.g)
    (q : conj (rephase f _ (c.flat unitI)).g = (rephase f _ (c.flat unitI)).g) :
    d f.a = d f.b := by
  have e' : fieldOf d I f.a = fieldOf d I f.b := by
    by_contra bad
    have u : I ≠ -I := by intro h; have l := congrArg im h; norm_num at l
    have v : I*f.g ≠ -I*f.g := fun h => u (mul_right_cancel₀ f.live h)
    rw [neg_mul] at v
    rcases c.binary f.a with a|a <;> rcases c.binary f.b with b|b <;>
      simp [rephase,field_apply,a,b,p,mul_comm f.g] at q bad
    · exact v q.symm
    · exact v q
  rcases c.binary f.a with a|a <;> rcases c.binary f.b with b|b <;>
    simp [field_apply,a,b,notOne,Ne.symm notOne] at e' ⊢

theorem dip_mul (f : Bond V) (v : V → ℂ) (a : v f.a = v f.b) (g : ℂ) :
    v*(g • dip f) = v f.a • (g • dip f) := by
  funext j
  by_cases h : j=f.a
  · subst j; rfl
  by_cases k : j=f.b
  · subst j; rw [Pi.mul_apply,← a]; rfl
  simp [dip,Pi.single_eq_of_ne h,Pi.single_eq_of_ne k]

theorem ungauge_dip (p : Flat v) (a : v f.a = v f.b)
    (q : Cut (gauge v L) (rephase f v p) t) :
    L (v*t) = v f.a • (f.g • dip f) := by
  have g : (rephase f v p).g = f.g := by
    simp only [rephase,← a]
    rw [mul_right_comm]
    exact (congrArg (· * f.g) (show conj (v f.a)*v f.a=1 from p f.a)).trans (one_mul _)
  have k := q.eqn
  rw [g] at k
  have w : gauge v L t = (fun j => conj (v j)*L (v*t) j) := rfl
  rw [w] at k
  have z := congrArg (v * ·) k
  dsimp only at z
  rw [unphase p] at z
  exact z.trans (dip_mul f v a _)

theorem Drop.anchored (q : Drop L f k) (hz : L 1 = 0) (a : k e.a = k e.b) :
    twist L e I (k - k e.a • (1 : V → ℂ)) = f.g • dip f := by
  rw [twist_apply, map_sub,map_smul,hz,smul_zero,sub_zero,q.eqn]
  simp [force,a]

variable [Fintype V]

theorem Cut.reciprocity (c : Cut L e d) (q : Cut L f k) (h : Simple L) :
    f.g*(d f.b-d f.a) = e.g*(k e.b-k e.a) := by
  have p := h.herm d k
  rw [c.eqn,q.eqn,dip,dip,smul_sub,smul_sub,sub_eq_add_neg,sub_eq_add_neg,
    ← neg_smul,← neg_smul,pairing_right,pairing_left,c.conj_fixed,c.conj_fixed,
    map_neg,c.real] at p
  linear_combination p

theorem Cut.avoid (c : Cut L e d) (q : Cut L f k) (h : Simple L)
    (a : d f.a = d f.b) : k e.a = k e.b := by
  have g := c.reciprocity q h
  rw [a,sub_self,mul_zero] at g
  exact (sub_eq_zero.mp ((mul_eq_zero.mp g.symm).resolve_left e.live)).symm

theorem Cut.pair_eq (c : Cut L e d) (q : Cut L f k) (h : Simple L)
    (a : d f.a = d f.b) (b : k e.a = k e.b)
    (w : Cut (gauge (fieldOf d I) (twist L e I)) (rephase f _ (c.flat unitI)) t)
    (j : V) :
    fieldOf d I j * (t j - t e.a) = fieldOf d I f.a * (k j-k e.a) := by
  let X := fieldOf d I
  have xa : X e.a = 1 := by simp [X,field_apply,c.start]
  have xf : X f.a = X f.b := by simp [X,field_apply,a]
  let y := X*t - X f.a • (k-k e.a • (1 : V → ℂ))
  have z : twist L e I y = 0 := by
    unfold y
    rw [map_sub, map_smul,q.anchored h.zero b,ungauge_dip (c.flat unitI) xf w,sub_self]
  have u := congrFun (c.unique h unitI notOne z) j
  change y j = y e.a * X j at u
  simp only [y,Pi.sub_apply,Pi.smul_apply,Pi.one_apply,smul_eq_mul,Pi.mul_apply,xa] at u
  change X j * (t j - t e.a) = X f.a * (k j-k e.a)
  linear_combination u

theorem compatible (h : Simple L) (c : Cut L e d) (q : Cut L f k)
    (tests : Tests (twist L e I) f) : Compatible e f d k := by
  obtain ⟨t,w⟩ := cut_of_tests (gauge_simple h c unitI notOne) (tests_gauge (c.flat unitI) tests)
  have a := c.crossing q.real w.real
  have b := c.avoid q h a
  refine ⟨a,b,fun j => ?_⟩
  have g := c.pair_eq q h a b w j
  have r := congrArg re g
  have u := congrArg im g
  have z (i : V) : (t i).im = 0 := conj_eq_iff_im.mp (w.conj_fixed i)
  have y (i : V) : (k i).im = 0 := conj_eq_iff_im.mp (q.conj_fixed i)
  apply or_iff_not_imp_left.mpr
  intro ne
  apply Complex.ext
  · rcases c.binary j with x|x <;> rcases c.binary f.a with f'|f' <;>
      simp [field_apply,x,f',z,y] at ne r u <;> linarith
  simp [y]

end ClockFlow.Bonds
