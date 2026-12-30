import ModularTime.GowResonance

noncomputable section
namespace ModularTime.Gowdy
open Real Set Filter
open scoped Topology
variable {s t h a b : ℝ}

set_option maxHeartbeats 950000

def combine (x y : ℝ) :=
  4171*x^6+604*x^5*y+14418*x^4*y^2-2980*x^3*y^3+15611*x^2*y^4-31824*y^6

theorem combine_eq (x y : ℝ) :
    combine x y = 16384*(c₆ x y+4*(x^2-y^2)*c₄ x y) := by
  unfold combine c₄ c₆
  ring

def factor (x y : ℝ) :=
  302*x^4+27233*x^3*y+24273*x^2*y^2+84331*x*y^3+79861*y^4

theorem factor_pos {x y : ℝ} (p : 0 < x) (q' : 0 < y) : 0 < factor x y := by
  unfold factor
  positivity

def level (d z : ℝ) := √(z^2+d)
def invariant (d z : ℝ) := combine (level d z) z

theorem level_derivative {d z : ℝ} (p : 0 < z^2+d) :
    HasDerivAt (level d) (z / level d z) z := by
  have y := ((hasDerivAt_id' z).fun_pow 2).add_const d
  convert (Real.hasDerivAt_sqrt p.ne').comp z y using 1
  norm_num [level]
  field_simp

theorem derivative {d z : ℝ} (p : 0 < z^2+d) :
    HasDerivAt (invariant d) (2*(level d z-z)*factor (level d z) z) z := by
  have x := level_derivative p
  have y := hasDerivAt_id' z
  have r := (((((x.fun_pow 6).const_mul 4171).add
    (((x.fun_pow 5).const_mul 604).mul y)).add
      (((x.fun_pow 4).const_mul 14418).mul (y.fun_pow 2))).sub
      (((x.fun_pow 3).const_mul 2980).mul (y.fun_pow 3)))
  have w := (r.add (((x.fun_pow 2).const_mul 15611).mul (y.fun_pow 4))).sub
    ((y.fun_pow 6).const_mul 31824)
  convert w using 1
  have q' : 0 < level d z := Real.sqrt_pos.mpr p
  norm_num [factor]
  field_simp
  ring

theorem separate {d u v : ℝ} (lo : 0 < u) (pos : 0 < u^2+d)
    (nz : d≠0) (lt : u < v) (eq : invariant d u=invariant d v) : False := by
  have valid (z : ℝ) (l : u ≤ z) : 0 < z^2+d := by nlinarith
  have c : ContinuousOn (invariant d) (Icc u v) :=
    fun z hz => (derivative (valid z hz.1)).continuousAt.continuousWithinAt
  obtain ⟨w,mem,h⟩ := exists_hasDerivAt_eq_zero
    (f' := fun z => 2*(level d z-z)*factor (level d z) z)
    lt c eq (fun z hz => derivative (valid z hz.1.le))
  have p := valid w mem.1.le
  have y : 0 < level d w := Real.sqrt_pos.mpr p
  have b := factor_pos y (lo.trans mem.1)
  have n : level d w-w ≠ 0 := by
    intro r
    have a : level d w^2=w^2+d := Real.sq_sqrt p.le
    rw [sub_eq_zero.mp r] at a
    apply nz
    linarith
  exact mul_ne_zero (mul_ne_zero (by norm_num) n) b.ne' h

end ModularTime.Gowdy

