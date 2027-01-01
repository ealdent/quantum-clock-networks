import GowdyCrossEnergyCone

/-! # Exact characteristic energy laws

The nonlinear force acts by a skew rotation on each null pair. The
derivative of its squared norm contains only the expansion terms.
-/
noncomputable section
namespace ADM.Gowdy.Cross.Char
open Set
set_option maxHeartbeats 950000
set_option maxRecDepth 3000

def energy (u : Bundle) (a : Bool) (t x : ℝ) : ℝ :=
  u (a,true) (t,x)^2 + u (a,false) (t,x)^2

def coupling (u : Bundle) (t x : ℝ) : ℝ :=
  u (true,true) (t,x) * u (false,true) (t,x) +
  u (true,false) (t,x) * u (false,false) (t,x)

variable {u : Bundle} {l r s t x : ℝ} {a : Bool}

theorem energy_nonneg (u : Bundle) (a : Bool) (t x : ℝ) : 0 ≤ energy u a t x :=
  add_nonneg (sq_nonneg _) (sq_nonneg _)

theorem component_le (u : Bundle) (i : Face) (t x : ℝ) :
    u i (t,x)^2 ≤ energy u i.1 t x := by
  rcases i with ⟨b,c⟩
  cases c
  · exact le_add_of_nonneg_left (sq_nonneg _)
  · exact le_add_of_nonneg_right (sq_nonneg _)

theorem coupling_le (h : energy u (!a) t x ≤ energy u a t x) :
    |coupling u t x| ≤ energy u a t x := by
  have h₁ := sq_nonneg (u (true,true) (t,x) - u (false,true) (t,x))
  have h₂ := sq_nonneg (u (true,false) (t,x) - u (false,false) (t,x))
  have h₃ := sq_nonneg (u (true,true) (t,x) + u (false,true) (t,x))
  have h₄ := sq_nonneg (u (true,false) (t,x) + u (false,false) (t,x))
  cases a <;> simp only [energy,coupling,Bool.not_false,Bool.not_true,abs_le] at h ⊢ <;>
    constructor <;> nlinarith

theorem Solves.energy_cont (hu : Solves u l r) (a : Bool) :
    ContinuousOn (fun p : ℝ × ℝ => energy u a p.1 p.2) (Icc l r ×ˢ univ) :=
  ((hu.cont (a,true)).pow 2).add ((hu.cont (a,false)).pow 2)

theorem Solves.energy_rate (hu : Solves u l r) (ht : t ∈ Icc l r)
    (a : Bool) (x : ℝ) :
    HasDerivWithinAt (fun b => energy u a b (x+speed a*(b-t)))
      (-(energy u a t x + coupling u t x)/t) (Icc l r) t := by
  have ha := hu.advect (a,true) t x ht
  have hb := hu.advect (a,false) t x ht
  refine ((ha.pow 2).add (hb.pow 2)).congr_deriv ?_
  cases a <;> simp only [energy,coupling,force,value,sub_self,mul_zero,add_zero,
    Nat.cast_ofNat,Nat.reduceSub,pow_one,if_true,Bool.false_eq_true,if_false,Bool.not_true,Bool.not_false,
    div_eq_mul_inv,mul_inv_rev] <;> ring

theorem Solves.weighted_rate (hu : Solves u l r) (hl : 0 < l) (ht : t ∈ Icc l r)
    (a : Bool) (x : ℝ) :
    HasDerivWithinAt (fun b => b^2 * energy u a b (x+speed a*(b-t)))
      (t*(energy u a t x - coupling u t x)) (Icc l r) t := by
  have h := hu.energy_rate ht a x
  refine (((hasDerivAt_id' t).pow 2).hasDerivWithinAt.mul h).congr_deriv ?_
  have ht' := hl.trans_le ht.1
  simp only [Pi.pow_apply,Nat.cast_ofNat,Nat.reduceSub,pow_one,mul_one,sub_self,mul_zero,
    add_zero]
  field_simp
  ring

#print axioms energy
#print axioms coupling
#print axioms energy_nonneg
#print axioms component_le
#print axioms coupling_le
#print axioms Solves.energy_cont
#print axioms Solves.energy_rate
#print axioms Solves.weighted_rate
end ADM.Gowdy.Cross.Char
