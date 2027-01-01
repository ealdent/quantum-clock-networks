import HalfUnitarySeries

/-! # Polynomial moments of exponential tilts
The Gaussian integration-by-parts identity propagates through an entire
series. Its extra drift and its value at one determine the functional.
-/
noncomputable section
namespace ADM.Quantum.HalfFock
open TorusSpace
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 230000

abbrev Moment := P →ₗ[ℂ] ℂ

def Tilt (L : Moment) (a : R → ℂ) : Prop :=
  ∀ g p, L (field g * p) = L (d g p) + a g * L p

def Series (L M : Moment) (f : R) (z : ℂ) : Prop :=
  ∀ p, HasSum (fun n => coefficient z n * L (field f ^ n * p)) (M p)

theorem tilt_base : Tilt expect (fun _ => 0) := by
  intro g p
  rw [stein,zero_mul,add_zero]

theorem coefficient_succ (z : ℂ) (n : ℕ) :
    coefficient z (n+1) * ((n:ℂ)+1) = z * coefficient z n := by
  rw [coefficient,coefficient,Nat.factorial_succ,pow_succ]
  push_cast
  field_simp

variable {L M : Moment} {a b : R → ℂ} {f : R} {z : ℂ}

private theorem Series.product (hs : Series L M f z) (g : R) (p : P) :
    HasSum (fun n => coefficient z n * L (d g (field f ^ n) * p))
      ((z * B f g) * M p) := by
  apply (hasSum_nat_add_iff' 1).mp
  rw [Finset.sum_range_one,pow_zero,d_one,zero_mul,map_zero,mul_zero,sub_zero]
  refine ((hs p).mul_left (z*B f g)).congr_fun fun n => ?_
  rw [d_power,smul_mul_assoc,map_smul,smul_eq_mul]
  linear_combination (B f g * L (field f ^ n * p)) * coefficient_succ z n

theorem Tilt.expand (h : Tilt L a) (hs : Series L M f z) :
    Tilt M (fun g => a g + z * B f g) := by
  intro g p
  rw [add_mul,← add_assoc]
  refine (hs (field g * p)).unique ?_
  refine (((hs (d g p)).add ((hs p).mul_left (a g))).add
    (hs.product g p)).congr_fun fun n => ?_
  rw [mul_left_comm (field f ^ n) (field g),h,d_mul,map_add]
  ring

theorem Tilt.scale (h : Tilt L a) (c : ℂ) : Tilt (c • L) a := by
  intro g p
  simp only [LinearMap.smul_apply,smul_eq_mul]
  rw [h g p]
  ring

private def iter : List R → Module.End ℂ P
  | [] => LinearMap.id
  | g::gs => (iter gs).comp (d g)

private theorem iter_cons (g : R) (gs : List R) (p : P) :
    iter (g::gs) p = iter gs (d g p) := rfl

theorem Tilt.unique (h : Tilt L a) (k : Tilt M b) (hab : ∀ x, a x = b x)
    (he : L 1 = M 1) : L = M := by
  apply LinearMap.ext
  intro p
  suffices e : ∀ vs, L (iter vs p) = M (iter vs p) from e []
  induction p using polys_induction with
  | constant c =>
    intro vs
    cases vs with
    | nil =>
      change L (lit c) = M (lit c)
      have e : lit c = c • (1:P) := (mul_one _).symm.trans (lit_mul c 1)
      rw [e,map_smul,map_smul,he]
    | cons g gs => rw [iter_cons,d_lit,map_zero,map_zero,map_zero]
  | add p q ih ik =>
    intro vs
    rw [map_add,map_add,map_add,ih,ik]
  | step g p ih =>
    intro vs
    induction vs generalizing p with
    | nil =>
      change L (field g * p) = M (field g * p)
      have ep : L p = M p := ih []
      have ed : L (d g p) = M (d g p) := ih [g]
      rw [h,k,ep,ed,hab]
    | cons f fs u =>
      rw [iter_cons,d_step,map_add,map_smul,map_add,map_add,map_smul,map_smul,ih,
        u _ (fun vs => ih (f::vs))]

#print axioms Tilt.expand
#print axioms Tilt.unique
end ADM.Quantum.HalfFock
