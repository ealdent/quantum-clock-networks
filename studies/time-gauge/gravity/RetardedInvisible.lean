import RetardedPositive
import GravStationaryQuotient

/-! # The reconstructed inverse metric is invisible after stationary reduction

The calculation is performed inside the original test domain, including
its Chern–Simons variable. It vanishes already on the pre-Gaussian
surface. Only the surface, not the joint quotient, is multiplicative.
-/
noncomputable section
namespace ADM.Quantum.Retarded
open TorusSpace Wheeler HJ Conformal
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1200000

open GravStationary

variable (u : Interaction) (h : Stationary.Critical u)

def follow (r f : R) (p : Test u) : Test u :=
  Weight.insert (clock u f) (normalOp u r p) -
    normalOp u r (Weight.insert (clock u f) p)

theorem follow_val (r f : R) (p : Test u) :
    (follow u r f p).val = response u 0 r f p.val := by
  rw [response,LinearMap.neg_apply,br_apply,neg_sub]
  rfl

theorem surface_sub (w : ℝ) (p q : Test u) :
    surface u h w (p-q) = surface u h w p - surface u h w q := by
  have e : p-q+q=p := by
    apply Weight.OrderTest.ext
    intro z
    change p.val.val z - q.val.val z + q.val.val z = p.val.val z
    ring
  apply eq_sub_of_add_eq
  rw [← map_add,e]

theorem follow_zero (r f : R) (p : Test u) (w : ℝ) :
    surface u h w (follow u r f p) = 0 := by
  rw [follow,surface_sub,surface_clock,normal_zero,normal_zero,mul_zero,sub_zero]

def liftedWord (s r t f k : R) : Test u :=
  follow u t k (follow u r f (normalOp u s (Weight.start _)))

theorem liftedWord_val (s r t f k : R) :
    (liftedWord u s r t f k).val = word u 0 s r t f k := by
  rw [liftedWord,follow_val,follow_val]
  rfl

def liftedDifference (s r t a b f k : R) : Test u :=
  liftedWord u s r t (a*f) (b*k) + liftedWord u s r t (b*f) (a*k) -
    liftedWord u s r t (a*b*f) k - liftedWord u s r t f (a*b*k)

theorem liftedDifference_val (s r t a b f k : R) :
    (liftedDifference u s r t a b f k).val = atom (density s a b (r*f) (t*k)) := by
  rw [← polarization u 0]
  simp only [difference,liftedDifference,Submodule.coe_sub,Submodule.coe_add,liftedWord_val]

theorem surface_zero (s r t a b f k : R) (w : ℝ) :
    surface u h w (liftedDifference u s r t a b f k) = 0 := by
  simp only [liftedDifference,liftedWord,surface_sub,map_add,follow_zero,add_zero,sub_zero]

theorem invisible (s r t a b f k : R) :
    universal u h (liftedDifference u s r t a b f k) = 0 := by
  apply (universal_zero_iff u h _).mpr
  intro w
  rw [physical_at,surface_zero,map_zero]

theorem strict_in_constraints {s : R} (hs : s ≠ 0) :
    ∃ a, (a = sn 0 ∨ a = cs 0) ∧ ∃ p : Test u, p ∈ constraints u h ∧
      p.val = atom (detector s a) ∧ ∀ z, 0 < (p.val.val z).re := by
  obtain ⟨a,ha,hp⟩ := trig_detector hs
  refine ⟨a,ha,liftedDifference u s s s a a s 1,?_,liftedDifference_val u _ _ _ _ _ _ _,?_⟩
  · rw [constraints_eq,LinearMap.mem_ker]
    exact invisible u h _ _ _ _ _ _ _
  · intro z
    rw [liftedDifference_val,atom_apply,Complex.ofReal_re]
    exact hp z

#print axioms follow_val
#print axioms surface_zero
#print axioms invisible
#print axioms strict_in_constraints
end ADM.Quantum.Retarded
