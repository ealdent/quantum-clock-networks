import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NoncommRing

namespace RecordFloor
variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
theorem floor (a b v d u g : R)
    (hu : 0 ≤ u) (hgap : 0 ≤ a-b) (hg : a-b ≤ g)
    (hvis : 2*a-1-g*(1-u) ≤ v)
    (htrace : g^2*(1-u^2) ≤ d^2) :
    let t := max 0 (2*a-1-v)
    t*(2*(a-b)-t) ≤ d^2 := by
  dsimp
  rcases le_total (2*a-1-v) 0 with hs | hs
  · rw [max_eq_left hs,zero_mul]
    exact sq_nonneg d
  · rw [max_eq_right hs]
    have h0 : 0 ≤ g := le_trans hgap hg
    have hx : 0 ≤ g*u := mul_nonneg h0 hu
    have h1 : g*u ≤ g-(2*a-1-v) := by linarith
    have h2 := mul_self_le_mul_self hx h1
    have h3 := mul_le_mul_of_nonneg_left hg hs
    nlinarith only [h2,h3,htrace]
omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem hit (a b u v d : R)
    (hvis : v = (a-b)*u-(1-a-b))
    (htrace : d^2 = (a-b)^2*(1-u^2)) :
    d^2 = (2*a-1-v)*(2*(a-b)-(2*a-1-v)) := by
  rw [hvis,htrace]
  ring
end RecordFloor
#print axioms RecordFloor.floor
#print axioms RecordFloor.hit

namespace ReadCost
variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
theorem twoProbes (x y : R) (hx : x+y = 0) (hy : x-y = 0) : x = 0 ∧ y = 0 := by
  constructor <;> linarith
theorem projected (b x y t : R) (h : x^2+y^2+t^2 ≤ (1-b)^2) :
    8*((x+y)/4)^2 ≤ (1-b)^2-t^2 := by
  nlinarith [sq_nonneg (x-y)]
theorem low (b t u : R) (h : 8*u^2 ≤ (1-b)^2-t^2) :
    7*t^2 ≤ 8*(1-b-u)^2 := by
  nlinarith [sq_nonneg (1-b-8*u)]
theorem high (b t u : R) (hb : 0 ≤ b) (hb1 : b ≤ 1)
    (h : 8*u^2 ≤ (1-b)^2-t^2) (ht : 7 ≤ 8*t^2) :
    8*(b+u)^2 ≤ 1-t^2 := by
  have hm : 8*b ≤ 1 := by nlinarith [sq_nonneg u,mul_nonneg hb (sub_nonneg.mpr hb1)]
  have hs : 16*u ≤ 2 - 9*b := by
    by_contra! hf
    nlinarith [sq_nonneg b, mul_pos (show 0 < 16*u - (2-9*b) by linarith)
                   (show 0 < 16*u + (2-9*b) by linarith)]
  nlinarith [mul_le_mul_of_nonneg_left hs hb]
theorem retained (e m L : R) (hm : 8*m^2 ≤ 1-(1-2*e)^2)
    (hL : 2*L = 1-m^2) : 1/2 - e*(1-e)/4 ≤ L := by nlinarith
end ReadCost
#print axioms ReadCost.twoProbes
#print axioms ReadCost.projected
#print axioms ReadCost.low
#print axioms ReadCost.high
#print axioms ReadCost.retained

namespace Repair
variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
theorem binary_overlap (p q f g e r : R) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hp1 : p ≤ 1) (hq1 : q ≤ 1) (he : 2*e = p+q) (hr : r^2 = e*(1-e)) (hn : 0 ≤ r)
    (h0 : f^2 ≤ (1-p)*q) (h1 : g^2 ≤ p*(1-q)) :
    f+g ≤ 2*r := by
  have hcross : 2*f*g ≤ p*(1-p)+q*(1-q) := by
    have hfg : f^2*g^2 ≤ (1-p)*q*(p*(1-q)) :=
      mul_le_mul h0 h1 (sq_nonneg _) (le_trans (sq_nonneg f) h0)
    have hn0 : 0 ≤ p*(1-p)+q*(1-q) :=
      add_nonneg (mul_nonneg hp (sub_nonneg.mpr hp1)) (mul_nonneg hq (sub_nonneg.mpr hq1))
    by_contra! hg
    have hs := mul_self_lt_mul_self hn0 hg
    nlinarith only [hs,hfg,sq_nonneg (p*(1-p)-q*(1-q))]
  have h2 : (f+g)^2 ≤ 4*r^2 := by
    have he' : 4*e^2 = (p+q)^2 := by rw [← he]; ring
    nlinarith [sq_nonneg (f-g),sq_nonneg (p-q)]
  by_contra! h
  nlinarith [mul_pos (show 0 < f+g-2*r by linarith) (show 0 < f+g+2*r by linarith)]
theorem loss (s f g r L : R) (h0 : 0 ≤ 1-s) (h : f+g ≤ 2*r)
    (hret : 1-L ≤ s + (1-s)*(f+g)) : (1-s)*(1-2*r) ≤ L := by
  nlinarith [mul_le_mul_of_nonneg_left h h0]
theorem purity (p : R) (h : p = 2*(1/2)^2 + 2*(2/64)) : p = 9/16 := by linarith
omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem fidelity_two (x y : R) : (x+y)^2 = x^2+y^2+2*(x*y) := by ring
end Repair
#print axioms Repair.binary_overlap
#print axioms Repair.loss
#print axioms Repair.purity
#print axioms Repair.fidelity_two

namespace Capacity
variable {R : Type*} [Ring R]
theorem component_scaled (P M : R) (n : ℕ) (hid : M*M = M) (h : n • (P*M*P) = P) :
    n • ((M*P*M)*(M*P*M)) = M*P*M := by
  have hr : n • (M*(P*M*P)*M) = M*P*M := by
    have factor (x : R) (k : ℕ) : k • (M*x*M) = M*(k • x)*M := by
      induction k with
      | zero => simp
      | succ k ih => rw [succ_nsmul,succ_nsmul,ih,mul_add,add_mul]
    rw [factor,h]
  have hfold : (M*P*M)*(M*P*M) = M*(P*M*P)*M := by
    calc
      _ = M*P*(M*M)*P*M := by simp only [mul_assoc]
      _ = _ := by rw [hid]; simp only [mul_assoc]
  rw [hfold,hr]
end Capacity
namespace Cost
theorem expansion {S : Type*} [Field S] [LinearOrder S] [IsStrictOrderedRing S]
    (s k N d m : S) (h : s*k*N = m) (hM : m ≤ d) : s*(N*k) ≤ d := by
  rw [← mul_assoc, mul_right_comm, h]; exact hM
end Cost
#print axioms Capacity.component_scaled
#print axioms Cost.expansion
