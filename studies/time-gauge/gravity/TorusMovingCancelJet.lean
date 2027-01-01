import TorusMovingCancelBase

/-! # Product bounds for the weighted corrector

The same product calculation controls the zeroth and first derivatives of
the coefficients left after the principal cancellation. -/
noncomputable section
namespace ADM.Quantum.Motion.Moving
open TorusSpace Wheeler
open TorusStaticKin (lap hess correction)
open TorusLapse (Cap)
open Finset
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 1400000

variable {z z' : Q} {J J' : Tensor R} {a a' b : R} {ε δ m : ℝ}

namespace Corrector

/-- The zeroth order cap, with the first derivative cap when required. -/
def Bound (extra : Prop) (a : R) (m : ℝ) : Prop :=
  (∀ x, |eval x a| ≤ m) ∧ (extra → ∀ x i, |eval x (chart.d i a)| ≤ m)

variable {e : Prop} {r : I} {n : ℝ} {b' c c' : R}

theorem Bound.nonneg (ha : Bound e a m) : 0 ≤ m :=
  (abs_nonneg _).trans (ha.1 0)

theorem Bound.add (ha : Bound e a m) (hb : Bound e b n) : Bound e (a+b) (m+n) := by
  constructor
  · intro x
    rw [map_add]
    exact (abs_add_le _ _).trans (add_le_add (ha.1 x) (hb.1 x))
  intro he x i
  rw [map_add,map_add]
  exact (abs_add_le _ _).trans (add_le_add (ha.2 he x i) (hb.2 he x i))

theorem Bound.sub (ha : Bound e a m) (hb : Bound e b n) : Bound e (a-b) (m+n) := by
  constructor
  · intro x
    rw [map_sub]
    exact (abs_sub _ _).trans (add_le_add (ha.1 x) (hb.1 x))
  intro he x i
  rw [map_sub,map_sub]
  exact (abs_sub _ _).trans (add_le_add (ha.2 he x i) (hb.2 he x i))

theorem Bound.mul (ha : Bound e a m) (hb : Bound e b n) :
    Bound e (a*b) (2*m*n) := by
  have hm := ha.nonneg
  have hn := hb.nonneg
  constructor
  · intro x
    rw [map_mul,abs_mul]
    exact (mul_le_mul (ha.1 x) (hb.1 x) (abs_nonneg _) hm).trans
      (by linarith only [mul_nonneg hm hn])
  intro he x i
  rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,map_add,map_mul,map_mul]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,show 2*m*n = m*n+n*m by ring]
  exact add_le_add (mul_le_mul (ha.1 x) (hb.2 he x i) (abs_nonneg _) hm)
    (mul_le_mul (hb.1 x) (ha.2 he x i) (abs_nonneg _) hn)

theorem Bound.sum {u : I → R} (h : ∀ i, Bound e (u i) m) :
    Bound e (∑ i, u i) (3*m) := by
  rw [show (∑ i, u i) = u 0 + u 1 + u 2 by simp [I,Fin.sum_univ_three,add_assoc],
    show 3*m = m+m+m by ring]
  exact ((h 0).add (h 1)).add (h 2)

theorem triple_d (ha : Bound e a 2) (hb : Bound e b 2) (hc : Bound e c 2)
    (da : Bound e (chart.d r a) ε) (db : Bound e (chart.d r b) ε)
    (dc : Bound e (chart.d r c) ε) :
    Bound e (chart.d r (a*(b*c))) (48*ε) := by
  rw [Derivation.leibniz,Derivation.leibniz]
  simp only [smul_eq_mul]
  rw [show 48*ε = 2*2*(2*2*ε+2*2*ε)+2*(2*2*2)*ε by ring]
  exact (ha.mul ((hb.mul dc).add (hc.mul db))).add ((hb.mul hc).mul da)

theorem triple_diff (ha' : Bound e a' 2) (hb : Bound e b 2) (hb' : Bound e b' 2)
    (hc : Bound e c 2) (da : Bound e (a'-a) δ)
    (db : Bound e (b'-b) δ) (dc : Bound e (c'-c) δ) :
    Bound e (a'*(b'*c') - a*(b*c)) (48*δ) := by
  rw [show a'*(b'*c') - a*(b*c) =
        (a'-a)*(b*c) + a'*((b'-b)*c) + a'*(b'*(c'-c)) by ring,
      show 48*δ = 2*δ*(2*2*2)+2*2*(2*δ*2)+2*2*(2*2*δ) by ring]
  exact ((da.mul (hb.mul hc)).add (ha'.mul (db.mul hc))).add (ha'.mul (hb'.mul dc))

theorem symbol (ha : Bound e a 2) (hb : ∀ i j, Bound e (J i j) 2)
    (i j k l : I) : Bound e (correctorSymbol a J i j k l) 64 := by
  rw [correctorSymbol,show (64:ℝ) = 2*2*(2*2*2+2*2*2) by norm_num]
  exact ha.mul (((hb i j).mul (hb k l)).sub ((hb i k).mul (hb j l)))

theorem symbol_d (ha : Bound e a 2) (hb : ∀ i j, Bound e (J i j) 2)
    (da : Bound e (chart.d r a) ε) (db : ∀ i j, Bound e (chart.d r (J i j)) ε)
    (i j k l : I) : Bound e (chart.d r (correctorSymbol a J i j k l)) (96*ε) := by
  rw [correctorSymbol,mul_sub,map_sub,show 96*ε = 48*ε + 48*ε by ring]
  exact (triple_d ha (hb i j) (hb k l) da (db i j) (db k l)).sub
    (triple_d ha (hb i k) (hb j l) da (db i k) (db j l))

theorem symbol_diff (ha' : Bound e a' 2) (hb : ∀ i j, Bound e (J i j) 2)
    (hb' : ∀ i j, Bound e (J' i j) 2) (da : Bound e (a'-a) δ)
    (db : ∀ i j, Bound e (J' i j - J i j) δ) (i j k l : I) :
    Bound e (correctorSymbol a' J' i j k l - correctorSymbol a J i j k l) (96*δ) := by
  unfold correctorSymbol
  rw [mul_sub,mul_sub,sub_sub_sub_comm,show 96*δ = 48*δ + 48*δ by ring]
  exact (triple_diff ha' (hb i j) (hb' i j) (hb k l) da (db i j) (db k l)).sub
    (triple_diff ha' (hb i k) (hb' i k) (hb j l) da (db i k) (db j l))

#print axioms symbol
#print axioms symbol_d
#print axioms symbol_diff

end Corrector

end ADM.Quantum.Motion.Moving
