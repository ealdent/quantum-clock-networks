import ADMKineticMap

/-!
# The inverse metric as a DeWitt covector

The tests select entries of the inverse metric, including off-diagonal
entries against symmetric variations. The scalar component is zero.
-/
noncomputable section
namespace ADM.Quantum.Forced
set_option maxHeartbeats 800000

variable {A : Type} [CommRing A]

private def unitEntry (i j : I) : Tensor A :=
  fun a b => if a = i then if b = j then 1 else 0 else 0

private theorem pair_unit (i j : I) (T : Tensor A) :
    pair (unitEntry i j) T = T i j := by
  simp [pair,unitEntry]

private theorem both_unit (i j k l : I) (T : Tensor A) :
    both T (unitEntry i j) k l = T k i * T l j := by
  simp [both,unitEntry,mul_ite,Finset.sum_ite_irrel]

variable [Algebra ℝ A] {C : Chart A}

/-- The symmetric tensor selecting an entry under full contraction. -/
def selector (i j : I) : Tensor A :=
  half A • (unitEntry i j + unitEntry j i)

theorem selector_sym (i j : I) : Sym (selector (A := A) i j) := by
  intro k l
  simp only [selector, unitEntry, Pi.smul_apply, Pi.add_apply]
  rw [add_comm]
  congr 2 <;> split_ifs <;> rfl

theorem pair_selector (i j : I) {T : Tensor A} (h : Sym T) :
    pair (selector i j) T = T i j := by
  rw [selector,scale_pair,add_pair,pair_unit,pair_unit,h j i,← two_mul,← mul_assoc,
    mul_comm (half A),two_half,one_mul]

theorem both_selector (i j k l : I) (T : Tensor A) :
    both T (selector i j) k l =
      half A * (T k i * T l j + T k j * T l i) := by
  simp only [selector,both_mul,both_add,Pi.smul_apply,Pi.add_apply,smul_eq_mul,both_unit]

variable (m : Metric C)

/-- The tensor part of the covector of v bⁱʲ. -/
def inverseP (i j : I) : Tensor A :=
  m.v • ((half A * m.b i j) • m.b - both m.b (selector i j))

theorem inverseP_sym (i j : I) : Sym (inverseP m i j) := by
  intro a b
  simp only [inverseP,Pi.smul_apply,Pi.sub_apply,m.sb a b,
    both_sym _ (selector_sym i j) a b]

theorem inverseP_pair (i j : I) {h : Tensor A} (hs : Sym h) :
    pair (inverseP m i j) h =
      m.dv (both m.b h) * m.b i j + m.v * (-(both m.b h i j)) := by
  rw [inverseP,scale_pair,sub_pair,scale_pair,pair_comm (both m.b _),
    pair_both _ _ _ m.sb,pair_selector _ _ (both_sym _ hs),Metric.dv,
    pair_both _ _ _ m.sb,pair_comm h,both_act m.b m.q,sym_transpose m.sb,
    ← act_assoc,m.inverse,delta_act]
  ring

theorem inverseP_trace (i j : I) :
    pair m.q (inverseP m i j) = m.v * (half A * m.b i j) := by
  rw [inverseP,pair_mul,pair_sub,pair_mul,m.trace_dim,pair_both _ _ _ m.sb,
    both_act,sym_transpose m.sb,← act_assoc,m.inverse,delta_act,pair_selector _ _ m.sb]
  linear_combination (m.v*m.b i j) * (two_half (R := A))

theorem inverseP_lower (i j : I) :
    both m.q (inverseP m i j) = m.v • ((half A * m.b i j) • m.q - selector i j) := by
  rw [inverseP,both_mul,both_sub,both_mul,m.lower_inverse,both_cancel _ _ m.reverse]

theorem inverseP_action (N : A) (i j : I) :
    Symbol.A m N (inverseP m i j,0) =
      (N • (((half A)^2 * m.b i j) • m.q - selector i j), 0) := by
  rw [Symbol.A_eq]
  apply Prod.ext
  · funext a b
    simp only [Symbol.K,inverseP_lower,inverseP_trace,Pi.smul_apply,Pi.sub_apply,smul_eq_mul]
    calc
      _ = (m.v*m.w) * (N * ((half A - (half A)^2) * m.b i j * m.q a b -
              selector i j a b)) := by ring
      _ = _ := by
        rw [m.volume,one_mul,show half A - (half A)^2 = (half A)^2 by
          linear_combination -(half A) * (two_half (R := A))]
  · simp

theorem inverseP_contract (N : A) (i j k l : I) :
    Symbol.contract (inverseP m i j,0) (Symbol.A m N (inverseP m k l,0)) =
      N*m.v*(half A * (m.b k i * m.b l j + m.b k j * m.b l i) -
         (half A - (half A)^3) * m.b i j * m.b k l) := by
  rw [inverseP_action,Symbol.contract,zero_mul,add_zero,pair_mul,pair_sub,pair_mul,
    pair_comm _ m.q,inverseP_trace,pair_comm _ (selector k l),
    pair_selector _ _ (inverseP_sym _ _ _)]
  simp only [inverseP,Pi.smul_apply,Pi.sub_apply,smul_eq_mul,both_selector]
  ring

#print axioms inverseP_pair
#print axioms inverseP_action
#print axioms inverseP_contract
end ADM.Quantum.Forced
