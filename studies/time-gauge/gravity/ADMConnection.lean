import ADMFields

/-! # Covariant differentiation and variation of the Levi-Civita connection

A symmetric contravariant tensor T denotes the variation of q with both
indices raised. Thus δqⁱʲ = -Tⁱʲ. We construct the connection variation
and verify torsion, metric compatibility, and the volume trace equation.
-/
noncomputable section
namespace ADM
open Finset
variable {R : Type} [CommRing R]

def slice (G : Connection R) (k : I) : Tensor R := fun i j => G i k j
def trace (G : Connection R) : Vec R := fun k => diag (slice G k)
def top (G : Connection R) (X : Tensor R) : Vec R := fun i => pair X (G i)

omit [CommRing R] in
theorem transpose_transpose (A : Tensor R) : transpose (transpose A) = A := rfl

theorem transpose_act (A B : Tensor R) :
    transpose (act A B) = act (transpose B) (transpose A) := by
  ext i j
  simp only [transpose, act, mul_comm]

theorem transpose_add (A B : Tensor R) :
    transpose (A + B) = transpose A + transpose B := rfl

theorem act_assoc (A B D : Tensor R) : act (act A B) D = act A (act B D) := by
  ext i j
  simp only [act, sum_mul, mul_sum, mul_assoc]
  rw [sum_comm]

theorem act_delta (A : Tensor R) : act A delta = A := by
  ext i j
  simp [act, delta]

theorem delta_act (A : Tensor R) : act delta A = A := by
  ext i j
  simp [act, delta]

theorem act_add (A B D : Tensor R) : act A (B + D) = act A B + act A D := by
  ext i j
  simp only [act, Pi.add_apply, mul_add, sum_add_distrib]

theorem add_act (A B D : Tensor R) : act (A + B) D = act A D + act B D := by
  ext i j
  simp only [act, Pi.add_apply, add_mul, sum_add_distrib]

theorem pair_act (A B D : Tensor R) : pair A (act B D) = pair (act (transpose B) A) D := by
  simp only [pair, act, transpose, sum_mul, mul_sum]
  conv_rhs =>
    enter [2, k]
    rw [sum_comm]
  rw [sum_comm (f := fun k i => ∑ j, B i k * A i j * D k j)]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem pair_act_right (A B D : Tensor R) :
    pair A (act B D) = pair (act A (transpose D)) B := by
  rw [← transpose_transpose (act B D), pair_transpose, transpose_act, pair_act,
    pair_transpose, transpose_act, transpose_transpose]
  rfl

theorem pair_delta (A : Tensor R) : pair delta A = diag A := by simp [pair, delta, diag]

theorem both_act (A B : Tensor R) : both A B = act A (act B (transpose A)) := by
  ext i j
  simp only [both, act, transpose]
  exact sum_congr rfl fun _ _ => congrArg (_ * ·) (sum_congr rfl fun _ _ => mul_comm _ _)

variable [Algebra ℝ R] {C : Chart R}

def dT (C : Chart R) (k : I) (A : Tensor R) : Tensor R := fun i j => C.d k (A i j)
def grad (C : Chart R) (f : R) : Vec R := fun i => C.d i f

theorem dT_act (k : I) (A B : Tensor R) :
    dT C k (act A B) = act (dT C k A) B + act A (dT C k B) := by
  ext i j
  simp only [dT, act, map_sum, Derivation.leibniz, smul_eq_mul, Pi.add_apply, sum_add_distrib]
  rw [add_comm]
  congr 1
  exact sum_congr rfl fun _ _ => mul_comm _ _

theorem dT_delta (k : I) : dT C k delta = 0 := by
  ext i j
  simp [dT, delta, apply_ite]

theorem dT_pair (k : I) (A B : Tensor R) :
    C.d k (pair A B) = pair (dT C k A) B + pair A (dT C k B) := by
  simp only [dT, pair, map_sum, Derivation.leibniz, smul_eq_mul, sum_add_distrib]
  rw [add_comm]
  congr 1
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_comm _ _

namespace Metric
variable (g : Metric C)

/-- Ordinary covariant derivative of a contravariant tensor of weight zero. -/
def cov (T : Tensor R) (k : I) : Tensor R :=
  dT C k T + (act (slice g.G k) T + act T (transpose (slice g.G k)))

theorem dq (k : I) :
    dT C k g.q = act (transpose (slice g.G k)) g.q + act g.q (slice g.G k) := by
  ext i j
  simp only [dT, g.metric, act, transpose, slice, Pi.add_apply, sum_add_distrib]
  congr 1
  exact sum_congr rfl fun _ _ => mul_comm _ _

theorem db (k : I) :
    dT C k g.b + (act (slice g.G k) g.b + act g.b (transpose (slice g.G k))) = 0 := by
  have h := congrArg (dT C k) g.inverse
  rw [dT_act, dT_delta, dq, act_add, ← act_assoc g.b g.q, g.inverse, delta_act] at h
  have y := congrArg (fun D => act D g.b) h
  have z : act 0 g.b = 0 := by ext i j; simp [act]
  simp only [add_act, act_assoc, g.reverse, act_delta, z] at y
  rw [add_comm (act (slice g.G k) g.b)]
  exact y

theorem cov_inverse (k : I) : g.cov g.b k = 0 := g.db k

theorem cov_sym {T : Tensor R} (ht : Sym T) (k : I) : Sym (g.cov T k) := by
  have h : transpose (dT C k T) = dT C k T :=
    funext fun i => funext fun j => congrArg _ (ht j i)
  have s : transpose (g.cov T k) = g.cov T k := by
    simp only [cov, transpose_add, transpose_act, sym_transpose ht, transpose_transpose, h]
    rw [add_comm (act T _)]
  exact fun i j => congrFun (congrFun s j) i

theorem contract_cov (T : Tensor R) (k : I) :
    pair g.q (g.cov T k) = C.d k (pair g.q T) := by
  rw [dT_pair, dq, pair_comm (_ + _), pair_add, pair_comm T, pair_comm T,
    cov, pair_add, pair_add, pair_act, pair_act_right g.q T, transpose_transpose]
  abel

/-- Lower all free indices of ∇T and solve the three cyclic permutations
of the linearized metric equation. -/
def lowered (T : Tensor R) (k : I) := both g.q (g.cov T k)
def changeLow (T : Tensor R) (a k l : I) :=
  half R * (g.lowered T k a l + g.lowered T l a k - g.lowered T a k l)
def change (T : Tensor R) : Connection R :=
  fun i k l => ∑ a, g.b i a * g.changeLow T a k l

theorem lowered_sym {T : Tensor R} (ht : Sym T) (k : I) : Sym (g.lowered T k) :=
  both_sym g.q (g.cov_sym ht k)

theorem change_sym {T : Tensor R} (ht : Sym T) (i k l : I) :
    g.change T i k l = g.change T i l k := by
  unfold change changeLow
  apply sum_congr rfl
  intro a _
  rw [g.lowered_sym ht a k l, add_comm (g.lowered T l a k)]

theorem change_low {T : Tensor R} (ht : Sym T) (k : I) :
    slice (g.changeLow T) k + transpose (slice (g.changeLow T) k) = g.lowered T k := by
  ext a l
  simp only [slice, changeLow, transpose, Pi.add_apply]
  rw [g.lowered_sym ht k l a, g.lowered_sym ht a l k, g.lowered_sym ht l k a]
  linear_combination g.lowered T k a l * (two_half (R := R))

/-- Both torsion and the metric equation hold to first order. -/
theorem change_metric {T : Tensor R} (ht : Sym T) (k : I) :
    act (slice (g.change T) k) g.b + act g.b (transpose (slice (g.change T) k)) =
    g.cov T k := by
  have e : slice (g.change T) k = act g.b (slice (g.changeLow T) k) := rfl
  have c := congrArg (both g.b) (g.change_low ht k)
  rw [lowered, both_cancel _ _ g.inverse, both_add, both_act, both_act, sym_transpose g.sb] at c
  rw [e, transpose_act, sym_transpose g.sb, act_assoc]
  exact c

theorem change_trace {T : Tensor R} (ht : Sym T) (k : I) :
    2 * trace (g.change T) k = C.d k (pair g.q T) := by
  rw [← g.contract_cov T, ← g.change_metric ht, pair_add, pair_act_right, sym_transpose g.sb,
    g.reverse, pair_delta, pair_act, sym_transpose g.sb, g.inverse, pair_transpose,
    sym_transpose delta_sym, pair_delta, two_mul]
  rfl

end Metric
#print axioms Metric.cov_inverse
#print axioms Metric.contract_cov
#print axioms Metric.change_sym
#print axioms Metric.change_metric
#print axioms Metric.change_trace
end ADM
