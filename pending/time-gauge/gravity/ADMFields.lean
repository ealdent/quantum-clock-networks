import FluxPairing

/-!
# ADM fields and tensor contractions in three spatial dimensions

The chart and closed-slice integral are shared with the electric-field
model. Here the metric, scalar and their canonical momenta are entirely
different dynamical fields. Indices range over all three directions.
-/
noncomputable section
namespace ADM
open Finset
abbrev I := Fin 3
abbrev Vec (R : Type) := I → R
abbrev Tensor (R : Type) := I → I → R
abbrev Connection (R : Type) := I → I → I → R
abbrev Chart (R : Type) [CommRing R] [Algebra ℝ R] := Electric.Chart I R
abbrev Integral {R : Type} [CommRing R] [Algebra ℝ R] (C : Chart R) :=
  Electric.Chart.Integral C

variable {R : Type} [CommRing R]

def Sym (A : Tensor R) : Prop := ∀ i j, A i j = A j i

/-- Full contraction. For a symmetric tensor there is no independent
second copy of the off-diagonal components in the variational formula. -/
def pair (A B : Tensor R) : R := ∑ i, ∑ j, A i j * B i j

def diag (A : Tensor R) : R := ∑ i, A i i

/-- Apply a metric or inverse metric to a covector or vector. -/
def applyVec (A : Tensor R) (v : Vec R) : Vec R := fun i => ∑ j, A i j * v j

/-- Apply the tensor A to both indices of B. -/
def both (A B : Tensor R) : Tensor R :=
  fun i j => ∑ k, A i k * ∑ l, A j l * B k l

/-- The tensor derivative terms supplied by a connection matrix G. -/
def act (G B : Tensor R) : Tensor R :=
  fun i j => ∑ k, G i k * B k j

def transpose (A : Tensor R) : Tensor R := fun i j => A j i

def delta : Tensor R := fun i j => if i = j then 1 else 0

theorem delta_sym : Sym (delta : Tensor R) := by
  intro i j
  simp [delta, eq_comm]

theorem delta_both (B : Tensor R) : both delta B = B := by
  ext i j
  simp [both, delta]

theorem pair_comm (A B : Tensor R) : pair A B = pair B A := by
  simp only [pair, mul_comm]

theorem pair_add (A B D : Tensor R) : pair A (B + D) = pair A B + pair A D := by
  simp only [pair, Pi.add_apply, mul_add, sum_add_distrib]

theorem pair_sub (A B D : Tensor R) : pair A (B - D) = pair A B - pair A D := by
  simp only [pair, Pi.sub_apply, mul_sub, sum_sub_distrib]

theorem pair_mul (A B : Tensor R) (f : R) : pair A (f • B) = f * pair A B := by
  simp only [pair, Pi.smul_apply, smul_eq_mul, mul_left_comm f, mul_sum]

theorem pair_transpose (A B : Tensor R) : pair A (transpose B) = pair (transpose A) B := by
  unfold pair transpose
  rw [sum_comm]

omit [CommRing R] in
theorem sym_transpose {A : Tensor R} (h : Sym A) : transpose A = A :=
  funext fun i => funext fun j => h j i

theorem both_add (A B D : Tensor R) : both A (B + D) = both A B + both A D := by
  ext i j
  simp only [both, Pi.add_apply, mul_add, sum_add_distrib]

theorem both_sub (A B D : Tensor R) : both A (B - D) = both A B - both A D := by
  ext i j
  simp only [both, Pi.sub_apply, mul_sub, sum_sub_distrib]

theorem both_mul (A B : Tensor R) (f : R) : both A (f • B) = f • both A B := by
  ext i j
  simp only [both, Pi.smul_apply, smul_eq_mul, mul_sum, mul_left_comm f]

theorem both_transpose (A B : Tensor R) : both A (transpose B) = transpose (both A B) := by
  ext i j
  simp only [both, transpose, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem both_sym (A : Tensor R) {B : Tensor R} (h : Sym B) : Sym (both A B) := by
  have e := both_transpose A B
  rw [sym_transpose h] at e
  exact fun i j => congrFun (congrFun e i) j

/-- The same index change can be made on either side of the pairing. -/
theorem pair_both (A B D : Tensor R) (h : Sym A) :
    pair B (both A D) = pair D (both A B) := by
  have one (X Y G : Tensor R) : pair X (act G Y) = pair (transpose (act (transpose G) X)) (transpose Y) := by
    simp only [pair, act, transpose, mul_sum, sum_mul]
    rw [sum_comm]
    apply sum_congr rfl
    intro j _
    rw [sum_comm]
    apply sum_congr rfl
    intro k _
    exact sum_congr rfl fun _ _ => by ring
  have e (X : Tensor R) : both A X = act A (transpose (act A (transpose X))) := rfl
  rw [e, one, sym_transpose h]
  have tt (X : Tensor R) : transpose (transpose X) = X := rfl
  rw [tt, one, sym_transpose h, pair_transpose, tt, pair_comm]
  change pair (transpose D) (both A (transpose B)) = _
  rw [both_transpose, pair_transpose, tt]

theorem sum_hit (A B : Tensor R) (h : act A B = delta) (v : Vec R) (i : I) :
    ∑ k, A i k * ∑ l, B k l * v l = v i := by
  simp only [mul_sum, ← mul_assoc]
  rw [sum_comm]
  have eq (l : I) : ∑ k, A i k * B k l = delta i l := congrFun (congrFun h i) l
  simp_rw [← sum_mul, eq]
  simp [delta]

theorem both_cancel (A B : Tensor R) (h : act A B = delta) (T : Tensor R) :
    both A (both B T) = T := by
  ext i j
  have aux (k : I) :
      ∑ l, A j l * (∑ a, B k a * ∑ b, B l b * T a b) = ∑ a, B k a * T a j := by
    simp only [mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro a _
    rw [← sum_hit A B h (T a) j]
    simp only [mul_sum]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _
  unfold both
  simp_rw [aux]
  exact sum_hit A B h (fun a => T a j) i

variable [Algebra ℝ R]

def half (R : Type) [CommRing R] [Algebra ℝ R] := algebraMap ℝ R (1 / 2)

theorem two_half : 2 * half R = 1 := by
  have e := congrArg (algebraMap ℝ R) (show (2 : ℝ) * (1/2) = 1 by norm_num)
  simpa only [map_mul, map_ofNat, map_one] using e

theorem d_half (C : Chart R) (i : I) : C.d i (half R) = 0 := by
  exact Derivation.map_algebraMap _ _

/-- Geometric input. q and b are a symmetric metric and inverse,
v is its volume density and w the reciprocal. The compatibility equations
are those of the torsion-free connection and parallel volume density.
No equation of motion or constraint is imposed. -/
structure Metric (C : Chart R) where
  q : Tensor R
  b : Tensor R
  v : R
  w : R
  G : Connection R
  sq : Sym q
  sb : Sym b
  inverse : act b q = delta
  volume : v * w = 1
  torsion : ∀ k i j, G k i j = G k j i
  metric : ∀ k i j, C.d k (q i j) = ∑ l, (G l k i * q l j + G l k j * q i l)
  parallel : ∀ k, C.d k v = v * ∑ i, G i k i

namespace Metric
variable {C : Chart R} (g : Metric C)

theorem reverse : act g.q g.b = delta := by
  ext i j
  rw [delta_sym i j, ← g.inverse]
  simp only [act]
  exact sum_congr rfl fun k _ => by rw [g.sq i k, g.sb k j, mul_comm]

theorem lower_inverse : both g.q g.b = g.q := by
  ext i j
  unfold both
  have eq (k : I) : ∑ l, g.q j l * g.b k l = delta j k := by
    simpa only [act, g.sb k] using congrFun (congrFun g.reverse j) k
  simp_rw [eq]
  simp [delta]

theorem trace_dim : pair g.q g.b = 3 := by
  have eq (i : I) : ∑ j, g.q i j * g.b i j = (1 : R) := by
    have e := congrFun (congrFun g.reverse i) i
    simpa only [act, g.sb i, delta, if_true] using e
  simp [pair, eq, sum_const, Finset.card_univ, Fintype.card_fin]

end Metric
#print axioms pair_both
#print axioms both_cancel
#print axioms Metric.trace_dim
end ADM
