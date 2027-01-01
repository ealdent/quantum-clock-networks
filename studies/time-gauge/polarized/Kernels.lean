import Outgrow
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Exponential

/- Tables of overlaps. A function of two arguments is kind if every finite table of its values is the table of the overlaps of some vectors. Sums, products, limits and exponentials of kind functions are kind. -/
namespace Kernels
open scoped ComplexConjugate ComplexOrder Matrix
open Filter Topology

variable {X Y : Type*}

/-- Every finite table of values is positive. -/
def Kind (k : X → X → ℂ) : Prop := ∀ (ι : Type) [Fintype ι] (x : ι → X), (Matrix.of fun i j => k (x i) (x j)).PosSemidef

theorem Kind.pull {k : X → X → ℂ} (h : Kind k) (f : Y → X) : Kind fun x y => k (f x) (f y) := fun ι _ x => h ι fun i => f (x i)

theorem value (M : X → X → ℂ) {ι : Type} [Fintype ι] (x : ι → X) (a : ι → ℂ) : star a ⬝ᵥ ((Matrix.of fun i j => M (x i) (x j)) *ᵥ a) = Outgrow.form (fun i j => M (x i) (x j)) a a := by
  simp only [Outgrow.form, dotProduct, Matrix.mulVec, Matrix.of_apply, Finset.mul_sum, Pi.star_apply, RCLike.star_def, mul_assoc]

/-- A function is kind if it is reflected by conjugation and no combination has a negative length. -/
theorem Kind.of {k : X → X → ℂ} (herm : ∀ x y, conj (k x y) = k y x) (pos : ∀ (ι : Type) [Fintype ι] (x : ι → X) (a : ι → ℂ), 0 ≤ (Outgrow.form (fun i j => k (x i) (x j)) a a).re) : Kind k := fun ι _ x => by
  refine ⟨Matrix.IsHermitian.ext fun i j => herm _ _, fun a => ?_⟩
  rw [value]
  refine Complex.nonneg_iff.mpr ⟨pos ι x a, ?_⟩
  have := Outgrow.form_conj (K := fun i j => k (x i) (x j)) (fun i j => herm _ _) a a
  exact (Complex.conj_eq_iff_im.mp this).symm

theorem Kind.herm {k : X → X → ℂ} (h : Kind k) (x y : X) : conj (k x y) = k y x := by
  have := (h Bool fun b => if b then x else y).1
  exact this.apply false true

theorem Kind.pos {k : X → X → ℂ} (h : Kind k) {ι : Type} [Fintype ι] (x : ι → X) (a : ι → ℂ) : 0 ≤ (Outgrow.form (fun i j => k (x i) (x j)) a a).re := by
  have := (h ι x).2 a
  rw [value] at this
  exact (Complex.nonneg_iff.mp this).1

theorem Kind.add {k l : X → X → ℂ} (hk : Kind k) (hl : Kind l) : Kind fun x y => k x y + l x y := fun ι _ x => (hk ι x).add (hl ι x)

theorem kind_zero : Kind fun _ _ : X => (0 : ℂ) := fun _ _ _ => Matrix.PosSemidef.zero

theorem kind_rank (c : X → ℂ) : Kind fun x y => conj (c x) * c y :=
  Kind.of (fun x y => by simp [mul_comm]) fun ι _ x a => by
    have : Outgrow.form (fun i j => conj (c (x i)) * c (x j)) a a = conj (∑ i, c (x i) * a i) * ∑ i, c (x i) * a i := by
      simp only [Outgrow.form, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [this, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re]
    exact Complex.normSq_nonneg _

theorem kind_one : Kind fun _ _ : X => (1 : ℂ) := by simpa using kind_rank fun _ : X => (1 : ℂ)

set_option linter.deprecated false in
/-- Products of kind functions are kind. -/
theorem Kind.mul {k l : X → X → ℂ} (hk : Kind k) (hl : Kind l) : Kind fun x y => k x y * l x y :=
  Kind.of (fun x y => by rw [map_mul, hk.herm, hl.herm]) fun ι _ x a => by
    obtain ⟨B, hB⟩ := Matrix.posSemidef_iff_eq_conjTranspose_mul_self.mp (hk ι x)
    have e : ∀ i j, k (x i) (x j) = ∑ m, conj (B m i) * B m j := fun i j => by
      have := congrFun (congrFun hB i) j
      simpa [Matrix.mul_apply] using this
    have : Outgrow.form (fun i j => k (x i) (x j) * l (x i) (x j)) a a = ∑ m, Outgrow.form (fun i j => l (x i) (x j)) (fun i => B m i * a i) fun i => B m i * a i := by
      simp only [Outgrow.form, e, Finset.sum_mul, Finset.mul_sum, map_mul]
      rw [Finset.sum_comm' (s := Finset.univ) (t := fun _ => Finset.univ) (s' := fun _ => Finset.univ) (t' := Finset.univ) (by simp)]
      conv_rhs => rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun j _ => by ring
    rw [this, Complex.re_sum]
    exact Finset.sum_nonneg fun m _ => hl.pos _ _

theorem Kind.pow {k : X → X → ℂ} (h : Kind k) : ∀ n : ℕ, Kind fun x y => k x y ^ n
  | 0 => by simpa using kind_one
  | n + 1 => by simpa only [pow_succ] using (Kind.pow h n).mul h

theorem Kind.scale {k : X → X → ℂ} (h : Kind k) {r : ℝ} (hr : 0 ≤ r) : Kind fun x y => (r : ℂ) * k x y := by
  have : Kind fun x y => conj ((fun _ : X => ((√r : ℝ) : ℂ)) x) * (fun _ : X => ((√r : ℝ) : ℂ)) y * k x y := (kind_rank _).mul h
  simpa only [Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt hr] using this

theorem Kind.sum {κ : Type*} (s : Finset κ) {k : κ → X → X → ℂ} (h : ∀ i ∈ s, Kind (k i)) : Kind fun x y => ∑ i ∈ s, k i x y := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using kind_zero
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- Limits of kind functions are kind. -/
theorem Kind.limit {k : ℕ → X → X → ℂ} {l : X → X → ℂ} (h : ∀ n, Kind (k n)) (t : ∀ x y, Tendsto (fun n => k n x y) atTop (𝓝 (l x y))) : Kind l :=
  Kind.of (fun x y => tendsto_nhds_unique ((Complex.continuous_conj.tendsto _).comp (t x y)) (by simpa only [Function.comp_def, (h _).herm] using t y x)) fun ι _ x a =>
    ge_of_tendsto' ((Complex.continuous_re.tendsto _).comp (tendsto_finset_sum _ fun i _ => tendsto_finset_sum _ fun j _ => ((t (x i) (x j)).const_mul (conj (a i))).mul_const (a j))) fun n => (h n).pos x a

/-- The exponential of a kind function is kind. -/
theorem Kind.exp {k : X → X → ℂ} (h : Kind k) : Kind fun x y => Complex.exp (k x y) := by
  refine Kind.limit (k := fun n x y => ∑ m ∈ Finset.range n, ((1 / (m.factorial : ℝ) : ℝ) : ℂ) * k x y ^ m) (fun n => Kind.sum _ fun m _ => (h.pow m).scale (by positivity)) fun x y => ?_
  have := (NormedSpace.expSeries_div_hasSum_exp ℂ (k x y)).tendsto_sum_nat
  rw [← Complex.exp_eq_exp_ℂ] at this
  refine this.congr fun n => Finset.sum_congr rfl fun m _ => ?_
  push_cast
  ring

/-- Sum over the letters of two lists. -/
def pairs (f : X → X → ℂ) (u w : List X) : ℂ := (u.map fun y => (w.map fun z => f y z).sum).sum

/-- If a function of letters is kind, so is its sum over the letters of lists. -/
theorem Kind.lists {f : X → X → ℂ} (h : Kind f) : Kind (pairs f) := by
  have fin : ∀ (g : X → ℂ) (u : List X), (u.map g).sum = ∑ i : Fin u.length, g u[i.1] := fun g u => (Fin.sum_univ_fun_getElem u g).symm
  refine Kind.of (fun u w => ?_) fun ι _ x a => ?_
  · simp only [pairs, fin, map_sum, h.herm]
    exact Finset.sum_comm
  · have : Outgrow.form (fun i j => pairs f (x i) (x j)) a a = Outgrow.form (ι := Σ i, Fin (x i).length) (fun k l => f (x k.1)[k.2.1] (x l.1)[l.2.1]) (fun k => a k.1) fun k => a k.1 := by
      simp only [Outgrow.form, pairs, fin, Fintype.sum_sigma, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
    rw [this]
    exact h.pos (ι := Σ i, Fin (x i).length) (fun k => (x k.1)[k.2.1]) _

/-- The sums whose exponentials tend to `1 / (1 - z)`. -/
noncomputable def part (n : ℕ) (z : ℂ) : ℂ := ∑ k ∈ Finset.range n, z ^ (k + 1) / (k + 1)

/-- The exponentials of the sums tend to `1 / (1 - z)`. -/
theorem part_tends {z : ℂ} (hz : ‖z‖ < 1) : Tendsto (fun n => Complex.exp (part n z)) atTop (𝓝 (1 / (1 - z))) := by
  have ne : (1 : ℂ) - z ≠ 0 := fun h => by
    rw [← sub_eq_zero.mp h, norm_one] at hz
    exact lt_irrefl _ hz
  have pos : 0 < 1 - ‖z‖ := by linarith
  -- the function whose change is small
  let g : ℕ → ℝ → ℂ := fun n x => Complex.exp (part n (z * x)) * (1 - z * x)
  have dp : ∀ (n : ℕ) (x : ℝ), HasDerivAt (fun x : ℝ => part n (z * x)) (z * ∑ k ∈ Finset.range n, (z * x) ^ k) x := fun n x => by
    have one : HasDerivAt (fun x : ℝ => z * (x : ℂ)) z x := by simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul z
    have : HasDerivAt (fun x : ℝ => ∑ k ∈ Finset.range n, (z * (x : ℂ)) ^ (k + 1) / (k + 1)) (∑ k ∈ Finset.range n, ((k + 1 : ℕ) * (z * x) ^ k * z) / (k + 1)) x := HasDerivAt.fun_sum fun k _ => by
      simpa using (one.pow (k + 1)).div_const ((k : ℂ) + 1)
    convert this using 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have : (k : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
    push_cast
    field_simp
  have dg : ∀ (n : ℕ) (x : ℝ), HasDerivAt (g n) (-(Complex.exp (part n (z * x)) * z * (z * x) ^ n)) x := fun n x => by
    have one : HasDerivAt (fun x : ℝ => 1 - z * (x : ℂ)) (-z) x := by simpa using ((Complex.ofRealCLM.hasDerivAt (x := x)).const_mul z).const_sub 1
    have := (dp n x).cexp.mul one
    convert this using 1
    have geo := mul_neg_geom_sum (z * (x : ℂ)) n
    linear_combination (-(Complex.exp (part n (z * x)) * z)) * geo
  have small : ∀ (n : ℕ) (x : ℝ), x ∈ Set.Ico (0 : ℝ) 1 → ‖-(Complex.exp (part n (z * x)) * z * (z * x) ^ n)‖ ≤ Real.exp (1 / (1 - ‖z‖)) * ‖z‖ ^ n := fun n x hx => by
    have zx : ‖z * (x : ℂ)‖ ≤ ‖z‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hx.1]
      exact mul_le_of_le_one_right (norm_nonneg _) hx.2.le
    have bound : ‖part n (z * x)‖ ≤ 1 / (1 - ‖z‖) := by
      calc ‖part n (z * x)‖ ≤ ∑ k ∈ Finset.range n, ‖(z * (x : ℂ)) ^ (k + 1) / (k + 1)‖ := norm_sum_le _ _
        _ ≤ ∑ k ∈ Finset.range n, ‖z‖ ^ k := Finset.sum_le_sum fun k _ => by
          rw [norm_div, norm_pow]
          have : (1 : ℝ) ≤ ‖(k : ℂ) + 1‖ := by
            have : (k : ℂ) + 1 = ((k + 1 : ℕ) : ℂ) := by push_cast; rfl
            rw [this, Complex.norm_natCast]
            exact_mod_cast Nat.succ_pos k
          refine (div_le_self (by positivity) this).trans ?_
          calc ‖z * (x : ℂ)‖ ^ (k + 1) ≤ ‖z‖ ^ (k + 1) := pow_le_pow_left₀ (norm_nonneg _) zx _
            _ ≤ ‖z‖ ^ k := pow_le_pow_of_le_one (norm_nonneg _) hz.le (Nat.le_succ k)
        _ ≤ 1 / (1 - ‖z‖) := by
          rw [le_div_iff₀ pos, geom_sum_mul_neg]
          linarith [pow_nonneg (norm_nonneg z) n]
    rw [norm_neg, norm_mul, norm_mul, norm_pow, Complex.norm_exp]
    have a : Real.exp (part n (z * x)).re ≤ Real.exp (1 / (1 - ‖z‖)) := Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans bound)
    calc Real.exp (part n (z * x)).re * ‖z‖ * ‖z * (x : ℂ)‖ ^ n ≤ Real.exp (1 / (1 - ‖z‖)) * 1 * ‖z‖ ^ n := by gcongr
      _ = _ := by rw [mul_one]
  have near : ∀ n, ‖g n 1 - g n 0‖ ≤ Real.exp (1 / (1 - ‖z‖)) * ‖z‖ ^ n := fun n =>
    norm_image_sub_le_of_norm_deriv_le_segment_01' (fun x _ => (dg n x).hasDerivWithinAt) (small n)
  have lim : Tendsto (fun n => g n 1 - g n 0) atTop (𝓝 0) := squeeze_zero_norm near (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg z) hz).const_mul (Real.exp (1 / (1 - ‖z‖))))
  have zero : ∀ n, g n 0 = 1 := fun n => by simp [g, part]
  have := (lim.add_const 1).div_const (1 - z)
  rw [zero_add] at this
  refine this.congr fun n => ?_
  simp only [zero, g, Complex.ofReal_one, mul_one, sub_add_cancel]
  exact mul_div_cancel_right₀ _ ne

/-- One over a sum of points with positive real parts is kind. -/
theorem kind_inverse {f : X → ℂ} (hf : ∀ x, 0 < (f x).re) : Kind fun x y => 1 / (conj (f x) + f y) := by
  have ne : ∀ x y, conj (f x) + f y ≠ 0 := fun x y h => by
    have := congrArg Complex.re h
    simp only [Complex.add_re, Complex.conj_re, Complex.zero_re] at this
    linarith [hf x, hf y]
  have herm : ∀ x y, conj (1 / (conj (f x) + f y)) = 1 / (conj (f y) + f x) := fun x y => by
    rw [map_div₀, map_one, map_add, Complex.conj_conj, add_comm]
  refine Kind.of herm fun ι _ x a => ?_
  refine Outgrow.nowhere (K := fun i j => 1 / (conj (f (x i)) + f (x j))) (fun i j => herm _ _) (e := fun i => f (x i)) (fun i => hf _) (h := fun _ _ => 0) (fun _ => 0) (fun i j h => absurd rfl h) (fun b => ?_) a
  have e : Outgrow.form (fun i j => 1 / (conj (f (x i)) + f (x j))) b (Outgrow.flow (fun i => f (x i)) (fun _ _ => 0) b) + conj (Outgrow.form (fun i j => 1 / (conj (f (x i)) + f (x j))) b (Outgrow.flow (fun i => f (x i)) (fun _ _ => 0) b)) = conj (∑ i, b i) * ∑ i, b i := by
    rw [Outgrow.form_conj (fun i j => herm _ _)]
    simp only [Outgrow.form, Outgrow.flow, zero_mul, Finset.sum_const_zero, add_zero, map_mul, map_sum, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have := ne (x j) (x i)
    field_simp
    ring
  have r := congrArg Complex.re e
  rw [Complex.add_re, Complex.conj_re, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re] at r
  linarith [Complex.normSq_nonneg (∑ i, b i)]

#print axioms Kind.pull
#print axioms value
#print axioms Kind.of
#print axioms Kind.herm
#print axioms Kind.pos
#print axioms Kind.add
#print axioms kind_zero
#print axioms kind_rank
#print axioms kind_one
#print axioms Kind.mul
#print axioms Kind.pow
#print axioms Kind.scale
#print axioms Kind.sum
#print axioms Kind.limit
#print axioms Kind.exp
#print axioms Kind.lists
#print axioms part_tends
#print axioms kind_inverse
end Kernels
