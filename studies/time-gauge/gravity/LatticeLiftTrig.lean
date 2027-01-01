import LatticeChargeFormula

/-! # The finite Fourier algebra on the real three-torus -/
noncomputable section
namespace ADM.Quantum.LatticeLift
open TorusSpace Wheeler Filter
open LocalHessian (sine cosine phase sine_eval cosine_eval)
open LatticeTT (TT Lattice freqSq tensor mode)
open scoped Topology
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 1900000

inductive Trig : R → Prop
  | one : Trig 1
  | wave (p : Lattice) (hp : p ≠ 0) (r : ℝ) : Trig (sine p r)
  | add {a b} (ha : Trig a) (hb : Trig b) : Trig (a+b)
  | scale (t : ℝ) {a} (ha : Trig a) : Trig (t • a)

theorem Trig.zero : Trig 0 := by simpa only [zero_smul] using Trig.scale 0 Trig.one

theorem Trig.constant (t : ℝ) : Trig (constR R t) := by
  have h := Trig.scale t Trig.one
  rwa [Algebra.smul_def,mul_one] at h

theorem Trig.half_const : Trig (half R) := Trig.constant (1/2)

theorem Trig.sine (p : Lattice) (r : ℝ) : Trig (LocalHessian.sine p r) := by
  by_cases h : p = 0
  · subst p
    have e : LocalHessian.sine 0 r = Real.sin r • (1:R) := by
      apply eval_ext
      intro x
      simp [sine_eval,phase,smul_eq_mul]
    rw [e]
    exact Trig.one.scale _
  exact Trig.wave p h r

theorem Trig.cosine (p : Lattice) (r : ℝ) : Trig (LocalHessian.cosine p r) := by
  rw [← LatticeTT.phase_quarter]
  exact Trig.sine _ _

variable {a b : R}

theorem Trig.neg (ha : Trig a) : Trig (-a) := by
  simpa using ha.scale (-1)

theorem Trig.sub (ha : Trig a) (hb : Trig b) : Trig (a-b) := by
  rw [sub_eq_add_neg]
  exact ha.add hb.neg

theorem sine_product (p q : Lattice) (r s : ℝ) :
    Trig (sine p r * sine q s) := by
  have h : sine p r * sine q s + sine p r * sine q s =
      cosine (p-q) (r-s) - cosine (p+q) (r+s) := by
    apply eval_ext
    intro x
    have he : phase (p-q) x = phase p x - phase q x := by
      simp [phase,sub_mul,Finset.sum_sub_distrib]
    have ha : phase (p+q) x = phase p x + phase q x := by
      simp [phase,add_mul,Finset.sum_add_distrib]
    simp only [map_add,map_sub,map_mul,cosine_eval,sine_eval,he,ha]
    rw [show phase p x - phase q x + (r-s) = phase p x + r - (phase q x + s) by ring,
      show phase p x + phase q x + (r+s) = phase p x + r + (phase q x + s) by ring,
      Real.cos_sub,Real.cos_add (phase p x + r) (phase q x + s)]
    ring
  have e := ((Trig.cosine (p-q) (r-s)).sub (Trig.cosine (p+q) (r+s))).scale (1/2)
  rw [← h,← two_smul ℝ,smul_smul,show (1/2:ℝ)*2=1 by norm_num,one_smul] at e
  exact e

theorem Trig.mul (ha : Trig a) (hb : Trig b) : Trig (a*b) := by
  induction ha with
  | one => rwa [one_mul]
  | wave p hp r =>
    induction hb with
    | one => rw [mul_one]; exact Trig.wave p hp r
    | wave q _ s => exact sine_product p q r s
    | add _ _ h k => rw [mul_add]; exact h.add k
    | scale t _ h => rw [mul_smul_comm]; exact h.scale t
  | add _ _ h k => rw [add_mul]; exact h.add k
  | scale t _ h => rw [smul_mul_assoc]; exact h.scale t

theorem Trig.d (ha : Trig a) (j : I) : Trig (chart.d j a) := by
  induction ha with
  | one => rw [Derivation.map_one_eq_zero]; exact Trig.zero
  | wave p _ r =>
    rw [LatticeTT.d_sine]
    exact (Trig.cosine p r).scale _
  | add _ _ h k => rw [map_add]; exact h.add k
  | scale t _ h => rw [Derivation.map_smul]; exact h.scale t

theorem Trig.sum {ι : Type} (s : Finset ι) {f : ι → R} (h : ∀ i ∈ s, Trig (f i)) :
    Trig (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact Trig.zero
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h _ (Finset.mem_insert_self ..)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem Trig.all {f : I → R} (h : ∀ i, Trig (f i)) : Trig (∑ i, f i) :=
  Trig.sum _ (fun i _ => h i)

def Fourier (A : Tensor R) := ∀ i j, Trig (A i j)

theorem tensor_poly (p : Lattice) (A : Tensor ℝ) (r : ℝ) : Fourier (tensor p A r) :=
  fun i j => (Trig.sine p r).scale (A i j)

theorem delta_poly : Fourier delta := by
  intro i j
  unfold delta
  split
  · exact Trig.one
  exact Trig.zero

theorem Fourier.add {A B : Tensor R} (ha : Fourier A) (hb : Fourier B) : Fourier (A+B) :=
  fun i j => (ha i j).add (hb i j)

theorem Fourier.scale {A : Tensor R} (ha : Fourier A) (c : ℝ) : Fourier (c • A) :=
  fun i j => (ha i j).scale c

theorem Fourier.zero : Fourier 0 := fun _ _ => Trig.zero

theorem Fourier.pair {A B : Tensor R} (ha : Fourier A) (hb : Fourier B) : Trig (ADM.pair A B) :=
  Trig.all fun i => Trig.all fun j => (ha i j).mul (hb i j)

#print axioms Trig.mul
#print axioms Trig.d
#print axioms Fourier.pair
end ADM.Quantum.LatticeLift
