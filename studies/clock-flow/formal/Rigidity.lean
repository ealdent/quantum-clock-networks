import ClockFlow.Moments
import Mathlib.Analysis.InnerProductSpace.Basic

/-! The sharp distance inequality, its two exact error terms, and all
excited spectral weights at equality. Complex amplitudes are permitted by
restricting scalars to the real inner product. -/
noncomputable section
namespace ClockFlow.Distance
open Finset
variable {P G : Type*} [Fintype P] [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    {x : P → ℝ} {f g : P → G} {t a : ℝ} {m : ℕ}

def overlap (f g : P → G) (j : P) := inner ℝ (f j) (g j)

structure Ends (m : ℕ) (t a : ℝ) (x : P → ℝ) (f g : P → G) : Prop where
  band : ∀ j, |x j| ≤ 1
  start : ∑ j, ‖f j‖^2 = 1
  stop : ∑ j, ‖g j‖^2 = 1
  moments : Mixed x (overlap f g) t a m

def defect (m : ℕ) (x : ℝ) (u v : G) :=
  ‖wave m x • u + v‖^2 + (1-wave m x ^ 2)*‖u‖^2

theorem slack (h : |t| ≤ 1) (m : ℕ) : 0 ≤ 1-wave m t ^ 2 := by
  have e := bounded h m
  have q := pow_le_pow_left₀ (abs_nonneg _) e 2
  rw [sq_abs,one_pow] at q
  exact sub_nonneg.mpr q

theorem Ends.identity (e : Ends m t a x f g) :
    ∑ j, defect m (x j) (f j) (g j) = 2*(1-a*wave m t) := by
  have d (j : P) : defect m (x j) (f j) (g j) =
      ‖f j‖^2 + ‖g j‖^2 + 2*(wave m (x j)*overlap f g j) := by
    rw [defect,norm_add_sq_real,real_inner_smul_left,norm_smul,Real.norm_eq_abs,
      mul_pow,sq_abs,overlap]
    ring
  simp only [d,sum_add_distrib,← mul_sum,e.start,e.stop,e.moments.filter]
  ring

theorem Ends.bound (e : Ends m t a x f g) : a * wave m t ≤ 1 := by
  have h : 0 ≤ ∑ j, defect m (x j) (f j) (g j) := sum_nonneg
    fun j _ => add_nonneg (sq_nonneg _) (mul_nonneg (slack (e.band j) _) (sq_nonneg _))
  rw [e.identity] at h
  linarith

theorem Ends.rigid (e : Ends m t a x f g) (sat : a*wave m t = 1) (j : P) :
    g j = -wave m (x j) • f j ∧ (f j ≠ 0 → wave m (x j)^2 = 1) := by
  have b (k : P) := mul_nonneg (slack (e.band k) m) (sq_nonneg ‖f k‖)
  have eq : ∑ k, defect m (x k) (f k) (g k) = 0 := by rw [e.identity,sat]; ring
  have z := (sum_eq_zero_iff_of_nonneg (fun k _ => add_nonneg (sq_nonneg _) (b k))).mp eq
    j (mem_univ j)
  have q := sq_nonneg ‖wave m (x j) • f j + g j‖
  have v : ‖wave m (x j) • f j + g j‖^2 = 0 := by linarith [b j]
  have u : wave m (x j) • f j + g j = 0 := norm_eq_zero.mp (by nlinarith)
  refine ⟨by rw [neg_smul]; exact eq_neg_of_add_eq_zero_right u,?_⟩
  intro n
  have r : (1-wave m (x j)^2)*‖f j‖^2 = 0 := by linarith
  exact (sub_eq_zero.mp ((mul_eq_zero.mp r).resolve_right
    (pow_ne_zero _ (norm_ne_zero_iff.mpr n)))).symm

theorem Ends.support (e : Ends m t a x f g) (sat : a*wave m t = 1)
    (hm : 0 < m) (j : P) (h : f j ≠ 0) : x j ∈ nodes m :=
  (peak hm (e.band j)).mp ((e.rigid sat j).2 h)

def weight (m : ℕ) (t a v : ℝ) := a*wave m v * basis m v t / basis m v v

theorem Ends.weights (e : Ends m t a x f g) (sat : a*wave m t = 1)
    (hm : 0 < m) {v : ℝ} (hit : v ∈ nodes m) :
    (∑ j ∈ univ.filter (fun j => x j = v), ‖f j‖^2) = weight m t a v := by
  have ne (j : P) (h : overlap f g j ≠ 0) : x j ∈ nodes m :=
    e.support sat hm j (by intro z; exact h (by simp [overlap,z]))
  have q := e.moments.atom ne hit
  have d : (∑ j ∈ univ.filter (fun j => x j = v), overlap f g j) =
      -wave m v * ∑ j ∈ univ.filter (fun j => x j = v), ‖f j‖^2 := by
    rw [mul_sum]
    exact sum_congr rfl fun j hj => by
      rw [overlap,(e.rigid sat j).1,real_inner_smul_right,real_inner_self_eq_norm_sq,
        (mem_filter.mp hj).2]
  rw [d] at q
  have k : |v| ≤ 1 := by obtain ⟨_,_,rfl⟩ := mem_image.mp hit; exact Real.abs_cos_le_one _
  have r := (peak hm k).mpr hit
  rw [weight,eq_div_iff (basis_nonzero (Or.inr rfl) _)]
  linear_combination -wave m v*q - (∑ j ∈ univ.filter (fun j => x j = v), ‖f j‖^2)*basis m v v*r

end ClockFlow.Distance
