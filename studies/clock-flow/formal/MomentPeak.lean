import ClockFlow.OneInterval
import Mathlib.Analysis.SpecificLimits.Normed

/-! An elementary support test for signed moment sequences. Powers of
an explicit polynomial concentrate near a point with nonzero density. -/
noncomputable section
namespace ClockFlow.Support
open Filter Topology MeasureTheory
variable {r p s x : ℝ} {n : ℕ}

def peak (n : ℕ) (y : ℝ) := y^n*(1+n*(1-y))
def price (n : ℕ) (q : ℝ) := q^n*(1+2*(n:ℝ))

theorem drop (n : ℕ) (y : ℝ) :
    peak n y - peak (n+1) y = (n+1:ℝ)*y^n*(1-y)^2 := by
  rw [peak,peak,pow_succ]
  push_cast
  ring

theorem summit (n : ℕ) (hx : 0 ≤ x) :
    peak (n+1) x ≤ 1-(1-x)^2 := by
  induction n with
  | zero => simp [peak]; linarith
  | succ n h =>
    exact (sub_nonneg.mp (by rw [drop]; positivity :
      0 ≤ peak (n+1) x - peak (n+1+1) x)).trans h

theorem small_peak (q : ℝ) (q0 : 0 ≤ q) (q1 : q < 1) :
    ∃ n : ℕ, 0 < n ∧ price n q < 1 := by
  have a := tendsto_self_mul_const_pow_of_lt_one q0 q1
  have b := tendsto_pow_atTop_nhds_zero_of_lt_one q0 q1
  have h : Tendsto (fun n => price n q) atTop (𝓝 0) := by
    have c := b.add (a.const_mul 2)
    simp only [mul_zero,add_zero] at c
    exact c.congr fun n => by simp only [price]; ring
  exact ((eventually_gt_atTop 0).and (h.eventually_lt_const zero_lt_one)).exists

theorem choose_peak (f : ℝ → ℝ) (hr : 0 < r) (hx : x ∈ Set.Icc (0:ℝ) 1)
    (e : r < x) (h : f x ≠ 0) :
    ∃ (n : ℕ) (p : ℝ), 0 < n ∧ p ∈ Set.Icc (0:ℝ) 1 ∧ f p ≠ 0 ∧ r < p ∧
      price n (r/p) < 1 ∧
      ∀ y ∈ Set.Icc (0:ℝ) 1, f y ≠ 0 → 0 ≤ peak n (y/p) := by
  let A := {y | y ∈ Set.Icc (0:ℝ) 1 ∧ f y ≠ 0}
  let s := sSup A
  have ne : A.Nonempty := ⟨x,hx,h⟩
  have top : BddAbove A := ⟨1,fun y hy => hy.1.2⟩
  have xs : x ≤ s := le_csSup top (show x ∈ A from ⟨hx,h⟩)
  obtain ⟨z,rz,zx⟩ := exists_between e
  have zp := hr.trans rz
  obtain ⟨n,n0,n1⟩ := small_peak (r/z) (by positivity) ((div_lt_one zp).mpr rz)
  have sp := (hr.trans e).trans_le xs
  have v : (n:ℝ)*s/(n+1) < s := (div_lt_iff₀ (by positivity)).mpr (by linarith)
  obtain ⟨p,hp,b⟩ := exists_lt_of_lt_csSup ne (max_lt (zx.trans_le xs) v)
  obtain ⟨l,j⟩ := max_lt_iff.mp b
  have pp := zp.trans l
  refine ⟨n,p,n0,hp.1,hp.2,rz.trans l,?_,?_⟩
  · apply lt_of_le_of_lt _ n1
    unfold price
    gcongr
  intro y hy ny
  have lo : 0 ≤ y := hy.1
  have k : y ≤ s := le_csSup top (show y ∈ A from ⟨hy,ny⟩)
  apply mul_nonneg (by positivity : 0 ≤ (y/p)^n)
  rw [div_lt_iff₀ (by positivity)] at j
  field_simp
  linarith [mul_le_mul_of_nonneg_left k (Nat.cast_nonneg n : (0:ℝ) ≤ n)]

end ClockFlow.Support
