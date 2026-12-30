import EinsteinRotatedTriad

/-! Nonzero physical channels at every scale √(n²+j²), for n positive
and j nonnegative. The orientation makes all three rays forward. -/
noncomputable section
namespace ADM.Quantum.HJ.TensorCubic.Rotate
open TorusSpace Filter Finset
open LatticeTT EinsteinVertex
open Flow.DeSitter Flow.DeSitter.Torus
open TensorForm (Ray Forward forward_ne)
open scoped Topology
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2304
set_option maxHeartbeats 850000

@[local simp] private theorem entry_last {α : Type} (a : α) (b : Fin 2 → α) :
    Matrix.vecCons a b (2:I) = b 1 := rfl

def turn (x y : ℝ) (h : x^2 + y^2 = 1) : Frame where
  mat := ![![x,y,0],![-y,x,0],![0,0,1]]
  left := by
    funext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [act, transpose, Fin.sum_univ_three, delta] <;> nlinarith
  right := by
    funext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [act, transpose, Fin.sum_univ_three, delta] <;> nlinarith

variable (n j : ℕ)

def east (hn : 1 ≤ n) : Ray :=
  ⟨![3*(n:ℤ), -3*(j:ℤ), 0], by left; simp; omega⟩

def north (hn : 1 ≤ n) : Ray :=
  ⟨![4*(j:ℤ), 4*(n:ℤ), 0], by
    by_cases h : j = 0
    · right; left; simp [h]; omega
    · left; simp; omega⟩

def diagonal (hn : 1 ≤ n) : Ray :=
  ⟨(east n j hn).val + (north n j hn).val, by left; simp [east, north]; omega⟩

theorem radius_pos (hn : 1 ≤ n) : 0 < Real.sqrt ((n:ℝ)^2 + (j:ℝ)^2) := by
  have : 0 < n := hn
  positivity

theorem samples_bound (hn : 1 ≤ n) :
    let r := Real.sqrt ((n:ℝ)^2 + (j:ℝ)^2)
    ∃ g : Triad, g.a.1 = east n j hn ∧ g.b.1 = north n j hn ∧ g.d.1 = diagonal n j hn ∧
      siteK g.a = 3*r ∧ siteK g.b = 4*r ∧ siteK g.d = 5*r ∧
      (697/100*r^2)^2 ≤ 8*V g ^ 2 := by
  let r := Real.sqrt ((n:ℝ)^2 + (j:ℝ)^2)
  have hr : 0 < r := radius_pos n j hn
  have he : r^2 = (n:ℝ)^2 + (j:ℝ)^2 := Real.sq_sqrt (by positivity)
  have hu : ((n:ℝ)/r)^2 + ((j:ℝ)/r)^2 = 1 := by
    rw [div_pow, div_pow, ← add_div, ← he, div_self (by positivity)]
  let O := turn ((n:ℝ)/r) ((j:ℝ)/r) hu
  have ha : Scales O r (k₁ 1) (east n j hn).val := by
    intro i
    fin_cases i <;> norm_num [east, k₁, O, turn, Fin.sum_univ_three] <;> field_simp
  have hb : Scales O r (k₂ 1) (north n j hn).val := by
    intro i
    fin_cases i <;> norm_num [north, k₂, O, turn, Fin.sum_univ_three] <;> field_simp
  have hd : Scales O r (k₃ 1) (-(diagonal n j hn).val) := by
    intro i
    fin_cases i <;> norm_num [diagonal, east, north, k₃, O, turn, Fin.sum_univ_three] <;>
      field_simp <;> ring
  exact choose_scaled hr rfl ha hb hd

theorem samples_all (hn : 1 ≤ n) :
    let r := Real.sqrt ((n:ℝ)^2 + (j:ℝ)^2)
    ∃ g : Triad, V g ≠ 0 ∧ siteK g.a = 3*r ∧ siteK g.b = 4*r ∧ siteK g.d = 5*r := by
  obtain ⟨g,_,_,_,ha,hb,hd,h⟩ := samples_bound n j hn
  refine ⟨g,?_,ha,hb,hd⟩
  have hr := radius_pos n j hn
  intro he
  have hh : 0 < (697/100 * (Real.sqrt ((n:ℝ)^2 + (j:ℝ)^2))^2)^2 := by positivity
  rw [he, zero_pow (by decide : 2 ≠ 0), mul_zero] at h
  exact hh.not_ge h

theorem samples (hn : 1 ≤ n) (_hj : j^2 ≤ n) :
    let r := Real.sqrt ((n:ℝ)^2 + (j:ℝ)^2)
    ∃ g : Triad, V g ≠ 0 ∧ siteK g.a = 3*r ∧ siteK g.b = 4*r ∧ siteK g.d = 5*r :=
  samples_all n j hn

#print axioms samples_bound
#print axioms samples_all
#print axioms samples
end ADM.Quantum.HJ.TensorCubic.Rotate
