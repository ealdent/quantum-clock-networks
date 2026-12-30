import ModularTime.DistantQuality

open Set Filter Topology
open scoped ComplexConjugate InnerProductSpace
noncomputable section
namespace ModularTime.Comparison.Probing
open Finset
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

def length (n m : ℕ) := (2*(n:ℝ)+2)*mesh n m

structure Small (n D m : ℕ) (F q r t : ℝ) : Prop where
  high : 4 < D
  steps : 0 < n
  refine : 0 < m
  outer : 2*F ≤ D^q*t^2
  step : (D:ℝ)/n ≤ t
  width : r*length n m ≤ t^2

variable {F q r t : ℝ} {n D m : ℕ}

theorem parameters (hf : 0 < F) (hq : 0 < q) (hr : 0 < r)
    (ht : 0 < t) : ∃ n D m : ℕ, Small n D m F q r t := by
  obtain ⟨D,p⟩ := exists_nat_gt (max (4:ℝ) ((2*F/t^2)^(1/q)))
  obtain ⟨a,b⟩ := max_lt_iff.mp p
  have hp : (4:ℕ) < D := by exact_mod_cast a
  have dp : 0 < (D:ℝ) := by linarith
  have c := Real.rpow_lt_rpow (by positivity) b hq
  rw [← Real.rpow_mul (by positivity),one_div,inv_mul_cancel₀ hq.ne',Real.rpow_one] at c
  obtain ⟨n,d⟩ := exists_nat_gt ((D:ℝ)/t)
  have np : 0 < (n:ℝ) := (by positivity : 0 < (D:ℝ)/t).trans d
  obtain ⟨m,e⟩ := exists_nat_gt (r*(2*(n:ℝ)+2)/(t^2*n))
  have mp : 0 < (m:ℝ) := (by positivity : 0 < r*(2*(n:ℝ)+2)/(t^2*n)).trans e
  refine ⟨n,D,m,hp,by exact_mod_cast np,by exact_mod_cast mp,
    ((div_lt_iff₀ (by positivity)).mp c).le,?_,?_⟩
  · rw [div_le_iff₀ np,mul_comm]
    exact ((div_lt_iff₀ ht).mp d).le
  · rw [div_lt_iff₀ (by positivity)] at e
    unfold length mesh
    field_simp
    linarith

/-- Uniform estimate on all amplitudes obeying the moment and split
bounds, with the mesh chosen independently of the test vector. -/
theorem Small.undetected (f : Small n D m F q r t) (ht : 0 < t)
    {x : Chain n → H} {z w : H}
    (h : (∑ i, ‖x i‖^2) + ‖z‖^2 + ‖w‖^2 ≤ 2)
    (moment : (D:ℝ)^q*‖w‖^2 ≤ 2*F)
    {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    {l l' j j' : K}
    (eq : ‖l'‖^2-‖l‖^2 = legChange D x z w)
    (prob : ‖l'+j'‖ ≤ 1) (leg : ‖l'‖ ≤ 1) (inside : ‖j‖ ≤ 1)
    (gap : ‖j'-j‖^2 ≤ 4*(r*length n m))
    (cross : ‖⟪l'-l,j⟫_ℂ‖^2 ≤ 4*(r*length n m)) :
    |‖l'+j'‖^2-‖l+j‖^2| ≤ 13*t := by
  have u := f.high
  have p : 0 < (D:ℝ) := by exact_mod_cast (show 0 < D by omega)
  have v : ‖w‖^2 ≤ t^2 := le_of_mul_le_mul_left (moment.trans f.outer)
    (Real.rpow_pos_of_pos p q)
  have e : |‖l'‖^2-‖l‖^2| ≤ 3*t := by
    rw [eq]
    exact (smallLeg f.steps f.high h).trans (by nlinarith [f.step])
  have y : ‖j'-j‖ ≤ 2*t := by nlinarith [f.width]
  have a : ‖⟪l'-l,j⟫_ℂ‖ ≤ 2*t := by nlinarith [f.width]
  exact (leg_reduction prob leg inside y a e).trans_eq (by ring)

end ModularTime.Comparison.Probing
end
