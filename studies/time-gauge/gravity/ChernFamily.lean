import ChernFamilyMetric

/-! # Exact range of the integrated gravitational Chern–Simons label -/
noncomputable section
namespace ADM.Quantum.Chern
open TorusSpace Wheeler
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 700000

private theorem magnitude {r : ℝ} (hr : 0 ≤ r) :
    ∃ a b : ℝ, 0 < a ∧ a^2 - b^2 = 1 ∧ a*b^2 = r := by
  let F (a : ℝ) := a*(a^2-1)
  have hcont : Continuous F := by unfold F; fun_prop
  have h1 : F 1 ≤ r := by simpa [F] using hr
  have h2 : r ≤ F (r+1) := by
    unfold F
    nlinarith [sq_nonneg r, pow_nonneg hr 3]
  obtain ⟨a,ha,he⟩ := intermediate_value_Icc (show 1 ≤ r+1 by linarith)
    hcont.continuousOn (show r ∈ Set.Icc (F 1) (F (r+1)) from ⟨h1,h2⟩)
  have hn : 0 ≤ a^2-1 := by nlinarith [ha.1]
  refine ⟨a,Real.sqrt (a^2-1),by linarith [ha.1],?_,?_⟩
  · rw [Real.sq_sqrt hn]
    ring
  · rw [Real.sq_sqrt hn]
    exact he

/-- Even the local field can be prescribed as any constant, keeping the
spatial volume density identically one and the scalar field arbitrary. -/
theorem realize_constant (φ : R) (v : ℝ) :
    ∃ z : Q, (g z).v = 1 ∧ phi z = φ ∧ region.read z label = constR R v := by
  obtain ⟨a,b,ha,h,he⟩ := magnitude (abs_nonneg v)
  rcases le_total 0 v with hv | hv
  · have hx : 1*a*b^2 = v := by rw [one_mul, he, abs_of_nonneg hv]
    simpa only [hx, constR] using Family.realize φ ha h (show (1:ℝ)^2 = 1 by norm_num)
  · have hx : (-1)*a*b^2 = v := by rw [neg_one_mul, neg_mul, he, abs_of_nonpos hv, neg_neg]
    simpa only [hx, constR] using Family.realize φ ha h (show (-1:ℝ)^2 = 1 by norm_num)

/-- The normalized integral reaches all reals on the same restricted family. -/
theorem realize_value (φ : R) (v : ℝ) :
    ∃ z : Q, (g z).v = 1 ∧ phi z = φ ∧ region.calculus.value z label = v := by
  obtain ⟨z,hz,hφ,hl⟩ := realize_constant φ v
  refine ⟨z,hz,hφ,?_⟩
  change avg (region.read z label) = v
  have c : constR R v = v • (1:R) := by rw [Algebra.smul_def, mul_one]; rfl
  rw [hl, c, map_smul, avg_one, smul_eq_mul, mul_one]

theorem surjective : Function.Surjective (fun z : Q => region.calculus.value z label) := by
  intro v
  obtain ⟨z,_,_,hv⟩ := realize_value 0 v
  exact ⟨z,hv⟩

theorem infinite_range : (Set.range (fun z : Q => region.calculus.value z label)).Infinite := by
  rw [Set.range_eq_univ.mpr surjective]
  exact Set.infinite_univ

#print axioms realize_constant
#print axioms realize_value
#print axioms surjective
#print axioms infinite_range
end ADM.Quantum.Chern
