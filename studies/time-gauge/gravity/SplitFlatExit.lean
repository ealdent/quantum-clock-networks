import SplitFlatExitWeak

/-! # A necessary scaling law for norm convergence of the flat uniform normal -/
noncomputable section
namespace ADM.Split.FlatPair
open SplitLimit SplitWick TorusSpace Finset Filter SplitADM Repeat
open scoped BigOperators Topology InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 950000
set_option maxRecDepth 3000
variable {n : ℕ}


theorem u_response (hn : 20 ≤ n) (d : ℝ) (c : ℂ) :
    ⟪u n,Finite.embed (displacedNormal n d 1 - c • (1 : Repeat.State))⟫_ℂ =
      ((3 / (128 * Real.pi ^ 2) * (d ^ 2 * Real.sqrt (count n) * ((n+1 : ℕ) : ℝ)^2) : ℝ) : ℂ) := by
  apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (count_pos n)).ne')
  rw [u_common n _ _ (fun x => packet_sub_response hn x d c),←Complex.ofReal_mul]
  congr 1
  calc
    _ = 3 / (128 * Real.pi ^ 2) * (d ^ 2 * count n * ((n+1 : ℕ) : ℝ)^2) := by
      unfold mesh
      have hp := Real.pi_pos
      have hN : (0 : ℝ) < ((n+1 : ℕ) : ℝ) := by positivity
      field_simp
      ring
    _ = 3 / (128 * Real.pi ^ 2) * (d ^ 2 * (Real.sqrt (count n)) ^ 2 * ((n+1 : ℕ) : ℝ)^2) := by
      rw [Real.sq_sqrt (count_pos n).le]
    _ = _ := by ring

/-- The scalar counterterm and the candidate limit are arbitrary. -/
theorem exit_necessary {τ : Type*} {l : Filter τ} {N : τ → ℕ} (hN : Tendsto N l atTop)
    (d : τ → ℝ) (c : τ → ℂ) {z : Finite.Space}
    (h : Tendsto (fun i => Finite.embed
      (displacedNormal (N i) (d i) 1 - c i • (1 : Repeat.State))) l (𝓝 z)) :
    Tendsto (fun i => d i ^ 2 * Real.sqrt (count (N i)) * ((N i + 1 : ℕ) : ℝ)^2)
      l (𝓝 0) := by
  have hr := (Complex.continuous_re.tendsto _).comp (u_moving hN h)
  rw [Complex.zero_re] at hr
  have k := hr.div_const (3 / (128 * Real.pi^2))
  rw [zero_div] at k
  refine k.congr' ?_
  filter_upwards [hN.eventually (eventually_ge_atTop 20)] with i hi
  rw [Function.comp_apply,u_response hi,Complex.ofReal_re,mul_div_cancel_left₀ _ (by positivity)]

theorem flat_exit (d : ℕ → ℝ) (c : ℕ → ℂ) {z : Finite.Space}
    (h : Tendsto (fun n => Finite.embed
      (displacedNormal n (d n) 1 - c n • (1 : Repeat.State))) atTop (𝓝 z)) :
    Tendsto (fun n => d n ^ 2 * Real.sqrt (count n) * ((n+1 : ℕ) : ℝ)^2)
      atTop (𝓝 0) :=
  exit_necessary (N := id) tendsto_id d c h

#print axioms u_response
#print axioms exit_necessary
#print axioms flat_exit
end ADM.Split.FlatPair
