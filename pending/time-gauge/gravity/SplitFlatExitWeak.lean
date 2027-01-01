import SplitFlatExitUnit

/-! # Weak convergence of the translated packet sum -/
noncomputable section
namespace ADM.Split.FlatPair
open SplitLimit SplitWick TorusSpace Finset Filter SplitADM Repeat
open scoped BigOperators Topology InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 950000
set_option maxRecDepth 3000
variable {n : ℕ}


private theorem inv_count_zero : Tendsto (fun n => (Real.sqrt (count n))⁻¹) atTop (𝓝 0) := by
  apply Tendsto.inv_tendsto_atTop
  refine tendsto_atTop_mono (fun n => ?_) tendsto_natCast_atTop_atTop
  have hn : (n : ℝ) ≤ ((n+1 : ℕ) : ℝ) := by simp
  have h1 : (1 : ℝ) ≤ ((n+1 : ℕ) : ℝ) := by simp
  apply hn.trans
  apply Real.le_sqrt_of_sq_le
  rw [count,pow_succ]
  exact le_mul_of_one_le_right (sq_nonneg _) h1

theorem u_poly (v : Repeat.State) :
    Tendsto (fun n => ⟪u n,Finite.embed v⟫_ℂ) atTop (𝓝 0) := by
  obtain ⟨C,_,h⟩ := packet_external v
  have he := inv_count_zero.mul_const C
  rw [zero_mul] at he
  rw [tendsto_zero_iff_norm_tendsto_zero]
  exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
    ((eventually_ge_atTop 20).mono fun n hn => u_bound n v C (h n hn)) he

theorem u_weak (v : Finite.Space) : Tendsto (fun n => ⟪u n,v⟫_ℂ) atTop (𝓝 0) := by
  have hb : ∃ C : ℝ, ∀ᶠ n in atTop, ‖u n‖ ≤ C :=
    ⟨1,(eventually_ge_atTop 20).mono fun _ hn => (u_norm hn).le⟩
  have ht (w : Repeat.State) :
      Tendsto (fun n => ⟪u n,Finite.embed w⟫_ℂ) atTop (𝓝 ⟪(0 : Finite.Space),Finite.embed w⟫_ℂ) := by
    rw [inner_zero_left]
    exact u_poly w
  simpa only [inner_zero_left] using
    Recovery.moving Finite.realizes.dense hb ht (tendsto_const_nhds (x := v))

theorem u_weak_left (v : Finite.Space) : Tendsto (fun n => ⟪v,u n⟫_ℂ) atTop (𝓝 0) := by
  simpa only [Function.comp_def,inner_conj_symm,map_zero] using
    (Complex.continuous_conj.tendsto _).comp (u_weak v)

theorem u_moving {τ : Type*} {l : Filter τ} {N : τ → ℕ} (hN : Tendsto N l atTop)
    {v : τ → Finite.Space} {z : Finite.Space} (hv : Tendsto v l (𝓝 z)) :
    Tendsto (fun i => ⟪u (N i),v i⟫_ℂ) l (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hN.eventually (eventually_ge_atTop 20),
    Metric.tendsto_nhds.mp hv _ (half_pos hε),
    Metric.tendsto_nhds.mp ((u_weak z).comp hN) _ (half_pos hε)] with i hn hi he
  refine (dist_triangle _ ⟪u (N i),z⟫_ℂ _).trans_lt ?_
  apply lt_of_lt_of_eq (add_lt_add _ he) (add_halves ε)
  refine lt_of_le_of_lt ?_ hi
  rw [dist_eq_norm,←inner_sub_right,dist_eq_norm]
  exact (norm_inner_le_norm _ _).trans_eq (by rw [u_norm hn,one_mul])

#print axioms u_poly
#print axioms u_weak
#print axioms u_weak_left
#print axioms u_moving
end ADM.Split.FlatPair
