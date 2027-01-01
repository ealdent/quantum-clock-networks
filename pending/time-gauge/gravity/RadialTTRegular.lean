import RadialTTPair

/-! # Euclidean regularity determines the cubic datum separately at every frequency -/
noncomputable section
namespace ADM.Quantum.HJ.RadialTT
open Filter Set
open scoped Topology
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 950000

variable {k r a b : ℝ}

theorem decays (hk : 0 < k) : Tendsto (U k) atTop (𝓝 0) := by
  have e := (Real.tendsto_exp_neg_atTop_nhds_zero.add
    (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1)).comp (tendsto_id.const_mul_atTop hk)
  unfold U
  simpa only [Function.comp_def,id_eq,pow_one,zero_add,neg_mul,add_mul,one_mul] using e

/-- Exclude only the growing component. In particular every solution with a
finite limit on the end meets this boundary condition. -/
def Regular (k : ℝ) (f : ℝ → ℝ) : Prop :=
  Tendsto (fun r => f r * Real.exp (-k*r) / r) atTop (𝓝 0)

theorem regular_of_limit {f : ℝ → ℝ} (hk : 0 < k) (h : Tendsto f atTop (𝓝 b)) :
    Regular k f := by
  have e := (h.mul (Real.tendsto_exp_neg_atTop_nhds_zero.comp
    (tendsto_id.const_mul_atTop hk))).div_atTop tendsto_id
  simpa only [Regular,Function.comp_def,id_eq,neg_mul] using e

theorem no_growing {f : ℝ → ℝ} (hk : 0 < k) (s : Solves k f) (w : Regular k f) :
    ∃ A : ℝ, ∀ r, 0 < r → f r = A * U k r := by
  obtain ⟨A,B,e⟩ := expansion hk s
  have g := regular_of_limit hk (decays hk)
  unfold Regular at w g
  have l := w.sub (g.const_mul A)
  have d := ((tendsto_inv_atTop_zero (𝕜 := ℝ)).sub_const k).const_mul B
  have h : Tendsto (fun r => f r * Real.exp (-k*r) / r -
      A * (U k r * Real.exp (-k*r) / r)) atTop (𝓝 (B*(0-k))) := by
    refine d.congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
    rw [e r hr]
    simp only [U,neg_neg,neg_mul,Real.exp_neg]
    field_simp
    ring
  have b : B = 0 := by
    have t := tendsto_nhds_unique h l
    rw [mul_zero,sub_zero,mul_eq_zero] at t
    exact t.resolve_right (by linarith)
  exact ⟨A,fun r hr => by rw [e r hr,b,zero_mul,add_zero]⟩

def Dirichlet (k a : ℝ) (f : ℝ → ℝ) : Prop :=
  Solves k f ∧ Regular k f ∧ Tendsto f (𝓝[>] 0) (𝓝 a)

theorem unit_dirichlet (hk : 0 < k) : Dirichlet k 1 (U k) := by
  refine ⟨solves k,regular_of_limit hk (decays hk),?_⟩
  simpa only [origin] using (rate k 0).continuousAt.tendsto.mono_left
    (nhdsWithin_le_nhds (s := Ioi 0))

theorem unique {f : ℝ → ℝ} (hk : 0 < k) (h : Dirichlet k a f) :
    ∀ r, 0 < r → f r = a * U k r := by
  obtain ⟨A,e⟩ := no_growing hk h.1 h.2.1
  have t := ((unit_dirichlet hk).2.2.const_mul A).congr'
    (show (fun r => A*U k r) =ᶠ[𝓝[>] 0] f by
      filter_upwards [self_mem_nhdsWithin] with r hr using (e r hr).symm)
  have eq := tendsto_nhds_unique h.2.2 t
  rw [mul_one] at eq
  rwa [eq]

#print axioms decays
#print axioms no_growing
#print axioms unit_dirichlet
#print axioms unique

end ADM.Quantum.HJ.RadialTT
