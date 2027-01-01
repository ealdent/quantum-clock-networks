import SliceWeylBoundedBase

/-! # Bounded radiative fields with an exact lower-sector action -/
noncomputable section
namespace ADM.Slice.Tidal.Fock.Bounded
open Filter Set
open WaveSharp
open scoped Topology InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1200000

variable {N n : ℕ} {a b : Mode → ℂ} {x : Core}

variable (N : ℕ) (ha : Summable (fun k => ‖a k‖^2)) (h0 : ∀ i, a (0,i) = 0)

/-- No restriction on the frequencies in the support. -/
theorem radiation_below (hx : Below n x) : Below (n+1) (radiation a ha h0 x) :=
  Particles.field_below (x:=vector x) (reindex_sum ha) hx

theorem radiation_norm (hx : Below n x) :
    ‖embed (radiation a ha h0 x)‖ ≤
      Real.sqrt ((∑' k, ‖a k‖^2) * (4*(n:ℝ)+2)) * ‖embed x‖ := by
  have hs : 0 ≤ (∑' k, ‖a k‖^2) := tsum_nonneg fun _ => sq_nonneg _
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity),mul_pow,Real.sq_sqrt (by positivity),mul_assoc]
  exact field_norm (x:=vector x) ha hx

private def sandwiched : Space →ₗ[ℂ] Space :=
  embed.toLinearMap.comp ((project N).comp (embed.toLinearMap.comp
    ((radiation a ha h0).comp (project N))))

private theorem estimate (v : Space) :
    ‖sandwiched N ha h0 v‖ ≤
      Real.sqrt ((∑' k, ‖a k‖^2) * (4*(N:ℝ)+2)) * ‖v‖ := by
  exact (project_norm N (embed (radiation a ha h0 (project N v)))).trans
    ((radiation_norm ha h0 (project_below N v)).trans
      (mul_le_mul_of_nonneg_left (project_norm N v) (Real.sqrt_nonneg _)))

/-- Number compression on both input and output. -/
def B (N : ℕ) (a : Mode → ℂ) (ha : Summable (fun k => ‖a k‖^2))
    (h0 : ∀ i, a (0,i) = 0) : Pair.Op Space :=
  (sandwiched N ha h0).mkContinuous _ (estimate N ha h0)

theorem B_apply (v : Space) :
    B N a ha h0 v = embed (project N (embed (radiation a ha h0 (project N v)))) := rfl

theorem B_norm :
    ‖B N a ha h0‖ ≤ Real.sqrt ((∑' k, ‖a k‖^2) * (4*(N:ℝ)+2)) :=
  ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) (estimate N ha h0)

theorem B_sa : IsSelfAdjoint (B N a ha h0) := by
  refine ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr fun v w => ?_
  change ⟪B N a ha h0 v,w⟫_ℂ = ⟪v,B N a ha h0 w⟫_ℂ
  rw [B_apply,B_apply,project_sym,← project_sym N v,
    radiation_sym ha h0]

variable {N}

theorem B_exact (hx : Below n x) (hn : n+1 ≤ N) :
    B N a ha h0 (embed x) = embed (radiation a ha h0 x) := by
  rw [B_apply,project_fixed (hx.mono (by omega)),
    project_fixed ((radiation_below ha h0 hx).mono hn)]

theorem B_eventually (x : Core) :
    ∀ᶠ N : ℕ in atTop, B N a ha h0 (embed x) = embed (radiation a ha h0 x) := by
  obtain ⟨n,hx⟩ := has_cap x
  exact (eventually_ge_atTop (n+1)).mono fun _ hn => B_exact ha h0 hx hn

variable (hb : Summable (fun k => ‖b k‖^2)) (hb0 : ∀ i, b (0,i) = 0)

theorem B_pair (hx : Below n x) (hn : n+2 ≤ N) :
    (B N a ha h0 * B N b hb hb0) (embed x) =
      embed ((radiation a ha h0 * radiation b hb hb0) x) := by
  rw [ContinuousLinearMap.mul_apply,B_exact hb hb0 hx (by omega),
    B_exact ha h0 (radiation_below hb hb0 hx) hn]
  rfl

theorem B_comm (hx : Below n x) (hn : n+2 ≤ N) :
    (B N a ha h0 * B N b hb hb0 - B N b hb hb0 * B N a ha h0) (embed x) =
      embed ((radiation a ha h0 * radiation b hb hb0 -
        radiation b hb hb0 * radiation a ha h0) x) := by
  rw [ContinuousLinearMap.sub_apply,B_pair ha h0 hb hb0 hx hn,B_pair hb hb0 ha h0 hx hn,
    LinearMap.sub_apply,map_sub]

theorem B_ccr {d : ℂ} (h : HasSum (fun k => conj (a k)*b k-conj (b k)*a k) d)
    (hx : Below n x) (hn : n+2 ≤ N) :
    (B N a ha h0 * B N b hb hb0 - B N b hb hb0 * B N a ha h0) (embed x) =
      d • embed x := by
  rw [B_comm ha h0 hb hb0 hx hn,radiation_comm ha hb h0 hb0 h,
    LinearMap.smul_apply,Module.End.one_apply,map_smul]

#print axioms radiation_below
#print axioms B_sa
#print axioms B_norm
#print axioms B_exact
#print axioms B_eventually
#print axioms B_pair
#print axioms B_ccr
end ADM.Slice.Tidal.Fock.Bounded
