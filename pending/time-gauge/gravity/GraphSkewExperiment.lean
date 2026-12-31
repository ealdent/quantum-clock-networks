import GraphSkewFidelity

/-! # Failure probability of a closed loop of four time steps -/
noncomputable section
namespace ADM.GraphKinematics.Skew
open Filter MeasureTheory Finset
open scoped Topology InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 850000
set_option maxRecDepth 2400

variable {D E : Type} [CommRing D] [Algebra ℂ D] [StarRing D]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {s : Positions D E} {H G : s.Operator} {x y : E} {d : D → E} {L : D → ℂ}

open Curvature
variable {ι : Type*} {l : Filter ι} {z : E} {A B : ι → E ≃ₗᵢ[ℂ] E}

theorem compose (ha : Tendsto (fun i => A i z) l (𝓝 z))
    (hb : Tendsto (fun i => B i z) l (𝓝 z)) :
    Tendsto (fun i => A i (B i z)) l (𝓝 z) := by
  rw [tendsto_iff_dist_tendsto_zero] at *
  apply squeeze_zero (fun _ => dist_nonneg) _ (by simpa using hb.add ha)
  intro i
  exact (dist_triangle _ (A i z) _).trans (by rw [(A i).isometry.dist_eq])

theorem restored {t : ι → ℝ} {w : E}
    (ht : Tendsto t l (𝓝[≠] (0:ℝ)))
    (ha : Tendsto (fun i => step (t i) (A i) z) l (𝓝 w)) :
    Tendsto (fun i => A i z) l (𝓝 z) := by
  have h := ((tendsto_nhdsWithin_iff.mp ht).1.smul ha).add_const z
  rw [zero_smul,zero_add] at h
  refine h.congr' ?_
  filter_upwards [(tendsto_nhdsWithin_iff.mp ht).2] with i hi
  change t i ≠ 0 at hi
  rw [step,smul_inv_smul₀ hi,sub_add_cancel]

def miss (z : E) (A B : E ≃ₗᵢ[ℂ] E) := loss (A (B z)) (B (A z))

theorem loop (z : E) (U V : E ≃ₗᵢ[ℂ] E) :
    miss z U V = loss (U.symm (V.symm (U (V z)))) z := by
  unfold miss loss
  rw [U.symm.inner_map_eq_flip,V.symm.inner_map_eq_flip]
  simp

theorem experiment {t u : ι → ℝ} (hn : ‖s.J 1‖ = 1)
    (hl : Unbounded s (channel s H G x y))
    (ht : Tendsto t l (𝓝[≠] (0:ℝ))) (hu : Tendsto u l (𝓝[≠] (0:ℝ)))
    (ha : ∀ b, Tendsto (fun i => step (t i) (A i).symm (s.J b)) l
      (𝓝 (Complex.I • H (s.insertion b))))
    (hb : ∀ b, Tendsto (fun i => step (u i) (B i).symm (s.J b)) l
      (𝓝 (Complex.I • G (s.insertion b))))
    (hx : Tendsto (fun i => step (u i) (B i) (s.J 1)) l (𝓝 (-Complex.I • x)))
    (hy : Tendsto (fun i => step (t i) (A i) (s.J 1)) l (𝓝 (-Complex.I • y))) :
    Tendsto (fun i => miss (s.J 1) (A i) (B i)) l (𝓝 0) ∧
    Tendsto (fun i => miss (s.J 1) (A i) (B i) / (t i*u i)^2) l atTop := by
  have h₁ := restored ht hy
  have h₂ := restored hu hx
  have h₃ := compose h₂ h₁
  have h₄ := compose h₁ h₂
  constructor
  · have h := ((h₄.inner (𝕜:=ℂ) h₃).norm.pow 2).const_sub 1
    simpa [miss,loss,inner_self_eq_norm_sq_to_K,hn] using h
  · have h := ((hx.inner (𝕜:=ℂ) (ha 1)).sub (hy.inner (𝕜:=ℂ) (hb 1)))
    simp_rw [← step_pair,← inner_sub_left,swap] at h
    exact fidelity (fun i => by simpa only [LinearIsometryEquiv.norm_map] using hn)
      (fun i => by simpa only [LinearIsometryEquiv.norm_map] using hn)
      (divergent hl ha hb hx hy) h h₃

#print axioms compose
#print axioms restored
#print axioms loop
#print axioms experiment

end ADM.GraphKinematics.Skew
