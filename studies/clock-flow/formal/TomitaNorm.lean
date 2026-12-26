import ClockFlow.GraphMetric

/-! The two graph norms and their interpolation. No endomorphism
strip theorem is needed. -/
noncomputable section
namespace ClockFlow.Ratio
open InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {A B T R : E →L[ℂ] E} {U V : E ≃ₗᵢ[ℂ] E}
  {Γ : E → E → Prop} {x y h k z : E} {c : ℝ}

open MeasureTheory Set Real
variable {J : E → E} {X : E ≃ₗᵢ[ℂ] E}

/-- On a+ib with a,b in the standard real subspace the Tomita
operator acts by a-ib, of the same norm as the half power. -/
def Tomita (Γ : E → E → Prop) (J : E → E) :=
  ∀ x (r : ℝ), (∃ w, Twice Γ x w ∧ ‖w‖=r) ↔
    ∃ a ∈ region Γ J, ∃ b ∈ region Γ J, x=a+Complex.I • b ∧ ‖a-Complex.I • b‖=r

theorem halves (t : Tomita Γ J) (p : Set.MapsTo X (region Γ J) (region Γ J))
    (h : Twice Γ x y) : ∃ w, Twice Γ (X x) w ∧ ‖w‖=‖y‖ := by
  obtain ⟨a,k,b,q,rfl,d⟩ := (t x ‖y‖).mp ⟨y,h,rfl⟩
  apply (t _ _).mpr
  refine ⟨X a,p k,X b,p q,by rw [map_add,map_smul],?_⟩
  rwa [← map_smul,← map_sub,X.norm_map]

theorem interpolate (g : MetricGraph Γ) (t : Tomita Γ J)
    (p : Set.MapsTo X (region Γ J) (region Γ J))
    (m : Γ x y) (n : Γ (X x) z) : ‖z‖ ≤ ‖y‖ := by
  have l (s : ℝ) (hs : s ∈ Ioi (0:ℝ)) : g.energy (X x) s ≤ g.energy x s := by
    obtain ⟨v,w,r,b,_,_,eq⟩ := g.solve x s hs
    obtain ⟨a,d,i,c,o,u,j⟩ := g.solve (X x) s hs
    obtain ⟨f,q,y⟩ := halves t p b
    rw [eq,j]
    apply (minimize g.dual c o u hs q).trans
    unfold cost
    rw [← map_sub,X.norm_map,y]
  have k := le_of_tendsto_of_tendsto' (g.value _ _ n) (g.value _ _ m) (fun i =>
    setIntegral_mono_on (g.int _ _ n i) (g.int _ _ m i) measurableSet_Ioc
      (fun s h => l s h.1))
  have s := le_of_mul_le_mul_left k (by positivity)
  nlinarith [norm_nonneg z,norm_nonneg y]

end ClockFlow.Ratio
