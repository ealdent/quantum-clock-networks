import ModularTime.StepApproximate

noncomputable section
namespace ModularTime.ReturnSteps
open Set Filter Submodule
open scoped InnerProductSpace Topology

variable {𝕜 : Type*} [RCLike 𝕜]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
variable {A : Action 𝕜 H} {h : ℝ}
variable {J : Type*} {ℓ : J → ℕ} {y : J → H}

def Sweep (A : Action 𝕜 H) (y : J → H) : Set H := {v | ∃ j t, A.U t (y j)=v}

theorem small [FiniteDimensional 𝕜 H] (span_all : span 𝕜 (Sweep A y) = ⊤) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), Generates A h y := by
  classical
  obtain ⟨f,sub,hf,_,li⟩ := exists_finset_span_eq_linearIndepOn 𝕜 (Sweep A y)
  rw [span_all] at hf
  choose j t ht using fun i : f => (show ∃ k u, A.U u (y k)=i.val from sub i.property)
  let w := fun h i => A.U (mesh (t i) h) (y (j i))
  have c : Tendsto w (𝓝[>] 0) (𝓝 (fun i : f => i.val)) := by
    apply tendsto_pi_nhds.mpr
    intro i
    rw [← ht i]
    exact ((A.cont (y (j i))).tendsto _).comp (mesh_limit (t i))
  have ind : LinearIndependent 𝕜 (fun i : f => i.val) := li
  filter_upwards [c.eventually ind.eventually] with h ih
  intro M hy up
  have le : span 𝕜 (range (w h)) ≤ M := by
    apply span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact multiples M up (hy _) _
  have eq : span 𝕜 (range (w h)) = ⊤ := by
    apply Submodule.eq_of_le_of_finrank_le le_top
    rw [finrank_span_eq_card ih,Fintype.card_coe,hf]
  exact top_unique (eq ▸ le)

theorem small_basis [Fintype J] [FiniteDimensional 𝕜 H]
    (span_all : span 𝕜 (Sweep A y) = ⊤) (indep : LinearIndependent 𝕜 y) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∃ (l : J → ℕ) (_ : ∀ j, 0<l j) (e : Module.Basis (Slots l) 𝕜 H),
      ∀ i, e i = Krylov A h l y i :=
  (small span_all).mono (fun _ hg => lengths hg indep)

end ModularTime.ReturnSteps

