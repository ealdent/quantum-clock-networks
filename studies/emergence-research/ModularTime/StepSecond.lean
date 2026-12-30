import ModularTime.StepForward

noncomputable section
namespace ModularTime.ReturnSteps
open Set Filter Submodule
open scoped InnerProductSpace Topology

variable {𝕜 : Type*} [RCLike 𝕜]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace 𝕜 K]

variable {A : Action 𝕜 H} {B : Action 𝕜 K} {W : H →ₗᵢ[𝕜] K} {h s : ℝ}

variable {J : Type*} [Fintype J] {ℓ : J → ℕ} {y : J → H} {z : J → K}

def Second (A : Action 𝕜 H) (B : Action 𝕜 K) (h s : ℝ) (ℓ : J → ℕ)
    (y : J → H) (z : J → K) :=
  ∀ i j, ∀ q : ℕ, q < ℓ j →
    ⟪y i,A.U (q*h-s) (y j)⟫_𝕜 = ⟪z i,B.U (q*h-s) (z j)⟫_𝕜

theorem Second.base (m : Second A B h s ℓ y z) {e : Module.Basis (Slots ℓ) 𝕜 H}
    (he : ∀ i, e i = Krylov A h ℓ y i) (w : ∀ i, W (e i) = Krylov B h ℓ z i)
    (start : ∀ i, W (y i) = z i) (i : J) : W (A.U s (y i))= B.U s (W (y i)) := by
  apply saturate e
  · simp only [LinearIsometryEquiv.norm_map,LinearIsometry.norm_map]
  intro j
  rw [start,w,he,Krylov,Krylov,A.inner,B.inner]
  exact m _ _ _ j.snd.isLt

theorem Matches.other {e : Module.Basis (Slots ℓ) 𝕜 H}
    (a : Matches A B W h) (he : ∀ i, e i = Krylov A h ℓ y i)
    (step : ∀ j, W (A.U s (y j))= B.U s (W (y j))) : Matches A B W s := by
  apply on_basis e
  intro i
  rw [he,Krylov,← A.add,add_comm,A.add,a.nat _,step,a.nat _,← B.add,add_comm,B.add]

theorem finite (a : Moment A B h ℓ y z) (b : Second A B h s ℓ y z)
    (irr : Irrational (s/h)) (pos : ∀ j, 0 < ℓ j)
    (e : Module.Basis (Slots ℓ) 𝕜 H) (he : ∀ i, e i = Krylov A h ℓ y i) :
    ∃ W : H →ₗᵢ[𝕜] K, (∀ i, W (y i)=z i) ∧ ∀ t, Matches A B W t := by
  obtain ⟨W,w⟩ := a.isometry e he
  have start := begins pos he w
  have fst := a.step he w
  have snd := fst.other he (b.base he w start)
  exact ⟨W,start,fst.extend snd irr⟩

end ModularTime.ReturnSteps

