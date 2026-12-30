import ModularTime.StepFlow

noncomputable section
namespace ModularTime.ReturnSteps
open Set Filter Submodule
open scoped InnerProductSpace Topology

variable {𝕜 : Type*} [RCLike 𝕜]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace 𝕜 K]

variable {A : Action 𝕜 H} {B : Action 𝕜 K} {W : H →ₗᵢ[𝕜] K} {h s : ℝ}

variable {J : Type*} {ℓ : J → ℕ} {y : J → H} {z : J → K}

abbrev Slots (ℓ : J → ℕ) := (j : J) × Fin (ℓ j)

def Krylov (A : Action 𝕜 H) (h : ℝ) (ℓ : J → ℕ) (y : J → H) (i : Slots ℓ) :=
  A.U ((i.snd.val:ℝ)*h) (y i.fst)

def Moment (A : Action 𝕜 H) (B : Action 𝕜 K) (h : ℝ) (ℓ : J → ℕ)
    (y : J → H) (z : J → K) :=
  ∀ i j, ∀ q : ℕ, q ≤ ℓ j →
    ⟪y i,A.U (q*h) (y j)⟫_𝕜 = ⟪z i,B.U (q*h) (z j)⟫_𝕜

theorem Moment.forward (m : Moment A B h ℓ y z)
    (i j : J) (p q : ℕ) (hp : p ≤ q) (hq : q ≤ ℓ j) :
    ⟪A.U (p*h) (y i),A.U (q*h) (y j)⟫_𝕜 =
    ⟪B.U (p*h) (z i),B.U (q*h) (z j)⟫_𝕜 := by
  rw [A.inner,B.inner,← sub_mul,← Nat.cast_sub hp]
  exact m i j _ (by omega)

theorem Moment.pair (m : Moment A B h ℓ y z)
    (i j : J) (p q : ℕ) (hp : p ≤ ℓ i) (hq : q ≤ ℓ j) :
    ⟪A.U (p*h) (y i),A.U (q*h) (y j)⟫_𝕜 =
    ⟪B.U (p*h) (z i),B.U (q*h) (z j)⟫_𝕜 := by
  rcases le_total p q with h'|h'
  · exact m.forward i j p q h' hq
  · rw [← inner_conj_symm,m.forward j i q p h' hp,inner_conj_symm]

variable [Fintype J]

theorem Moment.isometry (m : Moment A B h ℓ y z) (e : Module.Basis (Slots ℓ) 𝕜 H)
    (he : ∀ i, e i = Krylov A h ℓ y i) :
    ∃ W : H →ₗᵢ[𝕜] K, ∀ i, W (e i) = Krylov B h ℓ z i := by
  apply same_gram
  intro i j
  rw [he,he]
  exact m.pair _ _ _ _ i.snd.isLt.le j.snd.isLt.le

theorem size (ℓ : J → ℕ) :
    Fintype.card (J × Slots ℓ) = Fintype.card J * ∑ j, ℓ j := by
  simp [Slots,Fintype.card_sigma]

end ModularTime.ReturnSteps

