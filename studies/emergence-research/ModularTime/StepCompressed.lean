import ModularTime.StepSecond

noncomputable section
namespace ModularTime.ReturnSteps
open Set Filter Submodule
open scoped InnerProductSpace Topology

variable {𝕜 : Type*} [RCLike 𝕜]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace 𝕜 K]

variable {A : Action 𝕜 H} {B : Action 𝕜 K} {W : H →ₗᵢ[𝕜] K} {h s : ℝ}

variable {J : Type*} [Fintype J] {ℓ : J → ℕ} {y : J → H} {z : J → K}

variable {x : J → H} {x' : J → K}

def Probe (A : Action 𝕜 H) (B : Action 𝕜 K) (x y : J → H) (x' z : J → K)
    (j : J) (t : ℝ) := ∀ i, ⟪x i,A.U t (y j)⟫_𝕜 = ⟪x' i,B.U t (z j)⟫_𝕜

structure Change (x y : J → H) (x' z : J → K) where
  c : J → J → 𝕜
  first : ∀ i, ∑ j, c i j • x j = y i
  other : ∀ i, ∑ j, c i j • x' j = z i

theorem Change.convert (C : Change (𝕜:=𝕜) x y x' z) (j : J) (t : ℝ)
    (h : Probe A B x y x' z j t) (i : J) :
    ⟪y i,A.U t (y j)⟫_𝕜 = ⟪z i,B.U t (z j)⟫_𝕜 := by
  rw [← C.first i,← C.other i]
  simp only [sum_inner,inner_smul_left,h _]

/-- Two sets of b·r measured products, together with the known zero-lag Gram data
and change of basis, force an intertwiner for every real shift. -/
theorem compressed (irr : Irrational (s/h)) (pos : ∀ j, 0 < ℓ j)
    (e : Module.Basis (Slots ℓ) 𝕜 H) (he : ∀ i, e i = Krylov A h ℓ y i)
    (C : Change (𝕜:=𝕜) x y x' z) (origin : ∀ j, Probe A B x y x' z j 0)
    (fst : ∀ j, ∀ q : Fin (ℓ j), Probe A B x y x' z j ((q.val+1:ℝ)*h))
    (snd : ∀ j, ∀ q : Fin (ℓ j), Probe A B x y x' z j ((q.val:ℝ)*h-s)) :
    ∃ W : H →ₗᵢ[𝕜] K, (∀ i, W (y i)=z i) ∧ ∀ t, Matches A B W t := by
  refine finite (z:=z) ?_ ?_ irr pos e he
  · intro i j q hq
    apply C.convert
    cases q with
    | zero => simpa using origin j
    | succ q => simpa using fst j ⟨q,hq⟩
  · exact fun i j q hq => C.convert j _ (snd j ⟨q,hq⟩) i

/-- The count depends on the number of input columns and the size of their
shift basis. -/
theorem cost (ℓ : J → ℕ) (e : Module.Basis (Slots ℓ) 𝕜 H) :
    2 * Fintype.card (J × Slots ℓ) = 2 * Fintype.card J * Module.finrank 𝕜 H := by
  rw [Module.finrank_eq_card_basis e,Fintype.card_prod,Nat.mul_assoc]

end ModularTime.ReturnSteps

