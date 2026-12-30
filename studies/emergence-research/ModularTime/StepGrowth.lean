import ModularTime.StepCompressed

noncomputable section
namespace ModularTime.ReturnSteps
open Set Filter Submodule
open scoped InnerProductSpace Topology

variable {𝕜 : Type*} [RCLike 𝕜]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
variable {A : Action 𝕜 H} {h : ℝ}
variable {J : Type*} {ℓ : J → ℕ} {y : J → H}

def Generates (A : Action 𝕜 H) (h : ℝ) (y : J → H) : Prop :=
  ∀ M : Submodule 𝕜 H, (∀ j, y j ∈ M) → (∀ x ∈ M, A.U h x ∈ M) → M=⊤

def space (A : Action 𝕜 H) (h : ℝ) (y : J → H) (ℓ : J → ℕ) :=
  span 𝕜 (range (Krylov A h ℓ y))

theorem column (j : J) (q : ℕ) (hq : q<ℓ j) :
    A.U ((q:ℝ)*h) (y j) ∈ space A h y ℓ :=
  subset_span (mem_range_self (f:=Krylov A h ℓ y) ⟨j,q,hq⟩)

theorem start (pos : ∀ j, 0<ℓ j) (j : J) : y j ∈ space A h y ℓ := by
  simpa only [Nat.cast_zero,zero_mul,A.zero] using column (A:=A) (h:=h) (y:=y) _ 0 (pos j)

theorem grow (a : Generates A h y) (pos : ∀ j, 0<ℓ j) (ne : space A h y ℓ ≠ ⊤) :
    ∃ j, A.U ((ℓ j:ℝ)*h) (y j) ∉ space A h y ℓ := by
  by_contra! done
  apply ne
  apply a _ (start pos)
  intro x hx
  unfold space at hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i,rfl⟩ := hx
    rw [Krylov.next]
    rcases lt_or_eq_of_le (Nat.succ_le_iff.mpr i.snd.isLt) with l|e
    · exact column _ _ l
    · rw [show i.snd.val + 1 = ℓ i.fst from e]
      exact done i.fst
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add _ _ _ _ p q => rw [map_add]; exact Submodule.add_mem _ p q
  | smul _ _ _ p => rw [map_smul]; exact Submodule.smul_mem _ _ p

theorem mono {l : J → ℕ} (hl : ∀ j, ℓ j≤l j) : space A h y ℓ ≤ space A h y l := by
  apply span_le.mpr
  rintro _ ⟨i,rfl⟩
  exact column _ _ (lt_of_lt_of_le i.snd.isLt (hl _))

end ModularTime.ReturnSteps

