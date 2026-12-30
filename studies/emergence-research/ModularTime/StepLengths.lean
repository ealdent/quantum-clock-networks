import ModularTime.StepGrowth

noncomputable section
namespace ModularTime.ReturnSteps
open Set Filter Submodule
open scoped InnerProductSpace Topology

variable {𝕜 : Type*} [RCLike 𝕜]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
variable {A : Action 𝕜 H} {h : ℝ}
variable {J : Type*} {ℓ : J → ℕ} {y : J → H}

variable [Fintype J] [FiniteDimensional 𝕜 H]
open Module

def Possible (A : Action 𝕜 H) (h : ℝ) (y : J → H) (n : ℕ) :=
  ∃ l : J → ℕ, (∀ j, 0<l j) ∧ ∑ j, l j = n ∧ n ≤ finrank 𝕜 (space A h y l)

theorem initial (indep : LinearIndependent 𝕜 y) :
    Possible A h y (Fintype.card J) := by
  refine ⟨fun _ => 1,fun _ => Nat.zero_lt_one,by simp,?_⟩
  have hi : span 𝕜 (range y) ≤ space A h y (fun _ => 1) :=
    span_le.mpr (range_subset_iff.mpr (start (fun _ => Nat.zero_lt_one)))
  rw [← finrank_span_eq_card indep]
  exact finrank_mono hi

theorem add_column (a : Generates A h y) (pos : ∀ j, 0<ℓ j)
    (ne : space A h y ℓ ≠ ⊤) (hi : ∑ j, ℓ j ≤ finrank 𝕜 (space A h y ℓ)) :
    Possible A h y ((∑ j, ℓ j)+1) := by
  classical
  obtain ⟨i,hx⟩ := grow a pos ne
  let l := fun j => ℓ j + if j=i then 1 else 0
  have le (j) : ℓ j≤l j := Nat.le_add_right _ _
  refine ⟨l,fun j => (pos j).trans_le (le j),by simp [l,Finset.sum_add_distrib],?_⟩
  have strict : space A h y ℓ < space A h y l := by
    apply lt_of_le_not_ge (mono le)
    intro he
    exact hx (he (column _ _ (by simp [l])))
  exact Nat.succ_le_of_lt (hi.trans_lt (finrank_lt_finrank_of_lt strict))

theorem lengths (a : Generates A h y) (indep : LinearIndependent 𝕜 y) :
    ∃ (l : J → ℕ) (_ : ∀ j, 0<l j) (e : Module.Basis (Slots l) 𝕜 H),
      ∀ i, e i = Krylov A h l y i := by
  classical
  let N := finrank 𝕜 H
  let P := Possible A h y
  obtain ⟨l,pos,eq,le⟩ := Nat.findGreatest_spec (P:=P) (n:=N)
    indep.fintype_card_le_finrank (initial indep)
  have top : space A h y l = ⊤ := by
    by_contra ne
    have v := add_column a pos ne (eq.le.trans le)
    rw [eq] at v
    obtain ⟨l',hp,he,h'⟩ := v
    exact Nat.findGreatest_is_greatest (P:=P) (n:=N) (Nat.lt_succ_self _)
      (h'.trans (space A h y l').finrank_le) ⟨l',hp,he,h'⟩
  have li : LinearIndependent 𝕜 (Krylov A h l y) := by
    apply linearIndependent_iff_card_le_finrank_span.mpr
    change Fintype.card (Slots l) ≤ finrank 𝕜 (space A h y l)
    simpa [Slots,Fintype.card_sigma] using eq.le.trans le
  exact ⟨l,pos,Module.Basis.mk li top.ge, fun i => Module.Basis.mk_apply _ _ i⟩

end ModularTime.ReturnSteps

