import JetWardLimitGroup

/-! # Freezing spectator slots and masking the others -/
noncomputable section
namespace ADM.Quantum.JetWard.Regulated.Ordered
open TorusSpace Filter
open scoped Topology InnerProductSpace
set_option synthInstance.maxHeartbeats 270000
set_option maxHeartbeats 1650000

variable {ι : Type} [DecidableEq ι] {o i : ι}
variable {E : ℕ → Type*} [∀ n, NormedAddCommGroup (E n)] [∀ n, InnerProductSpace ℝ (E n)]
variable {T : Net ι E}

/-- Insert the active smears f into the frozen background g on S,
after multiplying each inserted smear by the same cutoff b. -/
def plug (S : Finset ι) (b : R) (g : ι → R) (f : ↥S → R) (j : ι) :=
  if hj : j ∈ S then f ⟨j,hj⟩ * b else g j

theorem plug_mem (S : Finset ι) (b : R) (g : ι → R) (f : ↥S → R) (j : ↥S) :
    plug S b g f j = f j * b := by
  rw [plug,dif_pos j.property]

theorem plug_off (S : Finset ι) (b : R) (g : ι → R) (f : ↥S → R)
    {j : ι} (hj : j ∉ S) : plug S b g f j = g j := by
  rw [plug,dif_neg hj]

theorem plug_update (S : Finset ι) (b : R) (g : ι → R) (f : ↥S → R)
    (j : ↥S) (r : R) :
    plug S b g (Function.update f j r) = Function.update (plug S b g f) j.val (r*b) := by
  funext k
  by_cases he : k = j.val
  · subst k
    rw [plug_mem,Function.update_self,Function.update_self]
  rw [Function.update_of_ne he]
  by_cases hk : k ∈ S
  · have hne : (⟨k,hk⟩ : ↥S) ≠ j := fun h => he (congrArg Subtype.val h)
    rw [plug,dif_pos hk,Function.update_of_ne hne,plug,dif_pos hk]
  · rw [plug_off _ _ _ _ hk,plug_off _ _ _ _ hk]

theorem plug_swap (S : Finset ι) (b : R) (g : ι → R) (f : ↥S → R) (p l : ↥S) :
    plug S b g (f ∘ Equiv.swap p l) = plug S b g f ∘ Equiv.swap p.val l.val := by
  funext j
  by_cases hp : j = p.val
  · subst j
    rw [Function.comp_apply,Equiv.swap_apply_left,plug_mem,Function.comp_apply,
      Equiv.swap_apply_left,plug_mem]
  by_cases hl : j = l.val
  · subst j
    rw [Function.comp_apply,Equiv.swap_apply_right,plug_mem,Function.comp_apply,
      Equiv.swap_apply_right,plug_mem]
  rw [Function.comp_apply,Equiv.swap_apply_of_ne_of_ne hp hl]
  by_cases hj : j ∈ S
  · have h₁ : (⟨j,hj⟩ : ↥S) ≠ p := fun h => hp (congrArg Subtype.val h)
    have h₂ : (⟨j,hj⟩ : ↥S) ≠ l := fun h => hl (congrArg Subtype.val h)
    rw [plug,dif_pos hj,Function.comp_apply,Equiv.swap_apply_of_ne_of_ne h₁ h₂,
      plug,dif_pos hj]
  · rw [plug_off _ _ _ _ hj,plug_off _ _ _ _ hj]

def block (T : Net ι E) (S : Finset ι) (b : R) (g : ι → R) : Net (↥S) E := fun n =>
  { toFun := fun f => T n (plug S b g f)
    map_update_add' := by
      let dec : DecidableEq ↥S := inferInstance
      intro inst f i x y
      have he : inst = dec := Subsingleton.elim _ _
      subst inst
      rw [plug_update,plug_update,plug_update,add_mul,MultilinearMap.map_update_add]
    map_update_smul' := by
      let dec : DecidableEq ↥S := inferInstance
      intro inst f i r x
      have he : inst = dec := Subsingleton.elim _ _
      subst inst
      rw [plug_update,plug_update,smul_mul_assoc,MultilinearMap.map_update_smul] }

theorem block_apply (T : Net ι E) (S : Finset ι) (b : R) (g : ι → R)
    (n : ℕ) (f : ↥S → R) : block T S b g n f = T n (plug S b g f) := rfl

theorem block_caps (ht : Caps T) (S : Finset ι) (b : R) (g : ι → R) :
    Caps (block T S b g) := fun _ => ht _

theorem block_lower (hr : Lower T) (S : Finset ι) (b : R) (g : ι → R) :
    Lower (block T S b g) := by
  intro n f j u C hx
  simp only [block_apply,plug_update] at hx ⊢
  obtain ⟨m,δ,hδ,hd⟩ := hr n _ _ _ C hx
  obtain ⟨D,hD,h⟩ := jets_mul m b
  refine ⟨m,δ/D,div_pos hδ hD,fun v hv => hd (v*b) ?_⟩
  rw [← sub_mul]
  simpa only [mul_div_cancel₀ _ hD.ne'] using h _ (div_pos hδ hD) _ hv

theorem block_alternating (ht : Alternating o i T) {S : Finset ι}
    (ho : o ∈ S) (hi : i ∈ S) (b : R) (g : ι → R) :
    Alternating ⟨o,ho⟩ ⟨i,hi⟩ (block T S b g) := by
  intro n f
  rw [block_apply,plug_swap,block_apply]
  exact ht _ _


variable [Fintype ι]

theorem response_block {S : Finset ι} {b q : R} {g : ι → R}
    (hq : b*q=q) (hg : ∀ j ∉ S, b*g j=0) (n : ℕ) (u : R)
    {f : ↥S → R} (hf : ∀ i, q*f i=f i) :
    response (fun _ => 1/2) u (block T S b g n) f =
    response (fun _ => 1/2) (u*b) (T n) (plug S b g f) := by
  let v := plug S b g f
  let row (j : ι) := T n (Function.update v j (Stage.rho (u*b) (v j)))
  have h₀ : ∑ j ∈ S, row j = ∑ j, row j := by
    apply Finset.sum_subset (Finset.subset_univ S)
    intro j _ hj
    apply MultilinearMap.map_coord_zero (T n) j
    rw [Function.update_self,local_rho_zero]
    rw [show v j = g j from plug_off S b g f hj,hg j hj]
  change (∑ i, block T S b g n (Function.update f i (Stage.rho u (f i)))) = ∑ j, row j
  rw [← h₀,← Finset.sum_coe_sort S row]
  apply Finset.sum_congr rfl
  intro i _
  have h : b*f i=f i := fix_extend hq (hf i)
  have hh : b*Stage.rho u (f i) = Stage.rho u (f i) := by
    rw [Stage.rho,mul_add,mul_left_comm b u,fix_d h,mul_smul_comm,mul_left_comm b (d u),h]
  have hi : v i = f i := by rw [show v i = _ from plug_mem S b g f i,mul_comm,h]
  unfold row
  rw [block_apply,plug_update,hi,local_rho h,mul_comm _ b,hh]

theorem block_spatial (hs : FullSpatial T) {S : Finset ι} {b q : R} {g : ι → R}
    (hq : b*q=q) (hg : ∀ j ∉ S, b*g j=0) : SpatialOn q (block T S b g) := by
  intro u f f' hf hf'
  simp only [response_block (T:=T) hq hg _ u hf,response_block (T:=T) hq hg _ u hf',
    block_apply]
  exact hs _ _ _

#print axioms block_spatial
#print axioms block_lower
#print axioms block_alternating
end ADM.Quantum.JetWard.Regulated.Ordered
