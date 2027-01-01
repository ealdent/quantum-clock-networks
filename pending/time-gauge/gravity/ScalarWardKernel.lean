import ScalarWardPatch

/-! # Working on both legs of the same scalar Gram matrix -/
noncomputable section
namespace ADM.Quantum.ScalarWard.Depth
open JetWard JetWard.Regulated JetWard.Regulated.Ordered TorusSpace Filter
open scoped Topology InnerProductSpace
set_option synthInstance.maxHeartbeats 275000
set_option maxHeartbeats 1700000

variable {ι : Type}  {o i : ι} {q a b : R}
variable {E : ℕ → Type*} [∀ n, NormedAddCommGroup (E n)] [∀ n, InnerProductSpace ℝ (E n)]
variable {T : Net ι E}

abbrev Both (ι : Type) := ι ⊕ ι

def fst (f : Both ι → R) (i : ι) := f (.inl i)
def snd (f : Both ι → R) (i : ι) := f (.inr i)
def glue (f g : ι → R) : Both ι → R := Sum.elim f g

theorem fst_glue (f g : ι → R) : fst (glue f g) = f := rfl
theorem snd_glue (f g : ι → R) : snd (glue f g) = g := rfl

variable [DecidableEq ι]

theorem fst_left (f : Both ι → R) (i : ι) (u : R) :
    fst (Function.update f (.inl i) u) = Function.update (fst f) i u := by
  funext k
  by_cases e : k=i <;> simp [fst,e]
  rfl

theorem fst_right (f : Both ι → R) (i : ι) (u : R) :
    fst (Function.update f (.inr i) u) = fst f := by
  funext k
  simp [fst]

theorem snd_right (f : Both ι → R) (i : ι) (u : R) :
    snd (Function.update f (.inr i) u) = Function.update (snd f) i u := by
  funext k
  by_cases e : k=i <;> simp [snd,e]
  rfl

theorem snd_left (f : Both ι → R) (i : ι) (u : R) :
    snd (Function.update f (.inl i) u) = snd f := by
  funext k
  simp [snd]

def kernel (T : Net ι E) : Net (Both ι) (fun _ => ℝ) := fun n => {
  toFun f := ⟪T n (fst f),T n (snd f)⟫_ℝ
  map_update_add' := by
    let eq : DecidableEq (Both ι) := inferInstance
    intro inst f i u v
    have he : inst = eq := Subsingleton.elim _ _
    subst inst
    cases i <;> simp only [fst_left,fst_right,snd_left,snd_right,
      MultilinearMap.map_update_add,inner_add_left,inner_add_right]
  map_update_smul' := by
    let eq : DecidableEq (Both ι) := inferInstance
    intro inst f i r u
    have he : inst = eq := Subsingleton.elim _ _
    subst inst
    cases i <;> simp only [fst_left,fst_right,snd_left,snd_right,
      MultilinearMap.map_update_smul,real_inner_smul_left,real_inner_smul_right,smul_eq_mul]
}

theorem kernel_apply (T : Net ι E) (n : ℕ) (f : Both ι → R) :
    kernel T n f = ⟪T n (fst f),T n (snd f)⟫_ℝ := rfl

theorem kernel_caps (hc : Caps T) : Caps (kernel T) := by
  intro f
  obtain ⟨a,ha,h₁⟩ := hc (fst f)
  obtain ⟨b,hb,h₂⟩ := hc (snd f)
  exact ⟨a*b,mul_nonneg ha hb,fun n => (norm_inner_le_norm _ _).trans
    (mul_le_mul (h₁ n) (h₂ n) (norm_nonneg _) ha)⟩

theorem kernel_growth (hg : Growth T) : Growth (kernel T) := by
  obtain ⟨m,hm⟩ := hg
  refine ⟨m+m,?_⟩
  intro h hh p f
  obtain ⟨a,ha,h₁⟩ := hm h hh (p ∘ Sum.inl) (fst f)
  obtain ⟨b,hb,h₂⟩ := hm h hh (p ∘ Sum.inr) (snd f)
  refine ⟨a*b,mul_nonneg ha hb,?_⟩
  intro N j hN n
  rw [kernel_apply,pow_add,mul_mul_mul_comm a]
  exact (norm_inner_le_norm _ _).trans (mul_le_mul (h₁ N j hN n) (h₂ N j hN n)
    (norm_nonneg _) (by positivity))

theorem kernel_response [Fintype ι] (T : Net ι E) (n : ℕ) (h : R) (f : Both ι → R) :
    response (fun _ => 0) h (kernel T n) f =
    ⟪response (fun _ => 0) h (T n) (fst f),T n (snd f)⟫_ℝ +
    ⟪T n (fst f),response (fun _ => 0) h (T n) (snd f)⟫_ℝ := by
  simp only [response,Fintype.sum_sum_type,kernel_apply,fst_left,fst_right,snd_left,snd_right,
    sum_inner,inner_sum]
  rfl

#print axioms kernel_growth
#print axioms kernel_response
end ADM.Quantum.ScalarWard.Depth
