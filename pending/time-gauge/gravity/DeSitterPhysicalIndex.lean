import DeSitterFlow
import TensorFormBasis

/-! # Grouping the two real tensor quadratures into one translation site -/
noncomputable section
namespace ADM.Quantum.HJ.Flow.DeSitter.Torus
open ADM.Gowdy
open ADM.Gowdy.UV (Step)
open Real Filter TorusSpace
open scoped Topology InnerProductSpace
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 4096

open TensorForm (Ray Forward Index)
open LatticeTT (Lattice)

abbrev Site := Ray × Fin 2
abbrev Catalog := ℕ ≃ Site

def idx (a : Site) (b : Fin 2) : Index := (a.1,a.2,b)

private def triple : Lattice ≃ Triple where
  toFun p := (p 0,p 1,p 2)
  invFun x := ![x.1,x.2.1,x.2.2]
  left_inv p := by funext i; fin_cases i <;> rfl
  right_inv _ := rfl

private theorem triple_ne {p : Lattice} (hp : p ≠ 0) : triple p ≠ 0 :=
  fun he => hp (triple.injective (show triple p = triple 0 from he))

private def oriented (a : Ray) (b : Fin 2) : Lattice :=
  if b = 0 then a.val else -a.val

private theorem oriented_ne (a : Ray) (b : Fin 2) : oriented a b ≠ 0 := by
  have h := TensorForm.forward_ne a.property
  fin_cases b <;> simp [oriented,h]

/-- Signs count independent real quadratures only. Both use the same
forward wave vector for translation of the real tensor basis. -/
def signed (i : Index) : Label :=
  (⟨triple (oriented i.1 i.2.2),triple_ne (oriented_ne _ _)⟩,i.2.1)

theorem signed_injective : Function.Injective signed := by
  rintro ⟨a,l,b⟩ ⟨d,m,f⟩ he
  have hm : l = m := congrArg Prod.snd he
  subst m
  have ho : oriented a b = oriented d f := triple.injective
    (congrArg (fun x : Label => x.1.val) he)
  fin_cases b <;> fin_cases f <;> simp [oriented] at ho
  · rw [show a = d from Subtype.ext ho]
  · exact (TensorForm.no_reverse a d ho).elim
  · exact (TensorForm.no_reverse d a ho.symm).elim
  · rw [show a = d from Subtype.ext ho]

theorem signed_surjective : Function.Surjective signed := by
  rintro ⟨⟨x,hx⟩,l⟩
  obtain ⟨p,rfl⟩ := triple.surjective x
  have hp : p ≠ 0 := by rintro rfl; exact hx rfl
  by_cases h : Forward p
  · exact ⟨(⟨p,h⟩,l,0),rfl⟩
  · have e : Forward (-p) := by rwa [TensorForm.forward_iff hp,not_not] at h
    refine ⟨(⟨-p,e⟩,l,1),Prod.ext (Subtype.ext ?_) rfl⟩
    change triple (oriented _ 1) = triple p
    simp [oriented]

def indices : Index ≃ Label := Equiv.ofBijective signed ⟨signed_injective,signed_surjective⟩

theorem indices_freq (i : Index) : freq (indices i) = TensorForm.K i := by
  rcases i with ⟨a,l,b⟩
  change √(lengthSq (triple (oriented a b))) = √(LatticeTT.freqSq a.val)
  fin_cases b <;> simp [lengthSq,triple,oriented,LatticeTT.freqSq,Fin.sum_univ_three]

private def positive (n : ℕ) : Site :=
  (⟨![(n:ℤ)+1,0,0],Or.inl (show 0 < (n:ℤ)+1 by omega)⟩,0)

instance site_infinite : Infinite Site := Infinite.of_injective positive (by
  intro n m he
  have h := congrArg (fun x : Site => x.1.val 0) he
  change (n:ℤ)+1 = m+1 at h
  omega)

def catalog : Catalog := Classical.choice nonempty_equiv_of_countable

variable (e : Catalog)

def reindex : ℕ × Fin 2 ≃ Label :=
  (e.prodCongr (Equiv.refl (Fin 2))).trans ((Equiv.prodAssoc Ray (Fin 2) (Fin 2)).trans indices)

def k (i : ℕ) := TensorForm.K (idx (e i) 0)

theorem k_pos (i : ℕ) : 0 < k e i := TensorForm.K_pos _

theorem reindex_freq (i : ℕ) (b : Fin 2) : freq (reindex e (i,b)) = k e i :=
  indices_freq (idx (e i) b)

def single (i : ℕ) := enumeration.symm (reindex e (i,0))

theorem single_injective : Function.Injective (single e) := by
  intro i j he
  exact congrArg Prod.fst ((reindex e).injective (enumeration.symm.injective he))

theorem single_freq (i : ℕ) : waveNumber enumeration (single e i) = k e i := by
  rw [waveNumber,single,Equiv.apply_symm_apply,reindex_freq]

theorem square_iff (M : ℝ → Step) :
    Square M ↔ Summable (fun i => ‖(M (k e i)).beta‖^2) := by
  unfold Square
  rw [← (reindex e).summable_iff]
  simp only [Function.comp_def,show ∀ x : ℕ × Fin 2, freq (reindex e x) = k e x.1 from
    fun x => reindex_freq e x.1 x.2]
  constructor
  · exact fun h => h.comp_injective (i := fun i => (i,(0:Fin 2)))
      (fun _ _ he => congrArg Prod.fst he)
  · intro h
    simpa only [mul_one] using h.mul_of_nonneg
      (hasSum_fintype (fun _ : Fin 2 => (1:ℝ))).summable (fun i => sq_nonneg _) (fun _ => zero_le_one)

#print axioms indices
#print axioms indices_freq
#print axioms catalog
#print axioms single_freq
#print axioms square_iff

end ADM.Quantum.HJ.Flow.DeSitter.Torus
