import ModularTime.EndLayers

noncomputable section
namespace ModularTime.Endpoints
open Clifford
open scoped InnerProductSpace ComplexConjugate
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {A B R : Op H}

variable {I : Type*} {P Q : I → Op H} {x : H} {n : ℕ}

namespace Layers
variable (L : Layers P Q x n)
include L

theorem boundary (l : List I) (h : l.length ≤ n+1) (i : I) :
    ∃ u ∈ L.low (n+1), ∃ c : ℂ,
        op P l x=u+c • L.last ∧ op Q l x=u+conj c • L.last := by
  by_cases e : l.length ≤ n
  · obtain ⟨eq,mem,_⟩ := L.lead l e i
    exact ⟨_,L.nested (Nat.succ_le_succ e) mem,0,by simp [eq]⟩
  cases l with
  | nil => simp at e
  | cons a l =>
    rw [List.length_cons] at h e
    have k : l.length=n := by omega
    obtain ⟨eq,_,j,r,v,hv,d⟩ := L.lead l k.le i
    rw [k] at hv d
    obtain ⟨w,hw⟩ := L.advance n le_rfl a v hv
    obtain ⟨z,u,hu,left,right⟩ := L.edge a j
    refine ⟨P a v+(r:ℂ) • u, Submodule.add_mem _ hw (Submodule.smul_mem _ _ hu),
      r*z,?_⟩
    rw [op,op,← eq,d,map_add,map_add,map_smul,map_smul,← w,left,right]
    rw [map_mul,Complex.conj_ofReal]
    constructor <;> module

theorem half (i : I) : Half P Q x x (n+1) := by
  intro l m h k
  obtain ⟨u,hu,c,p,q⟩ := L.boundary l h i
  obtain ⟨v,hv,d,r,s⟩ := L.boundary m k i
  have t : ⟪L.last,v⟫_ℂ=0 := by rw [← inner_conj_symm,L.apart v hv,map_zero]
  rw [p,q,r,s]
  simp only [inner_add_left,inner_add_right,inner_smul_left,inner_smul_right,L.apart u hu,t,
    inner_self_eq_norm_sq_to_K,RCLike.ofReal_eq_complex_ofReal,← Complex.ofReal_pow,
    mul_zero,zero_add,add_zero,starRingEnd_self_apply,Complex.add_re]
  have e (a b : ℂ) (x : ℝ) :
      (a*(conj b*(x:ℂ))).re=(conj a*(b*(x:ℂ))).re := by
    rw [← Complex.conj_re (a*_)]
    simp only [map_mul,starRingEnd_self_apply,Complex.conj_ofReal]
  rw [e]

theorem through (p : ∀ i, Bit (P i)) (q : ∀ i, Bit (Q i))
    (a : Grading P x) (b : Grading Q x) (i : I) (l : List I)
    (h : l.length ≤ n+2) :
    ‖op (projs P) l x‖^2 = ‖op (projs Q) l x‖^2 :=
  same_records p q a b (L.half i) l h

end Layers

end ModularTime.Endpoints

