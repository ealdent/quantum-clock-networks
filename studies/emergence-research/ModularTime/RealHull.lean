import ModularTime.SquareZeros

/-! Real members of a sampled signed spectrum can be parameterized
using one complex coefficient per positive frequency. -/
namespace ModularTime.Squares
open Real Finset Set MeasureTheory Returns Unwrap Comparison
open scoped ComplexConjugate
noncomputable section
variable {I : Type*} [Fintype I]
variable {r : I → ℝ} {J K : Type*} {G : K → ℝ} {S : J → ℝ}

def signed (G : K → ℝ) (r : I → ℝ) :=
  ∀ k, G k = 0 ∨ (∃ i, G k = r i) ∨ ∃ i, G k = -r i

theorem real_form (q : signed G r) {x : J → ℂ} (h : x ∈ hull G S) (b : ℂ) :
    ∃ a : I → ℂ, ∃ c : ℝ, ∀ j, (b*x j).re = wave r a (S j)+c := by
  classical
  induction h using Submodule.span_induction generalizing b with
  | mem x e =>
    obtain ⟨k,rfl⟩ := e
    rcases q k with z|⟨i,v⟩|⟨i,v⟩
    · exact ⟨0,b.re,fun j => by simp [wave,dot_apply,line,z,turn,phase]⟩
    · refine ⟨Pi.single i b,0,fun j => ?_⟩
      simp [wave,line,v,dot_apply,Pi.single_apply,ite_mul,character]
    refine ⟨Pi.single i (conj b),0,fun j => ?_⟩
    simp [wave,line,v,dot_apply,Pi.single_apply,ite_mul,character,turn,neg_mul,mul_neg,phase_neg,
      Complex.mul_re]
  | zero => exact ⟨0,0,fun j => by simp [wave,dot_apply]⟩
  | add x y _ _ hx hy =>
    obtain ⟨a,c,e⟩ := hx b
    obtain ⟨u,v,f⟩ := hy b
    refine ⟨a+u,c+v,fun j => ?_⟩
    rw [Pi.add_apply,mul_add,Complex.add_re,e,f]
    simp only [wave,dot_apply,Pi.add_apply,add_mul,sum_add_distrib,Complex.add_re]
    ring
  | smul t x _ hx =>
    obtain ⟨a,c,e⟩ := hx (b*t)
    exact ⟨a,c,fun j => by rw [Pi.smul_apply,smul_eq_mul,← mul_assoc,e]⟩

def noSquares (W : Submodule ℂ (J → ℂ)) :=
  ∀ v : J → ℝ, (fun i => (v i:ℂ)) ∈ W → (fun i => (v i:ℂ)^2) ∈ W →
    ∀ i j, v i = v j

theorem generic {n : ℕ} (s : Function.Injective r) (u : ∀ i, 0 < r i)
    (no : ∀ i j, r j ≠ r i+r i) (size : 4*Fintype.card I+1 < n)
    (q : signed G r) (z : 0 ∈ range G) :
    ∀ᵐ S : Fin n → ℝ, noSquares (hull G S) := by
  filter_upwards [excluded s u no size] with S e
  intro v h l i j
  obtain ⟨a,c,d⟩ := real_form q h 1
  simp only [one_mul,Complex.ofReal_re] at d
  have w : (fun j => (1:ℂ)) ∈ hull G S := by
    obtain ⟨k,v⟩ := z
    have b : line G S k = fun _ => 1 := by ext;simp [line,v,turn,phase]
    exact b ▸ (Submodule.subset_span (mem_range_self k) : line G S k ∈ hull G S)
  have f : (fun j => ((v j:ℂ)-c)^2) ∈ hull G S := by
    convert (hull G S).add_mem ((hull G S).sub_mem l
      ((hull G S).smul_mem (2*(c:ℂ)) h)) ((hull G S).smul_mem ((c:ℂ)^2) w) using 1
    funext k
    simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul];ring
  obtain ⟨b,t,m⟩ := real_form q f 1
  have y := e a b t (fun k => by simpa [d,← Complex.ofReal_pow] using m k)
  simp [d,wave,dot_apply,y]

end
end ModularTime.Squares
