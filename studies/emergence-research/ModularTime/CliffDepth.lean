import ModularTime.CliffBasis

noncomputable section
namespace ModularTime.Clifford
open scoped InnerProductSpace ComplexConjugate
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

open Set Submodule
variable {I : Type*} {R : I → Op H} {C : I → I → ℝ} {g : H}
  {n : ℕ} {A B : Op H}

theorem left (a : Bit A) (B : Op H) (c : ℝ) (x : H) :
    defect A B c (A x) = A (defect A B c x) := by
  simp only [vector,map_add,map_sub,map_smul,a.inv]
  module

theorem right (b : Bit B) (A : Op H) (c : ℝ) (x : H) :
    defect A B c (B x) = B (defect A B c x) := by
  simp only [vector,map_add,map_sub,map_smul,b.inv]
  module

abbrev firstSpace (R : I → Op H) (g : H) :=
  span ℂ (range fun i => R i g)

variable [Module.Finite ℂ (firstSpace R g)]

theorem raise_pair (a : ∀ i, Bit (R i))
    (r : Module.finrank ℂ (firstSpace R g) ≤ n+2) (u : AlgebraOn R g C n)
    {i j : I} (h : i≠j) (v : LinearIndepOn ℂ (fun t => R t g) {i,j}) :
    Kills R g (n+1) (defect (R i) (R j) (C i j)) := by
  obtain ⟨L,s,p⟩ := supplement r h v
  apply cover a u (u i j) _ L s p
  rintro t (rfl|q) x y
  · rw [LinearMap.comp_apply,left (a t),u t j x y,map_zero]
  · change t=j at q
    subst t
    rw [LinearMap.comp_apply,right (a j),u i j x y,map_zero]

end ModularTime.Clifford

