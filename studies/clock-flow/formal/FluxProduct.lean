import ClockFlow.FluxTwoSwaps

/-! The cone of finite mixtures of products. Weights are absorbed
in the first vector. -/
noncomputable section
namespace ClockFlow.Flux.Record
open Matrix Finset
open scoped ComplexConjugate
variable {I K : Type*}

def product (x y : I → ℂ) : Double I :=
  Matrix.of fun u v => x u.1 * y u.2 * conj (x v.1 * y v.2)

theorem mixture [Fintype K] (x y : K → I → ℂ) (w : K → ℝ) (h : ∀ k, 0 ≤ w k) :
    Separable (∑ k, w k • product (x k) (y k)) := by
  let e := (Fintype.equivFin K).symm
  refine ⟨Fintype.card K,fun k i => Real.sqrt (w (e k)) * x (e k) i,fun k => y (e k),?_⟩
  intro i j a b
  rw [Matrix.sum_apply]
  symm
  apply Fintype.sum_equiv e
  intro k
  simp only [product,smul_apply,of_apply,map_mul,Complex.conj_ofReal,Complex.real_smul]
  have s : (Real.sqrt (w (e k)) : ℂ)^2 = w (e k) := by
    exact_mod_cast Real.sq_sqrt (h (e k))
  linear_combination x (e k) i * y (e k) j * conj (x (e k) a) * conj (y (e k) b) * s

theorem sum_form {W : Double I} (h : Separable W) :
    ∃ (n : ℕ) (x y : Fin n → I → ℂ), W = ∑ k, product (x k) (y k) := by
  obtain ⟨n,x,y,g⟩ := h
  refine ⟨n,x,y,?_⟩
  ext i j : 1
  rw [Matrix.sum_apply]
  exact g i.1 i.2 j.1 j.2

theorem Separable.add {W V : Double I} (h : Separable W) (q : Separable V) :
    Separable (W+V) := by
  obtain ⟨n,x,y,rfl⟩ := sum_form h
  obtain ⟨m,a,b,rfl⟩ := sum_form q
  simpa [Fintype.sum_sum_type] using
    mixture (Sum.elim x a) (Sum.elim y b) (fun _ => 1) (fun _ => zero_le_one)

theorem Separable.zero : Separable (0 : Double I) := by
  refine ⟨0,fun _ _ => 0,fun _ _ => 0,?_⟩
  intros
  simp

theorem Separable.sum [Fintype K] {f : K → Double I} (h : ∀ i, Separable (f i)) :
    Separable (∑ i, f i) := by
  classical
  suffices ∀ s : Finset K, Separable (∑ i ∈ s, f i) from this _
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using (Separable.zero (I := I))
  | @insert a s n ih => rw [sum_insert n]; exact (h a).add ih

theorem Separable.smul {W : Double I} (q : Separable W) {r : ℝ} (h : 0 ≤ r) :
    Separable (r • W) := by
  obtain ⟨n,x,y,rfl⟩ := sum_form q
  rw [Finset.smul_sum]
  exact mixture x y (fun _ => r) (fun _ => h)

theorem product_sep (x y : I → ℂ) : Separable (product x y) := by
  refine ⟨1,fun _ => x,fun _ => y,?_⟩
  intros
  simp [product]

end ClockFlow.Flux.Record
