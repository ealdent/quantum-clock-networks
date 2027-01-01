import DustTowers
import DustDense

/-!
# Hilbert sums of band spaces

Counting measure on the discrete set of towers works for arbitrary
cardinality. Equality almost everywhere in this outer measure is
equality for every tower. Within each tower the energy coordinate
still has the chosen atomless measure.
-/
noncomputable section
namespace DustEnergy.Towers
set_option maxHeartbeats 500000
open MeasureTheory Filter Set
open scoped InnerProductSpace Topology Polynomial

variable {W : Type} [AddCommGroup W] [Module ℂ W] {H : Module.End ℂ W}
variable (T : Towers H) (B : Band)

instance : MeasurableSpace T.Index := ⊤
instance : MeasurableSingletonClass T.Index := ⟨fun _ => MeasurableSpace.measurableSet_top⟩

abbrev Space := Lp B.Space 2 (Measure.count : Measure T.Index)

def component (i : T.Index) : T.Space B →ₗ[ℂ] B.Space where
  toFun f := f i
  map_add' f g := Measure.ae_count_iff.mp (Lp.coeFn_add f g) i
  map_smul' c f := Measure.ae_count_iff.mp (Lp.coeFn_smul c f) i

theorem ext {f g : T.Space B} (hi : ∀ i, T.component B i f = T.component B i g) : f = g :=
  Lp.ext (Measure.ae_count_iff.mpr hi)

private def spike (i : T.Index) (x : B.Space) : T.Space B :=
  indicatorConstLp 2 (measurableSet_singleton i) (by simp) x

private theorem spike_apply (i : T.Index) (x : B.Space) (j : T.Index) [Decidable (j = i)] :
    T.component B j (T.spike B i x) = if j = i then x else 0 := by
  have h : ⇑(T.spike B i x) =ᵐ[Measure.count] ({i} : Set T.Index).indicator (fun _ => x) :=
    indicatorConstLp_coeFn
  change T.spike B i x j = _
  rw [Measure.ae_count_iff.mp h j]
  by_cases e : j = i <;> simp [e]

/-- Isometric placement in one copy of the energy space. -/
def place (i : T.Index) : B.Space →ₗᵢ[ℂ] T.Space B where
  toFun := T.spike B i
  map_add' x y := indicatorConstLp_add.symm
  map_smul' c x := by
    classical
    apply T.ext B
    intro j
    rw [map_smul, RingHom.id_apply, spike_apply, spike_apply]
    split <;> simp
  norm_map' x := by
    change ‖T.spike B i x‖ = ‖x‖
    unfold spike
    rw [norm_indicatorConstLp (p := 2) (by norm_num) (by norm_num)]
    simp [Measure.real]

theorem component_place (i : T.Index) (x : B.Space) (j : T.Index) [Decidable (j = i)] :
    T.component B j (T.place B i x) = if j = i then x else 0 := T.spike_apply B _ _ _

theorem inner_place (i : T.Index) (x : B.Space) (f : T.Space B) :
    ⟪T.place B i x, f⟫_ℂ = ⟪x, T.component B i f⟫_ℂ := by
  change ⟪T.spike B i x, f⟫_ℂ = _
  rw [spike, L2.inner_indicatorConstLp_eq_setIntegral_inner, integral_singleton]
  simp [Measure.real, component]

theorem dense_of_places (D : Submodule ℂ (T.Space B))
    (h : ∀ i (n : ℕ), T.place B i (B.realize (Polynomial.X ^ n)) ∈ D) :
    Dense (D : Set (T.Space B)) := by
  have all (i : T.Index) (p : ℂ[X]) : T.place B i (B.realize p) ∈ D := by
    induction p using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add, map_add]; exact D.add_mem hp hq
    | monomial n a =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, ← Polynomial.smul_eq_C_mul, map_smul, map_smul]
      exact D.smul_mem _ (h i n)
  have top : D.topologicalClosure = ⊤ := by
    apply Submodule.orthogonal_eq_bot_iff.mp
    refine bot_unique fun f hf => ?_
    rw [Submodule.mem_bot]
    apply T.ext B
    intro i
    rw [map_zero, ← inner_self_eq_zero (𝕜 := ℂ)]
    refine B.realize_dense.induction_on (p := fun x => ⟪x, T.component B i f⟫_ℂ = 0)
      (T.component B i f) (isClosed_eq (continuous_id.inner continuous_const) continuous_const)
      (fun p => ?_)
    dsimp only
    rw [← T.inner_place]
    exact (Submodule.mem_orthogonal _ _).mp hf _ (D.le_topologicalClosure (all i p))
  rw [dense_iff_closure_eq, ← Submodule.topologicalClosure_coe, top]
  rfl

#print axioms ext
#print axioms component_place
#print axioms inner_place
#print axioms dense_of_places
end DustEnergy.Towers
