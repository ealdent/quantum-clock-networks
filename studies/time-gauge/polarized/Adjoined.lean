import Regained
import Reciprocal

/- **The observables as operators with an adjoint.** The determinants of averages are linear maps from the states made by finitely many letters to the Hilbert space. The adjoint of each is again such a determinant, with the operators in the reversed order and with conjugate weights. So on a state with a definite geometry both act nearly like numbers. With `Reciprocal` this gives a bounded symmetric operator on the whole space, which is sharp as well. -/
namespace Adjoined
open Swaps Mirror Weave Entries Glide Evolve Faithful Large Firm Reversed Weighed Offaxis Determinants Regained Reciprocal
open MeasureTheory Filter Topology Asymptotics
open scoped ComplexConjugate InnerProductSpace

variable {n : ℕ} {r : ℝ}

theorem between_add (hr : 1 / 2 < r) (t : ℝ) (a b : Bool) (u v : Waves) : between hr t a b (u + v) = between hr t a b u + between hr t a b v := by
  simp only [between_eq, map_add, Finset.sum_add_distrib]

theorem between_smul (hr : 1 / 2 < r) (t : ℝ) (a b : Bool) (k : ℂ) (u : Waves) : between hr t a b (k • u) = k • between hr t a b u := by
  simp only [between_eq, map_smul, Finset.smul_sum]

theorem meters_add (hr : 1 / 2 < r) (c : ℝ) (l : List ((Bool × Bool) × ℝ)) (u v : Waves) : meters hr c l (u + v) = meters hr c l u + meters hr c l v := by
  induction l with
  | nil => rfl
  | cons x l ih => exact (congrArg _ ih).trans (between_add hr _ _ _ _ _)

theorem meters_smul (hr : 1 / 2 < r) (c : ℝ) (l : List ((Bool × Bool) × ℝ)) (k : ℂ) (u : Waves) : meters hr c l (k • u) = k • meters hr c l u := by
  induction l with
  | nil => rfl
  | cons x l ih => exact (congrArg _ ih).trans (between_smul hr _ _ _ _ _)

/-- The function of the angles whose average is a product. -/
noncomputable def turning (hr : 1 / 2 < r) (c : ℝ) (q : Fin n → ℝ → Bool × Bool → ℂ) (x : Fin n → ℝ × ℝ) (ord : List (Fin n)) (u : Waves) (θ : Fin n → ℝ) : Space := ∑ B, weight q θ B • into (meters hr c (entries ord B (instants x θ)) u)

theorem turning_averaged (hr : 1 / 2 < r) (c : ℝ) {q : Fin n → ℝ → Bool × Bool → ℂ} (hq : ∀ i b, Continuous fun φ => q i φ b) (x : Fin n → ℝ × ℝ) (ord : List (Fin n)) (u : Waves) : Integrable (turning hr c q x ord u) (turns n) :=
  turns_averaged (continuous_finset_sum _ fun B _ => (weight_continuous hq B).smul ((entries_continuous hr ord B c u).comp (instants_continuous x)))

theorem products_add (hr : 1 / 2 < r) (c : ℝ) {q : Fin n → ℝ → Bool × Bool → ℂ} (hq : ∀ i b, Continuous fun φ => q i φ b) (x : Fin n → ℝ × ℝ) (ord : List (Fin n)) (u v : Waves) : products hr c q x ord (u + v) = products hr c q x ord u + products hr c q x ord v := by
  refine Eq.trans ?_ (integral_add (turning_averaged hr c hq x ord u) (turning_averaged hr c hq x ord v))
  refine integral_congr_ae (Eventually.of_forall fun θ => ?_)
  simp only [meters_add, map_add, smul_add, Finset.sum_add_distrib]

theorem products_smul (hr : 1 / 2 < r) (c : ℝ) (q : Fin n → ℝ → Bool × Bool → ℂ) (x : Fin n → ℝ × ℝ) (ord : List (Fin n)) (k : ℂ) (u : Waves) : products hr c q x ord (k • u) = k • products hr c q x ord u := by
  refine Eq.trans ?_ (integral_smul k (turning hr c q x ord u))
  refine integral_congr_ae (Eventually.of_forall fun θ => ?_)
  simp only [turning, meters_smul, map_smul, Finset.smul_sum]
  exact Finset.sum_congr rfl fun B _ => smul_comm _ _ _

/-- The conjugate weights. -/
def mirrored {ι : Type*} (q : ι → ℝ → Bool × Bool → ℂ) (i : ι) (φ : ℝ) (b : Bool × Bool) : ℂ := conj (q i φ b)

/-- **The adjoint of a product of averages** has the reversed order and the conjugate weights. -/
theorem products_adjoint (hr : 1 / 2 < r) (c : ℝ) {q : Fin n → ℝ → Bool × Bool → ℂ} (hq : ∀ i b, Continuous fun φ => q i φ b) (x : Fin n → ℝ × ℝ) (ord : List (Fin n)) (w v : Waves) :
    ⟪products hr c q x ord w, into v⟫_ℂ = ⟪into w, products hr c (mirrored q) x ord.reverse v⟫_ℂ := by
  have hq' : ∀ i b, Continuous fun φ => mirrored q i φ b := fun i b => Complex.continuous_conj.comp (hq i b)
  have a : ⟪into w, products hr c (mirrored q) x ord.reverse v⟫_ℂ = ∫ θ, ⟪into w, turning hr c (mirrored q) x ord.reverse v θ⟫_ℂ ∂turns n :=
    ((innerSL ℂ (into w)).integral_comp_comm (turning_averaged hr c hq' x ord.reverse v)).symm
  have b : ⟪products hr c q x ord w, into v⟫_ℂ = ∫ θ, ⟪turning hr c q x ord w θ, into v⟫_ℂ ∂turns n := by
    rw [← inner_conj_symm, show ⟪into v, products hr c q x ord w⟫_ℂ = ∫ θ, ⟪into v, turning hr c q x ord w θ⟫_ℂ ∂turns n from ((innerSL ℂ (into v)).integral_comp_comm (turning_averaged hr c hq x ord w)).symm, ← integral_conj]
    simp only [inner_conj_symm]
  rw [a, b]
  refine integral_congr_ae (Eventually.of_forall fun θ => ?_)
  simp only [turning, sum_inner, inner_sum]
  refine Finset.sum_congr rfl fun B _ => ?_
  rw [inner_smul_left, inner_smul_right, LinearIsometry.inner_map_map, LinearIsometry.inner_map_map, meters_symm]
  congr 1
  · simp only [weight, mirrored, map_prod]
  · simp only [entries, List.map_reverse]

/-- A determinant of averages as a linear map. -/
noncomputable def matrix (hr : 1 / 2 < r) (c : ℝ) {q : Fin n → Fin n → ℝ → Bool × Bool → ℂ} (hq : ∀ i j b, Continuous fun φ => q i j φ b) (x : ℝ × ℝ) (ord : List (Fin n)) : Waves →ₗ[ℂ] Space where
  toFun u := determinant hr c q x ord u
  map_add' u v := by
    simp only [determinant, products_add hr c (fun i b => hq i _ b), smul_add, Finset.sum_add_distrib]
  map_smul' k u := by
    simp only [determinant, products_smul, Finset.smul_sum, RingHom.id_apply]
    exact Finset.sum_congr rfl fun σ _ => smul_comm _ _ _

theorem mirrored_continuous {q : Fin n → Fin n → ℝ → Bool × Bool → ℂ} (hq : ∀ i j b, Continuous fun φ => q i j φ b) (i j : Fin n) (b : Bool × Bool) : Continuous fun φ => mirrored (q i) j φ b := Complex.continuous_conj.comp (hq i j b)

/-- **The adjoint of a determinant.** -/
theorem matrix_adjoint (hr : 1 / 2 < r) (c : ℝ) {q : Fin n → Fin n → ℝ → Bool × Bool → ℂ} (hq : ∀ i j b, Continuous fun φ => q i j φ b) (x : ℝ × ℝ) (ord : List (Fin n)) (w v : Waves) :
    ⟪matrix hr c hq x ord w, into v⟫_ℂ = ⟪into w, matrix hr c (mirrored_continuous hq) x ord.reverse v⟫_ℂ := by
  show ⟪determinant hr c q x ord w, into v⟫_ℂ = ⟪into w, determinant hr c (fun i => mirrored (q i)) x ord.reverse v⟫_ℂ
  rw [determinant, determinant, sum_inner, inner_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [inner_smul_left, inner_smul_right, products_adjoint hr c (fun i b => hq i _ b), map_intCast (starRingEnd ℂ)]
  rfl

/-- **An observable that is sharp together with its adjoint.** -/
structure Sharp (u : ℝ → Waves) (X Y : ℝ → Waves →ₗ[ℂ] Space) (z : ℂ) : Prop where
  adjoint : ∀ c w v, ⟪X c w, into v⟫_ℂ = ⟪into w, Y c v⟫_ℂ
  one : Acts u (fun c => X c (u c)) z
  two : Acts u (fun c => Y c (u c)) (conj z)

/-- **The bounded operator made from a sharp observable is sharp.** -/
theorem Sharp.under {u : ℝ → Waves} {X Y : ℝ → Waves →ₗ[ℂ] Space} {z : ℂ} (h : Sharp u X Y z) :
    (fun c => Reciprocal.under into (X c) (into (u c)) - (((1 + ‖z‖ ^ 2)⁻¹ : ℝ) : ℂ) • into (u c)) =o[atTop] fun c => into (u c) := by
  refine isLittleO_iff.mpr fun η η0 => ?_
  have k : 0 < 1 + ‖z‖ := by positivity
  filter_upwards [isLittleO_iff.mp h.one (c := η / (1 + ‖z‖)) (by positivity), isLittleO_iff.mp h.two (c := η / (1 + ‖z‖)) (by positivity)] with c h1 h2
  have := under_sharp into (X c) (h.adjoint c) h1 h2
  rw [LinearIsometry.norm_map, Complex.coe_smul]
  refine this.trans (le_of_eq ?_)
  field_simp

#print axioms between_add
#print axioms between_smul
#print axioms meters_add
#print axioms meters_smul
#print axioms turning_averaged
#print axioms products_add
#print axioms products_smul
#print axioms products_adjoint
#print axioms mirrored_continuous
#print axioms matrix_adjoint
#print axioms Sharp.under
end Adjoined
