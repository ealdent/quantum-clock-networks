import SliceSelectorSpace

/-! # Full local products with exact compression at each positive resolution -/
noncomputable section
namespace ADM.Slice.Selector
open Pair MeasureTheory Set
open LocalAction.Torus (chord chord_symm)
open scoped InnerProduct InnerProductSpace Real Topology ENNReal
set_option synthInstance.maxHeartbeats 350000
set_option synthInstance.maxSize 4000
set_option maxHeartbeats 1300000
attribute [local instance] probability
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]


def price (δ : ℝ) : ℝ := (π/δ)^3

theorem price_pos {δ : ℝ} (hd : 0 < δ) : 0 < price δ := by
  unfold price
  positivity

theorem price_mass {δ : ℝ} (hd : 0 < δ) (hu : δ ≤ 1) (x : X) :
    haar.real (cell δ x) * price δ = 1 := by
  rw [cell_mass hd hu,price,← mul_pow,div_mul_div_cancel₀ Real.pi_pos.ne',
    div_self hd.ne',one_pow]

private def cut (δ : ℝ) (x : X) (u : H E) : H E :=
  ((Lp.memLp u).indicator (cell_measurable δ x)).toLp _

omit [InnerProductSpace ℂ E] in
private theorem cut_ae (δ : ℝ) (x : X) (u : H E) :
    ⇑(cut δ x u) =ᵐ[haar] (cell δ x).indicator (⇑u) := MemLp.coeFn_toLp _

variable (E) in
private def cutL (δ : ℝ) (x : X) : Op (H E) :=
  LinearMap.mkContinuous
    ({ toFun := cut δ x
       map_add' := by
         intro v w
         apply Lp.ext
         filter_upwards [cut_ae δ x (v+w),cut_ae δ x v,cut_ae δ x w,
           Lp.coeFn_add v w,Lp.coeFn_add (cut δ x v) (cut δ x w)] with z h₁ h₂ h₃ h₄ h₅
         rw [h₁,h₅,Pi.add_apply,h₂,h₃]
         by_cases hz : z ∈ cell δ x
         · rw [indicator_of_mem hz,indicator_of_mem hz,indicator_of_mem hz,h₄,Pi.add_apply]
         · rw [indicator_of_notMem hz,indicator_of_notMem hz,indicator_of_notMem hz,add_zero]
       map_smul' := by
         intro a v
         change cut δ x (a • v) = a • cut δ x v
         apply Lp.ext
         filter_upwards [cut_ae δ x (a • v),cut_ae δ x v,
           Lp.coeFn_smul a v,Lp.coeFn_smul a (cut δ x v)] with z h₁ h₂ h₃ h₄
         by_cases hz : z ∈ cell δ x <;> simp [h₁,h₄,hz,h₂,h₃] } : H E →ₗ[ℂ] H E)
    1 (by
       intro v
       rw [one_mul]
       apply Lp.norm_le_norm_of_ae_le
       filter_upwards [cut_ae δ x v] with z h
       change ‖cut δ x v z‖ ≤ _
       by_cases hz : z ∈ cell δ x <;> simp [h,hz])

/-- Localize the whole operator in a cell and divide by its mass. -/
def A (δ : ℝ) (x : X) (G : Op E) : Op (H E) :=
  (price δ : ℂ) • ((cutL E δ x) ∘L (G.compLpL 2 haar))

open scoped Classical in
theorem A_ae (δ : ℝ) (x : X) (G : Op E) (u : H E) :
    ∀ᵐ z ∂haar, A δ x G u z =
      if z ∈ cell δ x then (price δ : ℂ) • G (u z) else 0 := by
  unfold A
  change ∀ᵐ z ∂haar, ((price δ : ℂ) • cut δ x (G.compLp u)) z = _
  filter_upwards [Lp.coeFn_smul (price δ : ℂ) (cut δ x (G.compLp u)),
    cut_ae δ x (G.compLp u), G.coeFn_compLp u] with z h₁ h₂ h₃
  rw [h₁,Pi.smul_apply,h₂]
  by_cases hz : z ∈ cell δ x <;> simp [h₃,hz]

theorem equivariant (δ : ℝ) (x d : X) (G : Op E) (v : H E) :
    T E d (A δ x G v) = A δ (d+x) G (T E d v) := by
  apply Lp.ext
  filter_upwards [T_ae d (A δ x G v),T_ae d v,
    (measurePreserving_sub_right haar (loc d)).quasiMeasurePreserving.ae (A_ae δ x G v),
    A_ae δ (d+x) G (T E d v)] with z h₁ h₂ h₃ h₄
  rw [h₁,h₄,h₂]
  rw [h₃]
  by_cases hz : z ∈ cell δ (d+x)
  · rw [if_pos hz,if_pos ((cell_shift δ x d z).mpr hz)]
  · rw [if_neg hz,if_neg (not_congr (cell_shift δ x d z) |>.mpr hz)]

theorem disjoint {δ : ℝ} {x y : X} (hs : δ < chord x y) (G K : Op E) :
    A δ x G * A δ y K = 0 := by
  apply ContinuousLinearMap.ext
  intro u
  change A δ x G (A δ y K u) = 0
  apply Lp.ext
  filter_upwards [A_ae δ x G (A δ y K u),A_ae δ y K u,Lp.coeFn_zero E 2 haar]
    with z h₁ h₂ h₃
  by_cases hz : z ∈ cell δ x
  · have hn := Set.disjoint_left.mp (cells_disjoint hs) hz
    rw [h₁,h₂,h₃,if_pos hz,if_neg hn,map_zero,smul_zero,Pi.zero_apply]
  · rw [h₁,h₃,if_neg hz,Pi.zero_apply]

theorem local_product {δ : ℝ} {x y : X} (hs : δ < chord x y) (G K : Op E) :
    Commute (A δ x G) (A δ y K) := by
  exact (disjoint hs G K).trans (disjoint (chord_symm x y ▸ hs) K G).symm

#print axioms A_ae
#print axioms equivariant
#print axioms disjoint
#print axioms local_product
end ADM.Slice.Selector
