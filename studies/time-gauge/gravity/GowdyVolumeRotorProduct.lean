import GowdyVolumeProp
import GowdyArealFourierBase
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! # Product states and scalar changes in the signed scale

A wave is a product exactly when almost all its values lie on one
complex line. Multiplication by any scalar function preserves this
property, and a multiplier nonzero almost everywhere reflects it.
Both input and output are actual Hilbert-space vectors.
-/
noncomputable section
namespace ADM.Gowdy.VolumeRotor
open History MeasureTheory Filter ArealFourier
open scoped InnerProductSpace Topology
set_option maxHeartbeats 850000
set_option maxRecDepth 2600

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

def Product (X : Kin E) : Prop := ∃ f : Weyl.H, ∃ v : E, X = tensor f v

theorem tensor_product (f : Weyl.H) (v : E) : Product (tensor f v) := ⟨f,v,rfl⟩

theorem product_iff_line (X : Kin E) :
    Product X ↔ ∃ v : E, ∀ᵐ k : ℝ ∂volume, ∃ z : ℂ, X k = z • v := by
  constructor
  · rintro ⟨f,v,rfl⟩
    exact ⟨v,(tensor_ae f v).mono fun k hk => ⟨f k,hk⟩⟩
  · rintro ⟨v,hv⟩
    let A := innerSL ℂ v
    refine ⟨A.compLp X,(⟪v,v⟫_ℂ)⁻¹ • v,?_⟩
    apply Lp.ext
    filter_upwards [hv,A.coeFn_compLp' X,tensor_ae (A.compLp X) ((⟪v,v⟫_ℂ)⁻¹ • v)]
      with k h hx ht
    obtain ⟨z,hz⟩ := h
    rw [ht,hx,hz,map_smul]
    change z • v = (z * ⟪v,v⟫_ℂ) • ((⟪v,v⟫_ℂ)⁻¹ • v)
    by_cases h₀ : v = 0
    · simp [h₀]
    rw [smul_smul,mul_assoc,mul_inv_cancel₀ (inner_self_ne_zero.mpr h₀),mul_one]

theorem Product.smul {X Y : Kin E} (hX : Product X) {z : ℝ → ℂ}
    (hz : ∀ᵐ k : ℝ ∂volume, Y k = z k • X k) : Product Y := by
  obtain ⟨v,hv⟩ := (product_iff_line X).mp hX
  apply (product_iff_line Y).mpr
  refine ⟨v,?_⟩
  filter_upwards [hv,hz] with k h hk
  obtain ⟨w,hw⟩ := h
  exact ⟨z k * w,by rw [hk,hw,smul_smul]⟩

theorem product_iff_smul {X Y : Kin E} {z : ℝ → ℂ}
    (hn : ∀ᵐ k : ℝ ∂volume, z k ≠ 0)
    (hz : ∀ᵐ k : ℝ ∂volume, Y k = z k • X k) : Product Y ↔ Product X := by
  refine ⟨fun h => h.smul (z := fun k => (z k)⁻¹) ?_,fun h => h.smul hz⟩
  filter_upwards [hn,hz] with k h hk
  rw [hk,inv_smul_smul₀ h]

theorem product_iff_phase {X Y : Kin E} {z : ℝ → ℂ}
    (hn : ∀ᵐ k : ℝ ∂volume, ‖z k‖ = 1)
    (hz : ∀ᵐ k : ℝ ∂volume, Y k = z k • X k) : Product Y ↔ Product X :=
  product_iff_smul (hn.mono fun _ hk => norm_ne_zero_iff.mp (hk.trans_ne one_ne_zero)) hz

theorem tensor_map (B : E →L[ℂ] E) (f : Weyl.H) (v : E) :
    B.compLp (tensor f v) = tensor f (B v) := by
  apply Lp.ext
  filter_upwards [B.coeFn_compLp' (tensor f v),tensor_ae f v,tensor_ae f (B v)]
    with k h h₁ h₂
  rw [h,h₁,h₂,map_smul]

def Reciprocal (f g : Weyl.H) : Prop := ∀ᵐ k : ℝ ∂volume, (k:ℂ) • g k = f k

variable {f g : Weyl.H}

theorem Reciprocal.tensor_eq (h : Reciprocal f g) (v : E) :
    ∀ᵐ k : ℝ ∂volume, (k:ℂ) • tensor g v k = tensor f v k := by
  filter_upwards [h,tensor_ae f v,tensor_ae g v] with k hk hf hg
  rw [hg,hf,smul_smul,← hk,smul_eq_mul]

theorem Reciprocal.independent (h : Reciprocal f g) (hf : f ≠ 0) (z : ℂ) : g ≠ z • f := by
  intro he
  have hn : ∀ᵐ k : ℝ ∂volume, k ≠ (z⁻¹).re := by rw [ae_iff]; simp
  apply hf
  apply Lp.ext
  filter_upwards [h,hn,Lp.coeFn_smul z f,Lp.coeFn_zero ℂ 2 (volume : Measure ℝ)]
    with k hk hk' hz h₀
  rw [h₀,Pi.zero_apply]
  by_contra hne
  rw [he,hz,Pi.smul_apply,smul_eq_mul,smul_eq_mul,← mul_assoc] at hk
  have hu := mul_right_cancel₀ hne (hk.trans (one_mul _).symm)
  have hki : (k:ℂ) = z⁻¹ := eq_inv_of_mul_eq_one_left hu
  exact hk' (by rw [← hki,Complex.ofReal_re])

#print axioms Product
#print axioms tensor_product
#print axioms product_iff_line
#print axioms Product.smul
#print axioms product_iff_smul
#print axioms product_iff_phase
#print axioms tensor_map
#print axioms Reciprocal
#print axioms Reciprocal.tensor_eq
#print axioms Reciprocal.independent
end ADM.Gowdy.VolumeRotor
