import TorusUncertaintyWeyl
import TorusUncertaintyLimit

/-! # Sharp paired standing-wave observables on the translation-fixed sector -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Uncertainty
open MeasureTheory Set Filter
open scoped Topology InnerProductSpace Real ENNReal
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 200000
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

namespace Spectral
variable (A : Spectral H) (K : Submodule ℂ H)
  (h : ∀ S, MeasurableSet S → ∀ ψ : K, A.cut S ψ.val ∈ K)

private def onSpace (S : Set ℝ) : K →L[ℂ] K := by
  classical
  exact if hs : MeasurableSet S then
    ((A.cut S).comp K.subtypeL).codRestrict K (h S hs)
  else 0

private theorem onSpace_val {S : Set ℝ} (hs : MeasurableSet S) (ψ : K) :
    (onSpace A K h S ψ).val = A.cut S ψ.val := by
  unfold onSpace
  rw [dif_pos hs]
  rfl

def restrict : Spectral K where
  law ψ := A.law ψ.val
  finite _ := A.finite _
  cut := onSpace A K h
  whole ψ := Subtype.ext (by rw [onSpace_val _ _ _ MeasurableSet.univ, A.whole])
  mass S hs ψ := by
    rw [A.mass _ hs,← onSpace_val _ K h hs ψ]
    rfl
  adj S hs ψ v := by
    change ⟪(onSpace A K h S ψ).val,v.val⟫_ℂ = ⟪ψ.val,(onSpace A K h S v).val⟫_ℂ
    rw [onSpace_val _ _ _ hs,onSpace_val _ _ _ hs,A.adj _ hs]
  meet S T hs ht ψ := by
    apply Subtype.ext
    rw [onSpace_val _ _ _ hs,onSpace_val _ _ _ ht,onSpace_val _ _ _ (hs.inter ht),A.meet _ _ hs ht]

theorem restrict_val {S : Set ℝ} (hs : MeasurableSet S) (ψ : K) :
    ((A.restrict K h).cut S ψ).val = A.cut S ψ.val := onSpace_val A K h hs ψ

end Spectral

namespace Standing
open ADM.Gowdy
open ADM.Gowdy.Weyl (H₂ Unitary₂ phase phase_norm W W_mul W₂ vacuum₂ ket₂ pair_ket₂
  fourier fourier_W)
open ADM.Gowdy.Position₂ (Config observe base)
open ADM.Gowdy.Physical (Sector Local)
open HJ.Flow.DeSitter hiding Sector
set_option maxHeartbeats 1150000
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 4096

def neutralFourier (e : Torus.Catalog) (i : ℕ) : Torus.Unitary e :=
  Torus.restrict e (transform i) (by
    intro x
    simp only [Torus.mem_fixed,Torus.shift,transform_commutes,(transform i).injective.eq_iff])

def squared (i : ℕ) (a : ℝ) (z : Config) : ℝ := a^2 * Position₂.amplitudes z i

theorem squared_measurable (i : ℕ) (a : ℝ) : Measurable (squared i a) :=
  measurable_const.mul ((measurable_pi_apply i).comp Position₂.amplitudes_measurable)

/-- The two quadratures at one site rotate together under spatial translations. -/
def positionSquare (e : Torus.Catalog) (i : ℕ) (a : ℝ) : Spectral (Torus.fixed e) :=
  (along (squared_measurable i a)).restrict (Torus.fixed e) (by
    intro S hS ψ
    rw [along_cut _ hS]
    have hm : Measurable (fun y : ℕ → ℝ => a^2 * y i) :=
      measurable_const.mul (measurable_pi_apply i)
    exact fun u => Position₂.amplitudes_event (Torus.angles e u)
      (Position₂.rotation_restricted _) (hm hS) _ (ψ.property u))

def momentumSquare (e : Torus.Catalog) (i : ℕ) (b : ℝ) : Spectral (Torus.fixed e) :=
  (positionSquare e i b).pull (neutralFourier e i)

theorem square_le (i : ℕ) (a : ℝ) {w : ℝ} (hw : 0 ≤ w) (ψ : Sector) :
    ((along (squared_measurable i a)).law ψ).real (Iic (w^2)) ≤
    ((along (measurable_coord i a)).law ψ).real (window 0 w) := by
  letI : IsFiniteMeasure (Position.born (observe ψ)) :=
    ⟨by rw [Position.born_univ]; exact ENNReal.ofReal_lt_top⟩
  change ((Position.born (observe ψ)).map (squared i a)).real _ ≤
    ((Position.born (observe ψ)).map (coordinate i a)).real _
  rw [map_measureReal_apply (squared_measurable i a) measurableSet_Iic,
    map_measureReal_apply (measurable_coord i a) measurable_window]
  refine measureReal_mono ?_
  intro z hz
  change a^2 * ((z i).1^2 + (z i).2^2) ≤ w^2 at hz
  change a*(z i).1 ∈ Icc (0-w) (0+w)
  rw [zero_sub,zero_add]
  apply abs_le.mp
  apply le_of_sq_le_sq _ hw
  rw [sq_abs,mul_pow]
  nlinarith [mul_nonneg (sq_nonneg a) (sq_nonneg (z i).2)]

/-- These are actual sharp events on the neutral Hilbert space. Their
    construction uses the ambient Weyl relation only for the estimate. -/
theorem radial_bound (e : Torus.Catalog) (i : ℕ) (σ : Expectation (Torus.fixed e))
    {a b u v : ℝ} (hh : a*b ≠ 0) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    σ.read ((positionSquare e i a).cut (Iic (u^2))) +
    σ.read ((momentumSquare e i b).cut (Iic (v^2))) ≤ 1 + excess (a*b) u v := by
  rw [← map_add]
  refine σ.upper fun ψ => ?_
  rw [ContinuousLinearMap.add_apply,inner_add_right,Complex.add_re,
    (positionSquare e i a).test measurableSet_Iic,(momentumSquare e i b).test measurableSet_Iic,
    ←(positionSquare e i a).mass _ measurableSet_Iic,←(momentumSquare e i b).mass _ measurableSet_Iic]
  have h := (representation i a b).vector_bound hh hu hv 0 0 ψ.val
  rw [←(representation i a b).q.mass _ measurable_window,
    ←(representation i a b).p.mass _ measurable_window] at h
  exact (add_le_add (square_le i a hu ψ.val) (square_le i b hv (transform i ψ.val))).trans h

#print axioms radial_bound

#print axioms neutralFourier
#print axioms positionSquare
#print axioms momentumSquare
#print axioms square_le

end Standing
end ADM.Quantum.TorusAtlas.Uncertainty
