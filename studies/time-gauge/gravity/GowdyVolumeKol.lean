import GowdyVolumeKolRealize
import GowdyArealWindowBase

/-! # Momentum-preserving dilation

The unit vectors of a normalized Gram kernel give a fibrewise isometry
from scalar momentum wave functions into vector-valued wave functions.
Its matrix coefficients against translations recover the kernel on
every displaced diagonal, for arbitrary square-integrable inputs.
-/
noncomputable section
namespace ADM.Gowdy.VolumeKol
open Filter Set UniformSpace
open scoped ComplexConjugate
open scoped Topology InnerProductSpace
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 1000000
set_option maxRecDepth 2800

variable {K : ℝ → ℝ → ℂ}

open History MeasureTheory ArealWindow

theorem Normalized.norm_le (h : Normalized K) (p q : ℝ) : ‖K p q‖ ≤ 1 := by
  rw [← h.realize.gram]
  simpa only [h.realize.unit,mul_one] using
    (norm_inner_le_norm (𝕜 := ℂ) (h.realize.e p) (h.realize.e q))

variable (R : Realization K)

private theorem member (f : Kin ℂ) :
    MemLp (fun p => f p • R.e p) 2 (volume : Measure ℝ) := by
  refine (Lp.memLp f).mono ((Lp.memLp f).1.smul R.continuous.aestronglyMeasurable) ?_
  exact ae_of_all _ fun p => by rw [norm_smul,R.unit,mul_one]

private def embed (f : Kin ℂ) : Kin R.E := (member R f).toLp _

private theorem embed_ae (f : Kin ℂ) :
    ⇑(embed R f) =ᵐ[volume] fun p => f p • R.e p := (member R f).coeFn_toLp

/-- Fibrewise multiplication by the normalized Gram vectors. -/
def V : Kin ℂ →ₗᵢ[ℂ] Kin R.E where
  toFun := embed R
  map_add' f g := by
    apply Lp.ext
    filter_upwards [embed_ae R (f+g),embed_ae R f,embed_ae R g,Lp.coeFn_add f g,
      Lp.coeFn_add (embed R f) (embed R g)] with p h hf hg ha hb
    rw [h,ha,Pi.add_apply,add_smul,hb,Pi.add_apply,hf,hg]
  map_smul' c f := by
    rw [RingHom.id_apply]
    apply Lp.ext
    filter_upwards [embed_ae R (c • f),embed_ae R f,Lp.coeFn_smul c f,
      Lp.coeFn_smul c (embed R f)] with p h hf ha hb
    rw [h,ha,Pi.smul_apply,smul_eq_mul,mul_smul,hb,Pi.smul_apply,hf]
  norm_map' f := by
    change ‖embed R f‖ = ‖f‖
    rw [Lp.norm_def,Lp.norm_def]
    congr 1
    apply eLpNorm_congr_norm_ae
    filter_upwards [embed_ae R f] with p hp
    rw [hp,norm_smul,R.unit,mul_one]

theorem V_ae (f : Kin ℂ) :
    ⇑(V R f) =ᵐ[volume] fun p => f p • R.e p := embed_ae R f

theorem V_norm_ae (f : Kin ℂ) :
    ∀ᵐ p : ℝ, ‖V R f p‖ = ‖f p‖ := by
  filter_upwards [V_ae R f] with p hp
  rw [hp,norm_smul,R.unit,mul_one]

theorem V_multiplier (a : ℝ → ℂ) {f g : Kin ℂ} (h : ∀ᵐ p : ℝ, a p * f p = g p) :
    ∀ᵐ p : ℝ, a p • V R f p = V R g p := by
  filter_upwards [V_ae R f,V_ae R g,h] with p hf hg hp
  rw [hf,hg,← mul_smul,hp]

theorem V_event {S : Set ℝ} (hS : MeasurableSet S) (f : Kin ℂ) :
    V R (event hS f) = event hS (V R f) := by
  apply Lp.ext
  filter_upwards [V_ae R (event hS f),V_ae R f,event_ae hS f,event_ae hS (V R f)]
    with p h hf ha hb
  rw [h,ha,hb]
  by_cases hp : p ∈ S <;> simp [hp,hf]

theorem V_law (f : Kin ℂ) : law (V R f) = law f := by
  ext S hS
  rw [law_apply hS,law_apply hS,← V_event,LinearIsometry.norm_map]

theorem V_shift_ae (a : ℝ) (f g : Kin ℂ) :
    (fun p => ⟪V R f p,shift a (V R g) p⟫_ℂ) =ᵐ[volume]
      fun p => conj (f p) * g (p-a) * K p (p-a) := by
  filter_upwards [V_ae R f,shift_ae a (V R g),
    (measurePreserving_sub_right volume a).quasiMeasurePreserving.ae (V_ae R g)] with p hf hs hg
  rw [hs,hf,hg,inner_smul_left,inner_smul_right,R.gram,mul_assoc]

theorem Normalized.shift_integrable (h : Normalized K) (a : ℝ) (f g : Kin ℂ) :
    Integrable (fun p => conj (f p) * g (p-a) * K p (p-a)) := by
  exact (L2.integrable_inner (𝕜 := ℂ) (V h.realize f) (shift a (V h.realize g))).congr
    (V_shift_ae h.realize a f g)

theorem V_shift (a : ℝ) (f g : Kin ℂ) :
    ⟪V R f,shift a (V R g)⟫_ℂ = ∫ p : ℝ, conj (f p) * g (p-a) * K p (p-a) := by
  rw [L2.inner_def]
  exact integral_congr_ae (V_shift_ae R a f g)

#print axioms Normalized.norm_le
#print axioms V
#print axioms V_ae
#print axioms V_norm_ae
#print axioms V_multiplier
#print axioms V_event
#print axioms V_law
#print axioms V_shift_ae
#print axioms Normalized.shift_integrable
#print axioms V_shift

end ADM.Gowdy.VolumeKol
