import TorusShearVacMask

/-! # Restriction of repeated Bargmann derivatives to one complex coordinate -/
noncomputable section
namespace ADM.Quantum.TorusShearVac
open TorusSpace Wheeler Filter
open LatticeCharge (Site)
open TorusModuli (Input Inside Chart Hom)
open TorusQuantum (Width Mode Occ)
open Bargmann
open scoped Topology ContDiff ComplexConjugate
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1200000

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {l : Label ι} {o : Phase ι} {f h : Phase ι → ℂ} {t : ℂ}

variable {v u d e : ℂ}

def axis (i : ι) : Phase ι →L[ℝ] Phase ι :=
  LinearMap.toContinuousLinearMap {
    toFun z := (0,Pi.single i (z.2 i))
    map_add' z w := by simp [Pi.single_add]
    map_smul' a z := by
      simp
      funext j
      by_cases h : j = i <;> simp [Pi.single_apply,h] }

def plane (i : ι) (r : ℝ) (z : Phase ι) : Phase ι := origin r + axis i z

theorem plane_eq (i : ι) (r : ℝ) (z : Phase ι) :
    plane i r z = (r,Pi.single i (z.2 i)) := by
  change ((r,0) : Phase ι) + ((0,Pi.single i (z.2 i)) : Phase ι) = _
  simp

@[simp] theorem plane_origin (i : ι) (r : ℝ) : plane i r (origin r) = origin r := by
  simp [plane_eq,origin]

theorem plane_smooth (i : ι) (r : ℝ) : ContDiff ℝ ∞ (plane i r) :=
  contDiff_const.add (axis i).contDiff

theorem axis_fix (i : ι) (w : ℂ) :
    axis i (0,Pi.single i w) = (0,Pi.single i w) := by
  change ((0, Pi.single i ((Pi.single i w : ι → ℂ) i)) : Phase ι) = _
  rw [Pi.single_eq_same]

theorem D_plane (i : ι) (r : ℝ) (z : Phase ι) (hf : DifferentiableAt ℝ f (plane i r z)) :
    Bargmann.D (i,true) (f ∘ plane i r) z = Bargmann.D (i,true) f (plane i r z) := by
  have he : HasFDerivAt (plane i r) (axis i) z := (axis i).hasFDerivAt.const_add (origin r)
  rw [Bargmann.D,(hf.hasFDerivAt.comp z he).fderiv,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply,axis_fix,axis_fix]
  rfl

theorem raw_plane (i : ι) (r : ℝ) (hf : Smooth f (origin r)) (n : ℕ) :
    raw (i,true) (origin r) (f ∘ plane i r) n = raw (i,true) (origin r) f n := by
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    have ht : Tendsto (plane i r) (𝓝 (origin r)) (𝓝 (origin r)) :=
      by simpa only [plane_origin] using (plane_smooth i r).continuous.tendsto (origin r)
    have he : Bargmann.D (i,true) (f ∘ plane i r) =ᶠ[𝓝 (origin r)]
        (Bargmann.D (i,true) f ∘ plane i r) :=
      (ht.eventually hf).mono fun z hz => D_plane i r z (hz.differentiableAt (by simp))
    rw [raw_step,raw_step,raw,jet_congr_at _ he]
    exact ih (hf.step _)

theorem Reads.restrict {i : ι} {r : ℝ} (hf : Reads (i,true) (origin r) t f v d) :
    Reads (i,true) (origin r) t (f ∘ plane i r) v d := by
  have ht : Tendsto (plane i r) (𝓝 (origin r)) (𝓝 (origin r)) :=
    by simpa only [plane_origin] using (plane_smooth i r).continuous.tendsto (origin r)
  have he (n : ℕ) : coef (i,true) (origin r) t (f ∘ plane i r) n =
      coef (i,true) (origin r) t f n := by rw [coef,coef,raw_plane i r hf.smooth]
  exact ⟨(ht.eventually hf.smooth).mono fun z hz => hz.comp z (plane_smooth i r).contDiffAt,
    hf.value.congr_fun he,hf.euler.congr_fun fun n => congrArg ((n:ℂ)*·) (he n)⟩

#print axioms raw_plane
#print axioms Reads.restrict

end ADM.Quantum.TorusShearVac
