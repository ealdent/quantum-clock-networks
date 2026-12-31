import SliceLorentzBasis

/-! # Projecting a smooth ambient direction to an oriented unit normal -/
noncomputable section
namespace ADM.Slice.Lorentz
open Filter Set
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1100000

/-- Spatial coefficient of the tangential projection. -/
def parallel (g : Metric) (z : Jet) (v : V) : X :=
  up g z ((g z.1 v).comp z.2)

/-- Normal projection before normalization. -/
def residual (g : Metric) (z : Jet) (v : V) : V :=
  v - z.2 (parallel g z v)

def lengthSq (g : Metric) (T : V → V) (z : Jet) : ℝ :=
  -g z.1 (residual g z (T z.1)) (residual g z (T z.1))

def normal (g : Metric) (T : V → V) (z : Jet) : V :=
  (Real.sqrt (lengthSq g T z))⁻¹ • residual g z (T z.1)

/-- The open domain includes all spacelike jets where the transverse
    projection is timelike. T itself may have a large tangential part. -/
def locus (g : Metric) (O : Set V) (T : V → V) : Set Jet :=
  {z | z.1 ∈ O ∧ Spacelike g z ∧ 0 < lengthSq g T z}

variable {g : Metric} {z : Jet} {O : Set V} {T : V → V}

theorem residual_orth (hq : Spacelike g z) (v : V) (x : X) :
    g z.1 (residual g z v) (z.2 x) = 0 := by
  rw [residual,map_sub,ContinuousLinearMap.sub_apply,parallel,up_apply hq]
  exact sub_self _

theorem orth (hq : Spacelike g z) (T : V → V) (x : X) :
    g z.1 (normal g T z) (z.2 x) = 0 := by
  rw [normal,map_smul,ContinuousLinearMap.smul_apply,residual_orth hq,smul_zero]

theorem unit (hl : 0 < lengthSq g T z) : g z.1 (normal g T z) (normal g T z) = -1 := by
  let r := residual g z (T z.1)
  have he : g z.1 r r = -lengthSq g T z := (neg_neg _).symm
  unfold normal
  change g z.1 ((Real.sqrt (lengthSq g T z))⁻¹ • r)
    ((Real.sqrt (lengthSq g T z))⁻¹ • r) = _
  rw [map_smul,map_smul,ContinuousLinearMap.smul_apply,he,smul_eq_mul,smul_eq_mul,
    ← mul_assoc,← sq,inv_pow,Real.sq_sqrt hl.le,mul_neg,inv_mul_cancel₀ hl.ne']

theorem residual_smooth (hg : ContDiffAt ℝ ∞ g z.1) (ht : ContDiffAt ℝ ∞ T z.1)
    (hq : Spacelike g z) : ContDiffAt ℝ ∞ (fun y : Jet => residual g y (T y.1)) z := by
  have hf : ContDiffAt ℝ ∞ (fun y : Jet => g y.1) z := hg.comp z contDiffAt_fst
  have he : ContDiffAt ℝ ∞ (fun y : Jet => T y.1) z := ht.comp z contDiffAt_fst
  exact he.sub (contDiffAt_snd.clm_apply ((up_smooth hg hq).clm_apply
    ((hf.clm_apply he).clm_comp contDiffAt_snd)))

theorem length_smooth (hg : ContDiffAt ℝ ∞ g z.1) (ht : ContDiffAt ℝ ∞ T z.1)
    (hq : Spacelike g z) : ContDiffAt ℝ ∞ (lengthSq g T) z := by
  have hf : ContDiffAt ℝ ∞ (fun y : Jet => g y.1) z := hg.comp z contDiffAt_fst
  have hr := residual_smooth hg ht hq
  exact ((hf.clm_apply hr).clm_apply hr).neg

theorem normal_smooth (hg : ContDiffAt ℝ ∞ g z.1) (ht : ContDiffAt ℝ ∞ T z.1)
    (hq : Spacelike g z) (hl : 0 < lengthSq g T z) : ContDiffAt ℝ ∞ (normal g T) z :=
  (((length_smooth hg ht hq).sqrt hl.ne').inv (Real.sqrt_pos.mpr hl).ne').smul
    (residual_smooth hg ht hq)

theorem isOpen_locus (ho : IsOpen O) (hg : ContDiffOn ℝ ∞ g O) (ht : ContDiffOn ℝ ∞ T O) :
    IsOpen (locus g O T) := by
  rw [isOpen_iff_mem_nhds]
  rintro z ⟨hz,hq,hl⟩
  have hn := ho.mem_nhds hz
  have hf := hg.contDiffAt hn
  have hr := length_smooth hf (ht.contDiffAt hn) hq
  have h₀ : ∀ᶠ y : Jet in 𝓝 z, y.1 ∈ O := continuousAt_fst hn
  filter_upwards [h₀,spacelike_near (z:=z) hf hq,
    hr.continuousAt.eventually (lt_mem_nhds hl)] with y hy hp he
  exact ⟨hy,hp,he⟩

#print axioms unit
#print axioms normal_smooth
#print axioms isOpen_locus

end ADM.Slice.Lorentz
