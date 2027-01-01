import TorusOsgoodLocalized

/-! # Sharp invariant windows and their norm on initially concentrated states -/
noncomputable section
namespace ADM.Quantum.Osgood
open Filter Set MeasureTheory
open scoped Topology
open Real (log exp)
variable {D C T A x y : ℝ}

open AntiWick (Fock)
open AntiWick.Infinite (analyze law resolution_sq operator operator_sub operator_norm
  operator_selfAdjoint operator_const diagonal diagonal_integrable operator_square)
open scoped InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 2800
set_option maxHeartbeats 1200000
variable {κ : Type} [DecidableEq κ]

open AntiWick (Invariant)
open AntiWick.Infinite (AllMode neutral physical component)

open AntiWick.Infinite (embed End)
open LatticeCharge (Site)
open TorusQuantum (Mode)
variable {A₀ B₀ P₀ : Detector} {h a b c : ℝ}

open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window time time_mem continuum rate)
variable {s : ℝ} {u : Atlas s c}

open TorusAtlas (weaken cutoff includeFinite)
open TorusAtlas.Clip (data restrict projection compactSet)
open TorusQuantum (modeIn decode)
variable {frame β : ScaleTT.Frame} {ρ : TorusQuantum.Width} {w : Window u a}
  {R S : Finset Site}


/-- Sharp sublevel selection before quantization. The resulting positive
operator need not be a projection. -/
def Detector.sharp (F : Detector) (r : ℝ) : Detector where
  value z := if |F.value z| ≤ r then 1 else 0
  measurable := Measurable.ite (measurableSet_le F.measurable.abs measurable_const)
    measurable_const measurable_const
  cap := 1
  bounded z := by split <;> simp
  invariant i t z := by simp only [F.invariant i t z]

variable {ι : Type} {L : Filter ι} {b₀ : ι → ScaleTT.Frame} {ε : ι → ℝ}

theorem sharp_window (F : Detector) (he : Tendsto ε L (𝓝 0))
    (hn : ∀ᶠ j in L, 0 ≤ ε j) :
    Windowing L b₀ F (fun j => (F.dilate (b₀ j).unit).sharp (ε j)) ε := by
  refine ⟨Eventually.of_forall fun j => ((F.dilate (b₀ j).unit).sharp (ε j)).bounded,?_,he⟩
  filter_upwards [hn] with j hj z
  change |F.value ((b₀ j).unit • z) * (if |F.value ((b₀ j).unit • z)| ≤ ε j then 1 else 0)| ≤ ε j
  split
  · simpa only [mul_one]
  · simpa only [mul_zero,abs_zero] using hj

theorem Detector.sharp_error (F : Detector) {r : ℝ} (hr : 0 < r)
    (hn : ∀ z, 0 ≤ F.value z) {v : ↥neutral} (hv : ‖v‖ ≤ 1) :
    ‖(F.sharp r).act v - v‖^2 ≤ expect F.act v / r := by
  have e := F.toProbe.centered_bound (F.sharp r).toProbe 1 (v:=v.val) hv
    (M:=1) (ε:=0) hr hn
    (fun z => by change |(if |F.value z| ≤ r then (1:ℝ) else 0) - 1| ≤ 1; split <;> simp)
    (fun z hz => by
      change |(if |F.value z| ≤ r then (1:ℝ) else 0) - 1| ≤ 0
      rw [if_pos ((abs_of_nonneg (hn z)).trans_le hz.le),sub_self,abs_zero])
  rw [Complex.ofReal_one,one_smul,one_pow,one_div,zero_pow (by decide : (2:ℕ) ≠ 0),
    add_zero,inv_mul_eq_div] at e
  exact e

theorem Detector.sharp_norm (F : Detector) {r : ℝ} (hr : 0 < r)
    (hn : ∀ z, 0 ≤ F.value z) {v : ↥neutral} (hv : ‖v‖ = 1) :
    1 - Real.sqrt (expect F.act v / r) ≤ ‖(F.sharp r).act‖ ∧ ‖(F.sharp r).act‖ ≤ 1 := by
  constructor
  · have hs := Real.sqrt_le_sqrt (F.sharp_error hr hn hv.le)
    rw [Real.sqrt_sq (norm_nonneg _)] at hs
    have h₁ := norm_le_norm_sub_add v ((F.sharp r).act v)
    rw [hv,norm_sub_rev] at h₁
    have h₂ := (F.sharp r).act.le_opNorm v
    rw [hv,mul_one] at h₂
    linarith
  · refine ContinuousLinearMap.opNorm_le_of_unit_norm zero_le_one fun x hx => ?_
    exact (F.sharp r).toProbe.acts_contraction (F.sharp r).bounded (x:=x.val) hx.le

theorem sharp_full {F : ι → Detector} {v : ι → ↥neutral}
    (he : ∀ᶠ j in L, 0 < ε j) (hn : ∀ᶠ j in L, ∀ z, 0 ≤ (F j).value z)
    (hv : ∀ᶠ j in L, ‖v j‖ = 1)
    (hy : Tendsto (fun j => expect (F j).act (v j) / ε j) L (𝓝 0)) :
    Tendsto (fun j => ‖((F j).sharp (ε j)).act‖) L (𝓝 1) := by
  have h := ((he.and hn).and hv).mono fun j hj =>
    (F j).sharp_norm hj.1.1 hj.1.2 hj.2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' ?_ tendsto_const_nhds
    (h.mono fun _ h' => h'.1) (h.mono fun _ h' => h'.2)
  simpa only [Real.sqrt_zero,sub_zero] using tendsto_const_nhds (x:=(1:ℝ)) |>.sub hy.sqrt

#print axioms sharp_window
#print axioms Detector.sharp_error
#print axioms Detector.sharp_norm
#print axioms sharp_full
end ADM.Quantum.Osgood
