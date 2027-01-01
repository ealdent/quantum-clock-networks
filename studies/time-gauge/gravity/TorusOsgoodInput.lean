import TorusOsgoodLeakage

/-! # Sharp joint localization using regularity of the energy factor alone -/
noncomputable section
namespace ADM.Quantum.Osgood
open Filter Set MeasureTheory
open scoped Topology InnerProductSpace ComplexConjugate Real
open AntiWick (Fock basis)
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 2500
set_option maxHeartbeats 750000
variable {κ ι : Type} {e : ι ↪ κ}

open AntiWick.Infinite (analyze operator_inner operator_norm operator_selfAdjoint AllMode neutral)
variable [DecidableEq κ]

variable {F G U : Probe κ} {ε δ r : ℝ}

def Probe.capAt (F : Probe κ) (C : ℝ) (h : ∀ z, |F.value z| ≤ C) : Probe κ :=
  ⟨F.value,F.measurable,C,h⟩

theorem Probe.cap_norm (F : Probe κ) (h : ∀ z, |F.value z| ≤ ε) :
    ‖F.op‖ ≤ ε := by
  rw [Probe.same (F:=F) (G:=F.capAt ε h) (fun _ => rfl)]
  exact operator_norm _ _ _

theorem Probe.acts_contraction (F : Probe κ) (h : ∀ z, |F.value z| ≤ 1)
    {x : Fock κ} (hx : ‖x‖ ≤ 1) : ‖F.op x‖ ≤ 1 :=
  ((F.op).le_of_opNorm_le (F.cap_norm h) x).trans (by simpa only [one_mul] using hx)

theorem local_product (hu : ∀ z, |U.value z| ≤ 1) (hf : ∀ z, |F.value z * U.value z| ≤ ε)
    {x y : Fock κ} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    ‖⟪y,F.op (U.op x)⟫_ℂ‖ ≤ ε + ‖F.residual y‖ := by
  let X := U.capAt 1 hu
  have he : X.op = U.op := Probe.same (fun _ => rfl)
  have hx' : ‖X.env.mult x‖ ≤ 1 :=
    (X.env.bound x).trans (by change 1 * ‖x‖ ≤ 1; rwa [one_mul])
  have hg : ‖(F.product X).op‖ ≤ ε := (F.product X).cap_norm hf
  have hm := ((F.product X).op.le_opNorm x).trans (mul_le_of_le_one_right (norm_nonneg _) hx)
  have hi := (norm_inner_le_norm (𝕜:=ℂ) y ((F.product X).op x)).trans
    ((mul_le_of_le_one_left (norm_nonneg _) hy).trans (hm.trans hg))
  have hr := (norm_inner_le_norm (𝕜:=ℂ) (F.residual y) (X.env.mult x)).trans
    (mul_le_of_le_one_right (norm_nonneg _) hx')
  have hp := F.residual_product X y x
  rw [ContinuousLinearMap.sub_apply,inner_sub_right,ContinuousLinearMap.mul_apply,he] at hp
  have eq : ⟪y,F.op (U.op x)⟫_ℂ = ⟪y,(F.product X).op x⟫_ℂ - ⟪F.residual y,X.env.mult x⟫_ℂ := by
    rw [hp,sub_sub_cancel]
  rw [eq]
  exact (norm_sub_le _ _).trans (add_le_add hi hr)

theorem local_input (hu : ∀ z, |U.value z| ≤ 1) (hf : ∀ z, |F.value z * U.value z| ≤ ε)
    (hg : ∀ z, |F.value z - G.value z| ≤ δ)
    (hg' : ∀ y, ‖G.residual y‖^2 ≤ r * ‖y‖^2)
    {x : Fock κ} (hx : ‖x‖ ≤ 1) :
    |expect F.op (U.op x)| ≤ 2*δ + ε + Real.sqrt r := by
  have hy := U.acts_contraction hu hx
  have hq : ‖F.op - G.op‖ ≤ δ :=
    AntiWick.Infinite.operator_distance _ _ _ _ _ _ hg
  have he := expect_le hy hq
  have hc (z : κ → ℂ) : |G.value z * U.value z| ≤ ε + δ := by
    rw [show G.value z * U.value z =
      F.value z * U.value z - (F.value z - G.value z) * U.value z by ring]
    refine (abs_sub _ _).trans (add_le_add (hf z) ?_)
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hu z)).trans (hg z)
  have h1 := local_product hu hc hx hy
  have h2 : ‖G.residual (U.op x)‖ ≤ Real.sqrt r := by
    by_cases h : 0 ≤ r
    · exact Real.le_sqrt_of_sq_le ((hg' _).trans
        (mul_le_of_le_one_right h (by simpa using pow_le_pow_left₀ (norm_nonneg _) hy 2)))
    have hz := (hg' (U.op x)).trans (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge h) (sq_nonneg _))
    exact (le_of_sq_le_sq (hz.trans (sq_nonneg _)) (Real.sqrt_nonneg _))
  have hh : |expect G.op (U.op x)| ≤ ε + δ + Real.sqrt r :=
    (Complex.abs_re_le_norm _).trans (h1.trans (by gcongr))
  linarith [abs_sub_abs_le_abs_sub (expect F.op (U.op x)) (expect G.op (U.op x))]

#print axioms local_product
#print axioms local_input
end ADM.Quantum.Osgood
