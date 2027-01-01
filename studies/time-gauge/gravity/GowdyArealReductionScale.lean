import GowdyArealReductionMotion

/-! # The omitted scale pair and the exact vacuum initial-data problem -/
noncomputable section
namespace ADM.Gowdy.ArealReduction
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open MeasureTheory Real
open scoped Interval Topology
open ArealCanonical (Q P E boundary)
open ArealForm (u)

open Cauchy
variable {d : Data} {s c L ε : ℝ} {φ γ : Field}

/-- Momentum of log L from the field rescaling at the initial slice. -/
def logMomentum (ε L s : ℝ) (d : Data) (γ : Field) :=
  L * ∫ x in 0..2*π, ε * (γ (s,x) + d.p x - 2 + d.g x^2/4)

theorem scale_coeff (h : Development d s c φ γ) (ε L : ℝ) :
    L * (Path.moving (fun _ => L) (fun _ => s) φ γ).scaleMomentum ε s =
      logMomentum ε L s d γ := by
  unfold logMomentum Path.scaleMomentum
  congr 1
  apply intervalIntegral.integral_congr
  intro x _
  simp only [Path.scaleDensity,Path.moving,Path.F,Path.G,Path.U,u,(h.trace x).1,(h.trace x).2]

theorem log_rate {l : ℝ → ℝ} {a : ℝ} (hL : 0 < l a)
    (hl : DifferentiableAt ℝ l a) (P₀ : ℝ) :
    l a * P₀ * deriv (fun b => log (l b)) a = P₀ * deriv l a := by
  rw [(hl.hasDerivAt.log hL.ne').deriv]
  field_simp

/-- The choice of base value of γ changes the scale momentum by a
nondegenerate affine function, even at spatially constant data. -/
theorem base_shift (d : Data) (hs : 0 < s) (ε L c : ℝ) :
    logMomentum ε L s d (d.gamma s c) =
    logMomentum ε L s d (d.gamma s 0) + 2*π*ε*L*c := by
  let w (x : ℝ) := ε * (d.gamma s 0 (s,x) + d.p x - 2 + d.g x^2/4)
  have hc : Continuous (fun x : ℝ => d.gamma s 0 (s,x)) :=
    continuous_iff_continuousAt.mpr fun x => ((d.cover hs 0).1.regular.x (s,x) hs).continuousAt
  have hw : Continuous w := by
    have hp := d.p1.continuous
    have hg := d.g2.continuous
    unfold w
    fun_prop
  have he (x : ℝ) : ε * (d.gamma s c (s,x) + d.p x - 2 + d.g x^2/4) = w x + ε*c := by
    simp only [w,Data.gamma,reconstruct]
    ring
  unfold logMomentum
  simp_rw [he]
  rw [intervalIntegral.integral_add (hw.intervalIntegrable _ _)
    (intervalIntegrable_const), intervalIntegral.integral_const,smul_eq_mul,sub_zero]
  change L * ((∫ x in 0..2*π, w x) + _) = L * (∫ x in 0..2*π, w x) + _
  ring

def baseFor (ε L s : ℝ) (d : Data) (m : ℝ) :=
  (m - logMomentum ε L s d (d.gamma s 0)) / (2*π*ε*L)

theorem base_iff (d : Data) (hs : 0 < s) (hε : ε^2 = 1) (hL : 0 < L) (c m : ℝ) :
    logMomentum ε L s d (d.gamma s c) = m ↔ c = baseFor ε L s d m := by
  have hn : ε ≠ 0 := fun e => by simp [e] at hε
  have hd : 2*π*ε*L ≠ 0 := by positivity
  rw [base_shift d hs,baseFor,eq_div_iff hd]
  constructor <;> intro h <;> linarith

theorem determined (h : Development d s c φ γ) (hs : 0 < s)
    (hε : ε^2 = 1) (hL : 0 < L) (m : ℝ) :
    logMomentum ε L s d γ = m ↔ c = baseFor ε L s d m := by
  obtain ⟨hp,hz⟩ := h.necessary hs
  have he := (h.unique (Data.develop hp hz hs c) hs).2
  rw [←base_iff d hs hε hL]
  have e (x : ℝ) : γ (s,x) = d.gamma s c (s,x) := he (show (s,x) ∈ halfPlane from hs)
  simp only [logMomentum,e]

/-- The global momentum is unrestricted. The only remaining compatibility
condition on periodic wave data is vanishing total translation charge. -/
theorem canonical_data (d : Data) (hs : 0 < s) (hε : ε^2 = 1) (hL : 0 < L) (m : ℝ) :
    (∃! c : ℝ, ∃ φ γ, Development d s c φ γ ∧ logMomentum ε L s d γ = m) ↔
      d.Circle ∧ d.momentum = 0 := by
  constructor
  · rintro ⟨_,⟨_,_,h,_⟩,_⟩
    exact h.necessary hs
  rintro ⟨hp,hz⟩
  refine ⟨baseFor ε L s d m,⟨_,_,Data.develop hp hz hs _,
    (base_iff d hs hε hL _ _).mpr rfl⟩,?_⟩
  rintro c ⟨φ,γ,h,hp'⟩
  exact (determined h hs hε hL m).mp hp'

#print axioms scale_coeff
#print axioms log_rate
#print axioms base_shift
#print axioms base_iff
#print axioms determined
#print axioms canonical_data

end ADM.Gowdy.ArealReduction
