import LapsePairEnergy

/-! # The exact bracket must exceed every linear bound in the harmonic sum -/
noncomputable section
namespace ADM.LapseShell.Dual
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open Torus TorusSpace Phase Quantum MeasureTheory Finset
open scoped Real
set_option maxRecDepth 3500
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  {u : Study R (Torus.State μ F)} {A : Ω → R →ₗ[ℝ] ℝ}
  {l m : R} (P : Patch l m)
variable {d : Cap.Density Ω} {κ : ℝ}
/-- Linear growth in the harmonic sum is already incompatible with
the finite estimate. A single unbounded subsequence will suffice. -/
theorem beats {b D A : ℝ} (hb : 0 < b) (hd : 0 ≤ D) (ha : 0 ≤ A) (c : ℝ) :
    ∀ᶠ N in atTop, (D + 8 * (c * (1 + Band.harmonic N))) * A <
      3 * (b * Band.harmonic N)^2 := by
  have hp : 0 < 3*b^2 := by positivity
  filter_upwards [Band.harmonic_diverges.eventually (eventually_ge_atTop 1),
    Band.harmonic_diverges.eventually (eventually_gt_atTop ((D+16*|c|)*A/(3*b^2)))]
    with N h h'
  let x := Band.harmonic N
  change 1 ≤ x at h
  have hx := zero_lt_one.trans_le h
  have h₁ : (D+16*|c|)*A < x*(3*b^2) := (div_lt_iff₀ hp).mp h'
  have h₂ : D + 8*(c*(1+x)) ≤ (D+16*|c|)*x := by
    linarith only [le_mul_of_one_le_right hd h,le_mul_of_one_le_right (abs_nonneg c) h,
      mul_le_mul_of_nonneg_right (le_abs_self c) (by positivity : 0 ≤ 1+x)]
  refine (mul_le_mul_of_nonneg_right h₂ ha).trans_lt ?_
  calc
    _ = (D+16*|c|)*A*x := by ring
    _ < x*(3*b^2)*x := mul_lt_mul_of_pos_right h₁ hx
    _ = 3 * (b*x)^2 := by ring

def Rises {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (s : Array 1 E) :=
  ∀ C : ℝ, ∀ᶠ N in atTop, C * (1 + Band.harmonic N) < Band.fluxSum s N

theorem required (h : One.Readout u A) (hc : Contact u d l κ) (hm : Matched l m u)
    (hv : 0 < strength P d u.ψ.val κ) : Rises (P.probes u) := by
  intro C
  filter_upwards [beats hv (fixed_nn P u) (mark_nn P u) C] with N hn
  by_contra! he
  exact hn.not_ge ((energy P h hc hm N).trans
    (mul_le_mul_of_nonneg_right (add_le_add le_rfl (mul_le_mul_of_nonneg_left he
       (by norm_num))) (mark_nn P u)))
#print axioms beats
#print axioms required

end ADM.LapseShell.Dual
