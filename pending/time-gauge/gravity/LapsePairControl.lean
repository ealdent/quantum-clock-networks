import LapsePairCharge

/-! # A spatial bracket with controlled harmonic sums excludes the entire window -/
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
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {s : Array 1 E}

def Controlled (s : Array 1 E) :=
  ∃ C : ℝ, ∀ N, Band.fluxSum s N ≤ C * (1 + Band.harmonic N)

theorem incompatible (hr : Rises s) (hb : Controlled s) : False := by
  obtain ⟨C,hC⟩ := hb
  obtain ⟨N,hN⟩ := (hr C).exists
  exact hN.not_ge (hC N)

/-- A uniform upper bound on each signed edge is sufficient. -/
theorem by_edge {C : ℝ} (hc : 0 ≤ C) (h : ∀ n, s.skew (ray n) 0 ≤ C) :
    Controlled s := by
  refine ⟨C,fun N => ?_⟩
  rw [mul_add,mul_one]
  apply le_add_of_nonneg_of_le hc
  rw [Band.harmonic,mul_sum]
  apply sum_le_sum
  intro n _
  rw [← mul_div_assoc,mul_one]
  exact div_le_div_of_nonneg_right (h n) (Band.r_pos _).le

theorem by_modes {C : ℝ} (hc : 0 ≤ C)
    (h : ∀ n j : ℕ, bracket l m u (P.S n) (P.C j) ≤ C) :
    Controlled (P.probes u) := by
  refine by_edge (by exact mul_nonneg (by norm_num : (0:ℝ) ≤ 4) hc) (fun n => ?_)
  rw [P.skew]
  linarith only [h n n,h n (n+1),h (n+1) n,h (n+1) (n+1)]

theorem blank (h : One.Readout u A) (hc : Contact u d l κ) (hm : Matched l m u)
    (hk : κ ≠ 0) (hb : Controlled (P.probes u)) : Blank P d u.ψ.val := by
  by_contra hv
  exact incompatible (required P h hc hm (charged P hv hk)) hb

theorem zero {q : Cap.Ensemble Ω} (h : One.Acts u q) (hc : Contact u q.volume l κ)
    (hm : Matched l m u) (hk : κ ≠ 0) (hb : Controlled (P.probes u)) : u.ψ.val = 0 := by
  have hr : One.Readout u q.A := ⟨fun p x => by
      simpa only [One.evalCap,q.value] using h p x,
    fun z p => by simpa using q.cs z p⟩
  by_contra hx
  exact active P q hx (blank P hr hc hm hk hb)
#print axioms incompatible
#print axioms by_edge
#print axioms by_modes
#print axioms blank
#print axioms zero

end ADM.LapseShell.Dual
