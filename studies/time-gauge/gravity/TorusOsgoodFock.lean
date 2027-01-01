import TorusOsgoodHusimi

/-! # Two-sided propagation and strong scalar readouts for actual anti-Wick operators -/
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
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 2500
set_option maxHeartbeats 720000
variable {κ : Type} [DecidableEq κ]

variable {ι : Type*} {L : Filter ι} {v : ι → ℝ → Fock κ}
  {F G U : ι → ℝ → Probe κ} {a : ι → ℝ → ℝ} {M : ℝ}

def measured (v : ℝ → Fock κ) (F : ℝ → Probe κ) (s : ℝ) : ℝ := (F s).expect (v s)

theorem quantum_propagate (hD : 0 < D) (hc : 0 ≤ C)
    (hp : ∀ᶠ j in L, ∀ t, |t| ≤ T → ‖v j t‖ ≤ 1 ∧
      (∀ z, 0 ≤ (F j t).value z) ∧
      ∀ z, |(G j t).value z| ≤ C * phi D ((F j t).value z))
    (hi : Tendsto (fun j => (F j 0).expect (v j 0)) L (𝓝 0))
    (hb : VanishingBalance L T (fun j => measured (v j) (F j))
      (fun j => measured (v j) (G j))) :
    UniformZero L T (fun j => measured (v j) (F j)) := by
  apply propagate hD hc hi hb
  filter_upwards [hp] with j hj t ht
  obtain ⟨hv,hn,hp⟩ := hj t ht
  unfold measured
  rw [← (F j t).mean hv,← (G j t).mean hv]
  exact ⟨(husimi _ hv).positive hn,(husimi _ hv).jensen hD hc
    ((F j t).admissible hv) ((G j t).admissible hv) hn hp⟩

theorem Probe.centered_bound (F U : Probe κ) (a : ℝ) {v : Fock κ} (hv : ‖v‖ ≤ 1)
    {δ ε : ℝ} (hδ : 0 < δ) (hn : ∀ z, 0 ≤ F.value z)
    (hb : ∀ z, |U.value z - a| ≤ M) (hu : ∀ z, F.value z < δ → |U.value z - a| ≤ ε) :
    ‖U.op v - (a:ℂ) • v‖^2 ≤ M^2/δ * F.expect v + ε^2 := by
  refine (U.centered a hv).trans ((le_abs_self _).trans ?_)
  rw [← F.mean hv]
  apply Law.readout (F.admissible hv) (U.centered_admissible a hv) hn hδ (sq_nonneg ε)
    (sq_nonneg M)
  · intro z
    rw [abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (abs_nonneg _) (hb z) _
  · intro z hz
    rw [abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (abs_nonneg _) (hu z hz) _

/-- Uniform convergence in Hilbert norm of the centered observable on the
evolving vector. The bounded symbols may vary with both parameters. -/
theorem quantum_readout
    (he : UniformZero L T (fun j => measured (v j) (F j)))
    (hb : ∀ᶠ j in L, ∀ t, |t| ≤ T → ‖v j t‖ ≤ 1 ∧
      (∀ z, 0 ≤ (F j t).value z) ∧ ∀ z, |(U j t).value z - a j t| ≤ M)
    (hc : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ j in L, ∀ t, |t| ≤ T →
      ∀ z, (F j t).value z < δ → |(U j t).value z - a j t| ≤ ε) :
    UniformZero L T (fun j t => ‖(U j t).op (v j t) - (a j t:ℂ) • v j t‖) := by
  intro ε hε
  obtain ⟨δ,hδ,hU⟩ := hc (ε/2) (half_pos hε)
  have hk : 0 < (M^2+1)/δ := by positivity
  have hε' : 0 < ε^2/2 := by positivity
  filter_upwards [hb,hU,he _ (div_pos hε' hk)] with j hj hUj hfj t ht
  obtain ⟨hv,hn,hbj⟩ := hj t ht
  have e := (F j t).centered_bound (U j t) (a j t) hv hδ hn hbj (hUj t ht)
  have r := mul_le_mul (div_le_div_of_nonneg_right (show M^2 ≤ M^2+1 by linarith) hδ.le)
    (le_abs_self ((F j t).expect (v j t)))
    (by rw [← Probe.mean _ hv]; exact (husimi _ hv).positive hn) hk.le
  have l := r.trans_lt ((lt_div_iff₀' hk).mp (hfj t ht))
  rw [abs_of_nonneg (norm_nonneg _)]
  apply lt_of_pow_lt_pow_left₀ 2 hε.le
  exact e.trans_lt (by nlinarith)

#print axioms quantum_propagate
#print axioms Probe.centered_bound
#print axioms quantum_readout
end ADM.Quantum.Osgood
