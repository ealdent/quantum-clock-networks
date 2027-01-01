import TorusRicciDistance

/-! # Einstein solutions with a shear clock and a proper-time clock -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Homogeneous.Einstein
open TorusSpace Wheeler Filter Set
open TorusMetric
open scoped Topology ContDiff Matrix
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1200000
variable {s c : ℝ} {u : Atlas s c} {d : State}


/-- The smooth vacuum trajectory exists for either sign of the nonzero
branch, each of the five shear directions and any tolerance on the kick.
Its two canonical readings are the changing metric shear and the maximal
proper time between slices, the latter recovered from the expansion. -/
theorem einstein_clock (s : ℝ) {c : ℝ} (hc : c ≠ 0) (j : Fin 5) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (u : Atlas s c) (b : Gauge u) (p ε : ℝ) (γ : ℝ → State),
      p ≠ 0 ∧ |p| < δ ∧ 0 < ε ∧ Clock u j p ε γ ∧
      ContDiffOn ℝ ∞ γ (Ioo (-ε) ε) ∧
      StrictMonoOn (signal u γ j) (Ioo (-ε) ε) ∧
      (∀ x, StrictMonoOn (fun t => clockValue u (γ t) x) (Ioo (-ε) ε)) ∧
      (∀ t ∈ Ioo (-ε) ε, ADMAt b γ t ∧ ∀ x : Point,
        Reciprocal (components b γ) (dual b γ) (t,x) ∧
        Reciprocal (dual b γ) (components b γ) (t,x) ∧
        (∀ i j, ric (components b γ) (dual b γ) i j (t,x) =
          (3*c^2/16) * components b γ i j (t,x)) ∧
        (∃ i j k l, tidal b γ (t,x) i j k l ≠ 0) ∧
        ContDiffAt ℝ ∞ (timeField u γ) (t,x) ∧
        clockValue u (γ t) x - clockValue u (γ 0) x = proper b γ t) ∧
      ∀ r ∈ Ioo (-ε) ε, ∀ t ∈ Ioo (-ε) ε, r < t → ∀ x y : Point,
        IsGreatest (durations b γ ε r t) (clockValue u (γ t) y - clockValue u (γ r) x) := by
  obtain ⟨u,b,p,ε,γ,hp,hp',he,h,hs,hm,_⟩ := nonstationary s hc j hδ
  refine ⟨u,b,p,ε,γ,hp,hp',he,h,hs,hm,time_strict h,?_,fun _ hr _ ht hrt =>
    maximum h b hr ht hrt⟩
  intro t ht
  refine ⟨h.adm b ht,fun x => ?_⟩
  obtain ⟨h₁,h₂⟩ := reciprocal h.toTrajectory b ht x
  exact ⟨h₁,h₂,ricci_eq h.toTrajectory b ht x,tidal_ne h b ht x,smooth h ht x,
    elapsed h b ht x⟩

#print axioms einstein_clock
#print axioms ricci_eq
#print axioms tidal_ne
#print axioms elapsed_between
#print axioms eikonal
#print axioms longest
#print axioms maximum
end ADM.Quantum.TorusAtlas.Homogeneous.Einstein
