import TorusCanonicalLayout

/-! # Uniform transfer with a moving input -/
noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


open LatticeCharge (Site)
open AntiWick.Infinite (AllMode AllOcc Space neutral End)
open AntiWick.Infinite.Occupation (ParticleCap)
open Pair (gain waveAngle)
open Action (alpha beta)
open Real (exp)
variable {U V : Motion} {i : Site} {j : AllMode} {a b e f : ℂ}


open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window)
open ADM.Slice.Tidal
open ADM.Slice.Tidal.Fock (WaveMode)
open ADM.Slice.Tidal.Fock.Lift (Reserve)
variable {E : Fock.Lift.Scheme} {s c a : ℝ} {u : Atlas s c} {K : Set Fock.Space} {ε C : ℝ}
variable (ρ : TorusQuantum.Width) (w : Window u a)
variable (J : Reserve E)

/-- Compare two readouts against a preassigned target. This avoids an
operator-norm estimate on outputs outside compact sets. -/
theorem abstract_gap (P : End) (X Y : Physical) (x y : ↥neutral) :
    ‖observe X P x - y‖ ≤ ‖observe Y P x - y‖ + ‖P‖*‖X x-Y x‖ + ‖X y-Y y‖ := by
  have hx : X (observe X P x) = P (X x) := X.apply_symm_apply _
  have hy : Y (observe Y P x) = P (Y x) := Y.apply_symm_apply _
  rw [←dist_eq_norm,←X.isometry.dist_eq,hx,←dist_eq_norm,←Y.isometry.dist_eq (observe Y P x) y,hy,
    ← dist_eq_norm,←dist_eq_norm]
  have ht := (dist_triangle (P (X x)) (P (Y x)) (X y)).trans
    (add_le_add le_rfl (dist_triangle (P (Y x)) (Y y) (X y)))
  have he : dist (P (X x)) (P (Y x)) ≤ ‖P‖ * dist (X x) (Y x) := by
    rw [dist_eq_norm,←map_sub,dist_eq_norm]
    exact P.le_opNorm _
  rw [dist_comm (Y y) (X y)] at ht
  exact ht.trans ((add_le_add he le_rfl).trans_eq (by ac_rfl))

variable {T : Type*} [TopologicalSpace T] [CompactSpace T] {B : T → Device}

def separated (s c r t : ℝ) (B : Device) : Device :=
  radiate (elapsed s c t - elapsed s c r) B

theorem separated_compact (s c a : ℝ) (hb : ∀ i, ‖B i‖ ≤ C)
    (hc : ∀ x, Continuous (fun i => B i x)) (hK : IsCompact K) :
    ∃ K' : Set Fock.Space, IsCompact K' ∧ ∀ x ∈ K, ∀ r t : Reading a, ∀ i,
      separated s c r t (B i) x ∈ K' := by
  let M := |(-4/c)*Real.exp (-s)| * (1 + Real.exp a)
  have hK' := radiation_family_image hb hc (radiationTube_compact (M+M) hK)
  refine ⟨_,radiationTube_compact (M+M) hK',fun x hx r t i => ?_⟩
  have hrt : |elapsed s c t - elapsed s c r| ≤ M+M :=
    (abs_sub _ _).trans (add_le_add (elapsed_bound s c t.property)
      (elapsed_bound s c r.property))
  exact radiate_mem hrt ⟨(i,_),⟨mem_univ _,radiationTube_mem hrt hx⟩,rfl⟩

variable {ρ w J} {D : Layout J} {N : ℝ → ℕ}

theorem Runs.pair (hf : Runs ρ w D N) :
    Tendsto (fun h => (N h, D.labels (N h))) (𝓝[>] 0) atTop := by
  refine tendsto_atTop.2 (fun p => ?_)
  filter_upwards [hf.grows.eventually (eventually_ge_atTop p.1),
    (D.exhaust.comp hf.grows).eventually (eventually_ge_atTop p.2)] with h hR hL
  exact ⟨hR,hL⟩

/-- Strong convergence on the changing code, simultaneous in two clock
readings, the matched frame and a compact family of bounded readouts. -/
theorem Runs.readout_limit (hf : Runs ρ w D N) (hb : ∀ i, ‖B i‖ ≤ C)
    (hc : ∀ x, Continuous (fun i => B i x)) (hK : IsCompact K) (he : 0 < ε) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ β : ScaleTT.Frame, Pair.Matched s β → ∀ x ∈ K,
      ∀ r t : Reading a, ∀ i,
      ‖readout ρ w D (N h) (atPlanck β h) r t (B i) (J.physical (N h) x) -
        J.physical (N h) (separated s c r t (B i) x)‖ < ε := by
  obtain ⟨K',hK',hi⟩ := separated_compact s c a hb hc hK
  let η := ε/(|C|+2)
  have hc' : 0 < |C| + 2 := by positivity
  have hη : 0 < η := div_pos he hc'
  have hηe : (|C|+2)*η = ε := mul_div_cancel₀ _ hc'.ne'
  filter_upwards [(Runs.pair hf).eventually (radiation_beam_family s c a J hb hc hK hη),
    hf.close K hK η hη,hf.close K' hK' η hη] with h hh h₁ h₂ β hm x hx r t i
  let P := (carrierOp J (N h) (D.labels (N h)) (B i)).val
  have hp : Supported (D.sites (N h)) P :=
    (carrierOp_supported ..).mono (D.captures (N h))
  refine (abstract_gap P _ (comparison ρ w (D.sites (N h)) (atPlanck β h) r t) _ _).trans_lt ?_
  rw [comparison_local ρ w _ _ _ _ hp]
  have hP : ‖P‖ ≤ |C| :=
    (carrierOp_norm ..).trans ((hb i).trans (le_abs_self _))
  have h₃ := mul_le_mul hP (h₁ β hm r t x hx).le (norm_nonneg _) (abs_nonneg C)
  exact (add_lt_add (add_lt_add_of_lt_of_le (hh x hx r t r.property t.property i) h₃)
    (h₂ β hm r t _ (hi x hx r t i))).trans_eq (by rw [← hηe]; ring)

#print axioms abstract_gap
#print axioms separated_compact
#print axioms Runs.pair
#print axioms Runs.readout_limit

end ADM.Quantum.Osgood.Quadratic.Canonical
