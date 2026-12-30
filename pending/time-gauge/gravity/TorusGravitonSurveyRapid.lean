import TorusGravitonSurveyRapidControl

/-! # Rapid pair transport for a vacuum launched at an arbitrary offset

The estimate is uniform in the entire observation band and in both
endpoints. Excitations at other sites need only satisfy a common cap
on their occupation means.
-/

noncomputable section
namespace ADM.Quantum.Osgood.Pair.Survey

open Filter
open LatticeCharge (Site)
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window)
open TorusAtlas.Clip.Boundary (particles)
open AntiWick.Infinite (neutral vacuum vacuum_unit)
open AntiWick.Infinite.Occupation (ModeBound)
open Sample (Hilbert)
open Edge (travel travel_self travel_unit)
open Real (exp)
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

variable {s c a x t h C D r : ℝ} {u : Atlas s c} {w : Window u a}
  {β : ScaleTT.Frame} {ρ : TorusQuantum.Width} {N n : ℕ} {i : Site}
  {y : Hilbert} {ψ : ℝ → Hilbert}

theorem disk_motion_at {k : ℝ} (hk : k ≠ 0) (x : ℝ) : DiskMotion k (disk k x) :=
  ⟨disk_inside hk x,disk_motion hk x⟩

/-- Propagation of finite-cut fidelity. The initial error is measured
at the actual launch x and the maximum travel length is 2a. -/
theorem loss_from (hc : c ≠ 0) (hC : 0 ≤ C) (hh : 0 < h)
    (hf : Controlled s c a C h ψ) (hn : Budget h n)
    (hu : ∀ t : ℝ, ‖ψ t‖ = 1) (hi : siteFreq i ≤ 4 * (n:ℝ)^5)
    (hv : ∀ t, |t| ≤ a → ‖disk (gain s c i) x t‖ ≤ r) (hr : r < 1)
    (hx : |x| ≤ a) (ht : |t| ≤ a) :
    ‖overlap (n+1) (disk (gain s c i) x t) (unitEntry i (ψ t).val) - 1‖ ≤
      lossBound (2*a) C (velocityBound s c a) r n / 4 +
        ‖unitEntry i (ψ x).val 0 0 - 1‖ := by
  let V := fun (j l : ℕ) (b : ℝ) => unitEntry i (ψ b).val j l
  have ho := overlap_from (R:=V) (disk_motion_at (gain_ne hc s i) x) (disk_self _ x)
    (Nat.succ_le_succ (Nat.zero_le n)) hr hv (fun _ ha => B_upper s c hi ha)
    (fun l m b _ => unitEntry_bound i (x:=(ψ b).val) (hu b).le l m)
    (control_entries hC hh hf hn hi) hx ht
  rw [Nat.cast_succ,Nat.succ_sub_one] at ho
  refine (norm_sub_le_norm_sub_add_norm_sub _ (unitEntry i (ψ x).val 0 0) _).trans
    (add_le_add (ho.trans_eq ?_) le_rfl)
  unfold lossBound
  ring

theorem residual_from (hc : c ≠ 0) (hC : 0 ≤ C) (hh : 0 < h)
    (hf : Controlled s c a C h ψ) (hn : Budget h n)
    (hu : ∀ t : ℝ, ‖ψ t‖ = 1) (hi : siteFreq i ≤ 4 * (n:ℝ)^5)
    (hv : ∀ t, |t| ≤ a → ‖disk (gain s c i) x t‖ ≤ r) (hr : r < 1)
    (hx : |x| ≤ a) (ht : |t| ≤ a) :
    ‖down i n (ψ t) - disk (gain s c i) x t • ψ t‖^2 ≤
      lossBound (2*a) C (velocityBound s c a) r n +
        4 * ‖unitEntry i (ψ x).val 0 0 - 1‖ := by
  refine (fidelity_residual_sq i n (hu t) ((hv t ht).trans hr.le)).trans ?_
  exact (mul_le_mul_of_nonneg_left (loss_from hc hC hh hf hn hu hi hv hr hx ht)
    (by norm_num : (0:ℝ) ≤ 4)).trans_eq (by ring)

/-- Uniform even when the launched vector depends on the endpoints or the
resolution. Only the selected pair must be initially empty. -/
theorem rapid_capped (w : Window u a) (ρ : TorusQuantum.Width) (N p : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ h : ℝ, 0 < h → h ≤ ((allowance s)⁻¹)^2 → Budget h n →
      ∀ β : ScaleTT.Frame, Matched s β →
      ∀ y : Hilbert, ‖y‖ = 1 → (∀ j, ModeBound y.val j (N:ℝ)) →
      ∀ i : Site, unitEntry i y.val 0 0 = 1 → siteFreq i ≤ 4 * (n:ℝ)^5 →
      ∀ x t : ℝ, |x| ≤ a → |t| ≤ a →
        ‖down i n (travel β ρ w h x y t) -
          disk (gain s c i) x t • travel β ρ w h x y t‖ ≤ 1 / (n:ℝ)^p := by
  obtain ⟨C,hC,hf⟩ := control_capped w ρ N
  obtain ⟨r,hr,hr',hr''⟩ := site_radius s a u.branch
  filter_upwards [loss_small (2*a) C (velocityBound s c a) hr hr' p]
    with n hn h hh hs he β hm y hu hb i hi hi' x t hx ht
  have hz := residual_from u.branch hC hh (hf β hm h hh hs y hu hb x hx) he
    (fun b => travel_unit β ρ w h x b hu) hi' (fun b h => hr'' i x b hx h) hr' hx ht
  rw [travel_self,hi,sub_self,norm_zero,mul_zero,add_zero] at hz
  exact le_of_sq_le_sq (hz.trans hn) (by positivity)

/-- The initial vector can be any fixed finite-particle state. -/
theorem rapid_from (w : Window u a) (ρ : TorusQuantum.Width)
    (hy : y ∈ particles) (hu : ‖y‖ = 1) (hq : Quiet D y) (p : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ h : ℝ, 0 < h → h ≤ ((allowance s)⁻¹)^2 → Budget h n →
      ∀ β : ScaleTT.Frame, Matched s β →
      ∀ i : Site, D < siteFreq i → siteFreq i ≤ 4 * (n:ℝ)^5 →
      ∀ x t : ℝ, |x| ≤ a → |t| ≤ a →
        ‖down i n (travel β ρ w h x y t) -
          disk (gain s c i) x t • travel β ρ w h x y t‖ ≤ 1 / (n:ℝ)^p := by
  obtain ⟨N,hN⟩ := finite_mode_cap hy
  filter_upwards [rapid_capped w ρ N p] with n hn h hh hs he β hm i hi
  exact hn h hh hs he β hm y hu hN i (hq i hi)

/-- One fixed physical vacuum for all parameters and every pair. -/
theorem rapid_vacuum (w : Window u a) (ρ : TorusQuantum.Width) (p : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ h : ℝ, 0 < h → h ≤ ((allowance s)⁻¹)^2 → Budget h n →
      ∀ β : ScaleTT.Frame, Matched s β →
      ∀ i : Site, siteFreq i ≤ 4 * (n:ℝ)^5 →
      ∀ x t : ℝ, |x| ≤ a → |t| ≤ a →
        ‖down i n (travel β ρ w h x vacuum t) -
          disk (gain s c i) x t • travel β ρ w h x vacuum t‖ ≤ 1 / (n:ℝ)^p := by
  have hv := Edge.prepared_vacuum (fun _ => 1) 0
  filter_upwards [rapid_capped w ρ 0 p] with n hn h hh hs he β hm i
  exact hn h hh hs he β hm vacuum vacuum_unit hv.bound i (vacuum_quiet i (siteFreq_pos i))

#print axioms disk_motion_at
#print axioms loss_from
#print axioms residual_from
#print axioms rapid_capped
#print axioms rapid_from
#print axioms rapid_vacuum

end ADM.Quantum.Osgood.Pair.Survey
