import TorusGravitonReadout

/-! # A single measurement of elapsed scale on every fixed unit input -/
noncomputable section
namespace ADM.Quantum.Osgood.Pair
open Filter Set
open LatticeCharge (Site idx)
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open AntiWick (Fock)
open AntiWick.Infinite (AllMode neutral embed law vacuum)
open AntiWick.Infinite.Packet (Labels)
open TorusAtlas (Atlas Coord cutoff weaken)
open TorusAtlas.Clip (Window data data_mem domain compactSet mem_compactSet cutoff_mem rawQ rawP)
open TorusQuantum (Mode)
open Real (exp)
variable {s c a r t J m : ℝ} {u : Atlas s c} {w : Window u a}
  {β : ScaleTT.Frame} {ρ : TorusQuantum.Width} {S : Finset Site} {e : ChartState → ℝ}
open Fluct (Family)
open AntiWick.Infinite (Space)
variable {k T : ℝ} {i : Site} {R : Family}

open AntiWick.Infinite (End)
open Sample (ev ev_eq ev_real Hilbert)
variable {N : ℕ} {x : Hilbert} {y ε : ℝ}

open AntiWick.Infinite (vacuum_unit)
variable {n l : ℕ} {h C D : ℝ} {ψ : ℝ → Hilbert}

open TorusAtlas.Clip.Boundary (particles)
variable {h₀ : ℝ} {X : ℝ → ℝ → Hilbert}

open TorusAtlas.Clip.Boundary (particles_dense)
variable {y₀ : Hilbert} {A₀ : End} {z : ℂ}

theorem nearby (hx : ‖x‖ = 1) (he : 0 < ε) :
    ∃ y : Hilbert, y ∈ particles ∧ ‖y‖ = 1 ∧ ‖x-y‖ < ε := by
  obtain ⟨y,hy,ht⟩ := Metric.mem_closure_iff.mp (particles_dense x)
    (min (ε/2) 1) (by positivity)
  rw [dist_eq_norm,lt_min_iff] at ht
  have hn : y ≠ 0 := by
    rintro rfl
    simpa [hx] using ht.2
  have hp := norm_pos_iff.mpr hn
  let y' := ((↑‖y‖:ℂ)⁻¹) • y
  have hu : ‖y'‖ = 1 := by
    unfold y'
    rw [norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp,
      inv_mul_cancel₀ hp.ne']
  have hyy : (↑‖y‖:ℂ) • y' = y := by
    exact smul_inv_smul₀ (Complex.ofReal_ne_zero.mpr hp.ne') y
  have hgap : ‖y-y'‖ ≤ ‖x-y‖ := by
    have h : y-y' = ((↑(‖y‖-1):ℂ)) • y' := by
      rw [Complex.ofReal_sub,Complex.ofReal_one,sub_smul,hyy,one_smul]
    rw [h,norm_smul,hu,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_sub_comm,← hx]
    exact abs_norm_sub_norm_le _ _
  exact ⟨y',particles.smul_mem _ hy,hu,(norm_sub_le_norm_sub_add_norm_sub x y y').trans_lt
    (by linarith only [hgap,ht.1])⟩

theorem run_diff (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (w : Window u a)
    (x y : Hilbert) (h t : ℝ) : ‖run β ρ w x h t - run β ρ w y h t‖ = ‖x-y‖ := by
  rw [run,run,← map_sub,LinearIsometryEquiv.norm_map]

theorem strong (w : Window u a) (ρ : TorusQuantum.Width)
    (hu : ‖x‖ = 1) (hε : 0 < ε) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ β : ScaleTT.Frame, Matched s β → ∀ t : ℝ, |t| ≤ a →
      ‖timeMeter h (run β ρ w x h t) -
        (Sample.signal t:ℂ) • run β ρ w x h t‖ < ε := by
  obtain ⟨y,hy,hyu,hd⟩ := nearby hu (show 0 < ε/4 by positivity)
  filter_upwards [finite_accurate w ρ hy hyu (show 0 < ε/2 by positivity)]
    with h hh β hm t ht
  have hs : |Sample.signal t| ≤ 1 := by
    refine (signal_size ht).trans ?_
    rw [Real.tanh_eq_sinh_div_cosh,div_le_one (Real.cosh_pos a)]
    exact (Real.sinh_lt_cosh a).le
  let X := run β ρ w x h t
  let Y := run β ρ w y h t
  let d := (Sample.signal t:ℂ)
  have h1 : ‖timeMeter h X-timeMeter h Y‖ < ε/4 := by
    rw [← map_sub]
    exact ((timeMeter h).le_of_opNorm_le (reader_norm _) _).trans_lt
      (by rw [one_mul]; exact (run_diff β ρ w x y h t).trans_lt hd)
  have h2 : ‖d • Y - d • X‖ < ε/4 := by
    rw [norm_sub_rev,← smul_sub,norm_smul,Complex.norm_real,Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) hs).trans_lt
      ((run_diff β ρ w x y h t).trans_lt hd)
  have h3 : ‖timeMeter h Y - d • Y‖ < ε/2 := (hh β hm t ht).1
  refine (norm_sub_le_norm_sub_add_norm_sub _ (timeMeter h Y) _).trans_lt ?_
  refine lt_of_le_of_lt (add_le_add le_rfl
    (norm_sub_le_norm_sub_add_norm_sub _ (d • Y) _)) ?_
  change ‖timeMeter h X-timeMeter h Y‖ + (‖timeMeter h Y-d • Y‖+‖d • Y-d • X‖) < ε
  linarith only [h1,h2,h3]

theorem single_clock (w : Window u a) (ρ : TorusQuantum.Width) (hm : Matched s β)
    (hu : ‖x‖ = 1) : Sample.Reads a timeMeter (run β ρ w x) := by
  refine Sample.clock w.pos.le _ _ (fun _ _ => reader_sa _) (fun _ _ => reader_norm _)
    (fun h _ t _ => (run_norm β ρ w x h t).trans hu) ?_
  intro ε hε
  filter_upwards [strong w ρ hu hε] with h hh
  exact hh β hm

#print axioms nearby
#print axioms run_diff
#print axioms strong
#print axioms single_clock

end ADM.Quantum.Osgood.Pair
