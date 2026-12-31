import SliceWeylBareCube
import TorusGravitonEdgeEnergy

/-! # Nonlinear transport with a growing launch number budget -/
noncomputable section
namespace ADM.Slice.Tidal.Fock.Bare
open Set Filter ADM.Quantum
open ADM.Quantum.TorusAtlas (Atlas)
open ADM.Quantum.TorusAtlas.Clip (Window)
open ADM.Quantum.LatticeCharge (Site)
open ADM.Quantum.Osgood (siteFreq siteFreq_pos clockU atPlanck)
open ADM.Quantum.Osgood.Pair
open ADM.Quantum.Osgood.Pair.Sample (Hilbert)
open ADM.Quantum.Osgood.Pair.Escape (few bounded project project_le project_apply
  project_inner project_idem project_mono mass_sum source source_mass sparse_test)
open ADM.Quantum.AntiWick.Infinite (AllMode AllOcc)
open ADM.Quantum.AntiWick.Infinite.Occupation (ParticleCap ModeBound TotalBound)
open scoped Topology InnerProductSpace ComplexConjugate Classical
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3200
variable {x y : Hilbert} {s c a h t δ ε B M b r : ℝ} {u : Atlas s c}
  {β : ScaleTT.Frame} {n N L R : ℕ} {i : Site} {S : Finset Site}

/-- The constants do not depend on the launch support. We may use the
same control even when the mean number is as large as the block size. -/
theorem control (w : Window u a) (ρ : TorusQuantum.Width) :
    ∃ C D : ℝ, 0 ≤ C ∧ 0 ≤ D ∧
    ∀ β : ScaleTT.Frame, Matched s β → ∀ h : ℝ, 0 < h → h ≤ ((allowance s)⁻¹)^2 →
    ∀ n : ℕ, ∀ x : Hilbert, ‖x‖ = 1 → (∀ i, ModeBound x.val i ((n:ℝ)^15)) →
      Controlled s c a (C * (D * ((n:ℝ)^15 + 1) + 2)) h (run β ρ w x h) := by
  obtain ⟨C,hC,hc⟩ := control_energy w ρ
  obtain ⟨D,hD,he⟩ := Edge.energy_from w ρ
  have hD₀ := zero_le_one.trans hD
  refine ⟨C,D,hC,hD₀,?_⟩
  intro β hm h hh hs n x hu hb
  let q := atPlanck β h
  have hq : q.hbar ^ ((9:ℝ)/10) = q.unit ^ ((9:ℝ)/5) := by
    rw [ScaleTT.Frame.hbar,← Real.rpow_natCast_mul q.positive.le]
    norm_num
  have hz : clockU q ρ w 0 x = x := run_zero β ρ w x h
  have hE := he q (at_matched hm h) (n^15) x hu 0 (by simpa using w.pos.le)
    (fun i => by rw [hz,Nat.cast_pow]; exact hb i)
  refine hc (D*((n:ℝ)^15+1)) (by positivity) x hu β hm h hh hs ?_
  intro t ht
  have hv := hE t ht
  rw [Nat.cast_pow,← hq] at hv
  exact hv

private theorem total_loss (a C D M : ℝ) (hr : 0 ≤ r) (hr' : r < 1) :
    Tendsto (fun n : ℕ => (n:ℝ)^15 * lossBound a (C*(D*((n:ℝ)^15 + 1)+2)) M r n)
      atTop (𝓝 0) := by
  have h := (loss_rapid a (C*(D+2)) M hr hr' 15).add
    (loss_rapid a (C*D) 0 hr hr' 30)
  rw [zero_add] at h
  refine h.congr' (Eventually.of_forall fun n => ?_)
  dsimp only [lossBound]
  ring

def debt (n : ℕ) (s c t : ℝ) (x : Hilbert) : ℝ :=
  ∑ i ∈ cube n, ‖down i n x - v (gain s c i) t • x‖^2

/-- The entire error over the block, including existing excitations.
The same inequality is valid for arbitrary entangled initial data. -/
theorem transported (w : Window u a) (ρ : TorusQuantum.Width) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ β : ScaleTT.Frame, Matched s β →
      ∀ x : Hilbert, ‖x‖ = 1 → (∀ i, ModeBound x.val i ((level h:ℝ)^15)) →
      ∀ t : ℝ, |t| ≤ a →
        debt (level h) s c t (run β ρ w x h t) ≤
          1/2 + 4 * ∑ i ∈ cube (level h), ‖unitEntry i x.val 0 0 - 1‖ := by
  obtain ⟨C,D,hC,hD,hc⟩ := control w ρ
  obtain ⟨r,hr,hr',hu⟩ := uniform_radius s u.branch w.pos.le
  have hl := total_loss a C D (velocityBound s c a) hr hr'
  filter_upwards [Ioc_mem_nhdsGT (pow_pos (inv_pos.mpr (allowance_positive s)) 2),
    level_price,(hl.comp level_limit).eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))]
    with h hs hb hsmall β hm x hx hi t ht
  let n := level h
  let price := lossBound a (C*(D*((n:ℝ)^15+1)+2)) (velocityBound s c a) r n
  have hp : (n:ℝ)^15 * price ≤ 1/2 := le_of_lt hsmall
  have hg := hc β hm h hs.1 hs.2 n x hx hi
  have he (i : Site) (hi : i ∈ cube n) :
      ‖down i n (run β ρ w x h t) - v (gain s c i) t • run β ρ w x h t‖^2 ≤
        price + 4 * ‖unitEntry i x.val 0 0 - 1‖ := by
    have hi' := hg.residual u.branch (by positivity) hs.1 hb
      (fun t => (run_norm β ρ w x h t).trans hx) (cube_freq hi).2 (hu i) hr' ht
    rw [run_zero] at hi'
    exact hi'
  refine (Finset.sum_le_sum he).trans ?_
  rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,cube_card,
    Nat.cast_pow,← Finset.mul_sum]
  exact add_le_add hp le_rfl

#print axioms control
#print axioms transported
end ADM.Slice.Tidal.Fock.Bare
