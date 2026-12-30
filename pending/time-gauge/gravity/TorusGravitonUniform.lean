import TorusGravitonUniformSymbol

/-! # Uniform residual of the interacting vacuum hierarchy -/
noncomputable section
namespace ADM.Quantum.Osgood.Pair
open Filter Set
open scoped Topology
open LatticeCharge (Site)
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window)
open AntiWick.Infinite (vacuum vacuum_unit)
open Fluct (rise slotStep slotStep_sq)
open Real (exp)
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

variable {s c a : ℝ} {u : Atlas s c} {β : ScaleTT.Frame} {L n m : ℕ}

theorem uniform_rise_sq (hn : n < L) (k : ℕ) :
    rise n k ^ 2 ≤ (k.factorial:ℝ) * (L:ℝ)^k := by
  have hn' : (n:ℝ) + 1 ≤ L := by exact_mod_cast Nat.succ_le_of_lt hn
  have hL : 1 ≤ (L:ℝ) := by linarith [Nat.cast_nonneg (α:=ℝ) n]
  induction k with
  | zero => simp [rise]
  | succ k ih =>
    have hs : slotStep (n+k) ^ 2 ≤ ((k:ℝ)+1) * L := by
      rw [sq,slotStep_sq,Nat.cast_add]
      linarith only [hn',mul_le_mul_of_nonneg_left hL (Nat.cast_nonneg (α:=ℝ) k)]
    rw [rise,mul_pow]
    refine (mul_le_mul ih hs (sq_nonneg _) (by positivity)).trans_eq ?_
    rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,pow_succ]
    ring

theorem uniform_unitCost (hn : n < L) (hm : m < L) :
    unitCost n m ≤ 22 * (L:ℝ)^2 := by
  have hL : 1 ≤ (L:ℝ) := by exact_mod_cast Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le n) hn)
  have h (j : ℕ) (hj : j < L) : rise j 4 ≤ 5 * (L:ℝ)^2 := by
    apply le_of_sq_le_sq _ (by positivity)
    refine (uniform_rise_sq hj 4).trans ?_
    norm_num [Nat.factorial]
    nlinarith only [show 0 ≤ (L:ℝ)^4 by positivity]
  unfold unitCost
  linarith only [h n hn,h m hm,one_le_pow₀ hL (n:=2)]

/-- A bound on the total meter energy controls the full table, even
when the input also contains other excitations. -/
def Controlled (s c a C h : ℝ) (ψ : ℝ → ↥AntiWick.Infinite.neutral) : Prop :=
  ∀ i : Site, ∀ L n m : ℕ, n < L → m < L → ∀ t : ℝ, |t| ≤ a →
    ∃ z : ℂ, HasDerivAt (fun r => unitEntry i (ψ r).val n m) z t ∧
      ‖z - rhs (gain s c i) t (unitEntry i (ψ t).val) n m‖ ≤
        C * exp (2 * siteFreq i) * (L:ℝ)^2 * h^((1:ℝ)/16)

/-- The coefficient is uniform even for an input chosen as a function of h
and of the launch epoch. Only the bound on its transported energy is needed. -/
theorem control_energy (w : Window u a) (ρ : TorusQuantum.Width) :
    ∃ C ≥ (0:ℝ), ∀ D ≥ (0:ℝ), ∀ x : ↥AntiWick.Infinite.neutral, ‖x‖ = 1 →
      ∀ β : ScaleTT.Frame, Matched s β → ∀ h : ℝ, 0 < h → h ≤ ((allowance s)⁻¹)^2 →
      (∀ t : ℝ, |t| ≤ a → Noise.loadEnergy (atPlanck β h) ρ w x t ≤
        D * (atPlanck β h).hbar ^ ((9:ℝ)/10)) →
      Controlled s c a (C * (D+2)) h (fun t => clockU (atPlanck β h) ρ w t x) := by
  obtain ⟨C,hC,hc⟩ := uniform_cost w
  refine ⟨22 * C,by positivity,?_⟩
  intro D hD x hx0 β hm h hh hsmall he i L n m hn hm' t ht
  let b := atPlanck β h
  have hbar : b.hbar = h := by
    unfold b
    rw [atPlanck_pos β hh,AntiWick.Infinite.Packet.Chart.quantum_hbar]
  have ha := allowance_positive s
  have hs : b.unit ≤ (allowance s)⁻¹ := le_of_sq_le_sq (hbar.le.trans hsmall) (by positivity)
  have hu : b.unit ≤ 1 := hs.trans (inv_le_one_of_one_le₀ (one_allowance s))
  have hE := he t ht
  have hp : 0 ≤ C * exp (2 * siteFreq i) := by positivity
  obtain ⟨z,hz,hr⟩ := unitEntry_deriv_bound (i:=i) (k:=gain s c i)
    (F:=(clockK b ρ w t).toProbe) (C:=cost (C * exp (2 * siteFreq i)) b ρ w i t)
    b.hbar_pos (fockPath_deriv b ρ w hx0.le t) (cost_pos hp)
    (by intros; simp only [cost,Noise.times,normalized,spectator_left])
    (by intros; simp only [cost,Noise.times,normalized,spectator_right])
    (hc ρ i b (at_matched hm h) hu t ht) n m
  have hx : ‖fockPath b ρ w x t‖ ≤ 1 := by
    change ‖clockU b ρ w t x‖ ≤ 1
    rw [LinearIsometryEquiv.norm_map,hx0]
  have hprice := price_bound (β:=b) (ρ:=ρ) (w:=w) (t:=t) (D:=D) i hp hx hE
  refine ⟨z,hz,hr.trans ?_⟩
  refine (mul_le_mul_of_nonneg_left ((le_abs_self _).trans hprice) (unitCost_nonneg n m)).trans ?_
  rw [hbar]
  exact (mul_le_mul_of_nonneg_right (uniform_unitCost hn hm') (by positivity)).trans_eq (by ring)

#print axioms control_energy

theorem control_on (w : Window u a) (ρ : TorusQuantum.Width)
    {x : ↥AntiWick.Infinite.neutral} (hx0 : ‖x‖ = 1) {D : ℝ} (hD : 0 ≤ D)
    (he : ∀ β : ScaleTT.Frame, Matched s β → β.unit * allowance s ≤ 1 →
      ∀ t : ℝ, |t| ≤ a → Noise.loadEnergy β ρ w x t ≤ D * β.hbar ^ ((9:ℝ)/10)) :
    ∃ C ≥ (0:ℝ), ∀ β : ScaleTT.Frame, Matched s β → ∀ h : ℝ,
      0 < h → h ≤ ((allowance s)⁻¹)^2 →
      Controlled s c a C h (fun t => clockU (atPlanck β h) ρ w t x) := by
  obtain ⟨C,hC,hc⟩ := control_energy w ρ
  refine ⟨C * (D+2),by positivity,?_⟩
  intro β hm h hh hsmall
  refine hc D hD x hx0 β hm h hh hsmall (he _ (at_matched hm h) ?_)
  have ha := allowance_positive s
  have hbar : (atPlanck β h).hbar = h := by
    rw [atPlanck_pos β hh,AntiWick.Infinite.Packet.Chart.quantum_hbar]
  rw [← le_div_iff₀ ha,one_div]
  exact le_of_sq_le_sq (hbar.le.trans hsmall) (by positivity)

/-- The threshold depends only on the initial clock coordinate. Both the
constant and the threshold are uniform in the matched frame, the site,
the occupation cutoff and the time throughout the window. -/
theorem uniform_residual_on (w : Window u a) (ρ : TorusQuantum.Width) :
    ∃ C ≥ (0:ℝ), ∀ β : ScaleTT.Frame, Matched s β → ∀ h : ℝ,
      0 < h → h ≤ ((allowance s)⁻¹)^2 → ∀ i : Site, ∀ L n m : ℕ, n < L → m < L →
      ∀ t, |t| ≤ a → ∃ z : ℂ, HasDerivAt (vacuumEntries i (atPlanck β) ρ w h n m) z t ∧
        ‖z - rhs (gain s c i) t (fun j l => vacuumEntries i (atPlanck β) ρ w h j l t) n m‖ ≤
          C * exp (2 * siteFreq i) * (L:ℝ)^2 * h^((1:ℝ)/16) := by
  obtain ⟨D,hD,he⟩ := uniform_energy_small w ρ
  exact control_on w ρ vacuum_unit hD he

#print axioms control_on

/-- The fixed frequency exponent and quadratic occupation bound in limit form. -/
theorem uniform_residual_sq (w : Window u a) (ρ : TorusQuantum.Width) (hm : Matched s β) :
    ∃ C ≥ (0:ℝ), ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ i : Site, ∀ L n m : ℕ, n < L → m < L →
      ∀ t, |t| ≤ a → ∃ z : ℂ, HasDerivAt (vacuumEntries i (atPlanck β) ρ w h n m) z t ∧
        ‖z - rhs (gain s c i) t (fun j l => vacuumEntries i (atPlanck β) ρ w h j l t) n m‖ ≤
          C * exp (2 * siteFreq i) * (L:ℝ)^2 * h^((1:ℝ)/16) := by
  obtain ⟨C,hC,h⟩ := uniform_residual_on w ρ
  refine ⟨C,hC,?_⟩
  filter_upwards [Ioc_mem_nhdsGT (pow_pos (inv_pos.mpr (allowance_positive s)) 2)] with r hr
  exact h β hm r hr.1 hr.2

/-- A coarser bound with a single constant in the prefactor and exponent. -/
theorem uniform_residual (w : Window u a) (ρ : TorusQuantum.Width) (hm : Matched s β) :
    ∃ C ≥ (0:ℝ), ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ i : Site, ∀ L n m : ℕ, n < L → m < L →
      ∀ t, |t| ≤ a → ∃ z : ℂ, HasDerivAt (vacuumEntries i (atPlanck β) ρ w h n m) z t ∧
        ‖z - rhs (gain s c i) t (fun j l => vacuumEntries i (atPlanck β) ρ w h j l t) n m‖ ≤
          C * exp (C * siteFreq i) * (L:ℝ)^8 * h^((1:ℝ)/16) := by
  obtain ⟨C,hC,h⟩ := uniform_residual_sq w ρ hm
  refine ⟨C+2,by positivity,?_⟩
  filter_upwards [h,self_mem_nhdsWithin] with r hr hr' i L n m hn hm' t ht
  obtain ⟨z,hz,he⟩ := hr i L n m hn hm' t ht
  refine ⟨z,hz,he.trans ?_⟩
  have hL : 1 ≤ (L:ℝ) := by exact_mod_cast Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le n) hn)
  have hk := siteFreq_pos i
  have hpos : 0 < r := hr'
  gcongr <;> linarith

#print axioms uniform_rise_sq
#print axioms uniform_unitCost
#print axioms uniform_residual_on
#print axioms uniform_residual_sq
#print axioms uniform_residual

end ADM.Quantum.Osgood.Pair
