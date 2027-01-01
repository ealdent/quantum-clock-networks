import TorusQuadraticSingularShift

/-! The signed high-frequency lowering limit is an exact scalar on the
entire neutral space, uniformly on the clock window for each input. -/
noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Singular
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate Classical
open LatticeCharge (Site)
open AntiWick.Infinite (AllMode AllOcc End neutral vacuum Space)
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window)
open Pair (left right restricted restricted_apply E_coord seated seated_cover down down_norm
  unitEntry state unit gain v Matched)
open Pair.Escape (project project_apply project_inner project_idem project_le project_distance
  mass_sum high high_injective high_bound floor_pos wave_floor approximate)
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 950000

variable {i j : Site} {N M n m : ℕ} {x : ↥neutral} {z : ℂ} {μ : AllOcc}
  {s c a h t δ ε b : ℝ} {u : Atlas s c} {w : Window u a}
  {β : ScaleTT.Frame} {ρ : TorusQuantum.Width} {S A : Finset Site}


open Pair.Sample (signal signal_anti)

theorem probe_defect (w : Window u a) (hn : 0 < n) (ht : |t| ≤ a) :
    ‖transport s c {high n} 0 t (probe n) vacuum - (signal t:ℂ) • vacuum‖ ≤
      ‖v (gain s c (high n)) t‖^(n+1) + (2 / |Pair.scale s c|) / n := by
  refine (norm_sub_le_norm_sub_add_norm_sub _ (v (gain s c (high n)) t • vacuum) _).trans ?_
  refine add_le_add (down_defect w (high n) n ht) ?_
  rw [← sub_smul,norm_smul,AntiWick.Infinite.vacuum_unit,mul_one]
  exact Pair.at_high_freq u.branch s hn (high_bound n) t

theorem probe_vacuum (w : Window u a) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ t, |t| ≤ a →
      ‖transport s c {high n} 0 t (probe n) vacuum - (signal t:ℂ) • vacuum‖ < ε := by
  obtain ⟨r,hr,hr',htight⟩ := Pair.tight u.branch s w.pos.le
  have hd : Tendsto (fun n : ℕ => (2 / |Pair.scale s c|) / (n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hh := tendsto_pow_atTop_nhds_zero_of_lt_one hr hr'
  filter_upwards [eventually_gt_atTop 0,htight,
    hd.eventually (gt_mem_nhds (half_pos he)),hh.eventually (gt_mem_nhds (half_pos he))]
    with n hn ht₀ hn' hpow t ht
  refine (probe_defect w hn ht).trans_lt ((add_lt_add ?_ hn').trans_eq (add_halves _))
  exact (pow_le_pow_left₀ (norm_nonneg _) (ht₀ _ (high_bound n) t ht) _).trans_lt
    ((pow_le_pow_of_le_one hr hr'.le (Nat.le_succ n)).trans_lt hpow)

private theorem small_half (P : End) (hp : ‖P‖ ≤ 1) (z : ℂ) (hz : ‖z‖ ≤ 1) :
    ‖(2:ℂ)⁻¹ • (P - z • (1:End))‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
  rw [ContinuousLinearMap.smul_apply,ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.smul_apply,ContinuousLinearMap.one_apply,
    norm_smul,norm_inv,Complex.norm_ofNat,one_mul,inv_mul_le_iff₀ (by norm_num : (0:ℝ)<2)]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul,two_mul]
  exact add_le_add ((P.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) hp))
    (mul_le_of_le_one_left (norm_nonneg _) hz)

theorem probe_uniform (w : Window u a) (x : ↥neutral) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ t, |t| ≤ a →
      ‖transport s c {high n} 0 t (probe n) x - (signal t:ℂ) • x‖ < ε := by
  obtain ⟨η,hη,hx⟩ := high_vacates.transfer x (half_pos he)
  filter_upwards [hx,probe_vacuum w hη] with n hn hv t ht
  let P := transport s c {high n} 0 t (probe n)
  have hp : Supported {high n} P :=
    transport_supported w (by simpa using w.pos.le) ht (probe_local n).1
  have hb : ‖P‖ ≤ 1 := (transport_norm ..).trans_le (probe_bound n)
  have hs : ‖(signal t:ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real,Real.norm_eq_abs]
    refine (Pair.signal_size ht).trans ?_
    rw [Real.tanh_eq_sinh_div_cosh,div_le_one (Real.cosh_pos _)]
    exact (Real.sinh_lt_cosh _).le
  have hstep := hn _ ((shifted_supported hp (signal t:ℂ)).scale (2:ℂ)⁻¹)
    (small_half P hb _ hs)
  simp only [ContinuousLinearMap.smul_apply,ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.one_apply,norm_smul,norm_inv,Complex.norm_ofNat] at hstep
  have hv' : ‖P vacuum - (signal t:ℂ) • vacuum‖ < η := hv t ht
  have hout := hstep (by linarith only [hv',hη])
  change ‖P x - (signal t:ℂ) • x‖ < ε
  linarith only [hout]

theorem probe_strong (w : Window u a) (ht : |t| ≤ a) (x : ↥neutral) :
    Tendsto (fun n => transport s c {high n} 0 t (probe n) x)
      atTop (𝓝 ((signal t:ℂ) • x)) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  filter_upwards [probe_uniform w x he] with n hn
  rw [dist_eq_norm]
  exact hn t ht

theorem evolved_probe (w : Window u a) (ρ : TorusQuantum.Width) (x : ↥neutral)
    (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ β : ScaleTT.Frame, Matched s β →
      ∀ t, |t| ≤ a →
        ‖probe n (clockU (atPlanck β h) ρ w t x) -
          (signal t:ℂ) • clockU (atPlanck β h) ρ w t x‖ < ε := by
  filter_upwards [probe_uniform w x (half_pos he)] with n hn
  filter_upwards [local_limit ρ w (probe_local n).1 (K:={x}) isCompact_singleton
    (half_pos he)] with h hh β hm t ht
  have h₁ := hh β hm x rfl t ht
  have h₂ := (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans_lt
    ((add_lt_add h₁ (hn t ht)).trans_eq (add_halves _))
  let V := clockU (atPlanck β h) ρ w t
  rw [← V.symm.norm_map,map_sub,map_smul,V.symm_apply_apply]
  exact h₂

#print axioms probe_defect
#print axioms probe_vacuum
#print axioms probe_uniform
#print axioms probe_strong
#print axioms evolved_probe
end ADM.Quantum.Osgood.Quadratic.Singular
