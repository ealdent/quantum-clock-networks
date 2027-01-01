import ModularTime.AreaEarlySingleMode

/-! Sharp budget-growth criterion for the universal energy coefficient.
The quantifier allows an arbitrary change of the marginals with the area. -/
noncomputable section
namespace ModularTime.Gowdy.Early
open Real Set Filter Topology Cov
set_option maxHeartbeats 1050000

def admissible (E t : ℝ) (V : Family) :=
  (∀ n, (V n).phys) ∧ Summable (fee t V) ∧ (∑' n, fee t V n) ≤ E

def universal (E : ℝ → ℝ) :=
  ∀ V : ℝ → Family, (∀ᶠ t in 𝓝[>] 0, admissible (E t) t (V t)) →
    Tendsto (fun t => scaledEnergy t (V t)) (𝓝[>] 0) (𝓝 continuum)

theorem first_admissible {t E : ℝ} (ht : 0 < t) (hE : 0 ≤ E) :
    admissible E t (firstSubstitution t E) := by
  obtain ⟨hv,h⟩ := first_physical ht hE
  exact ⟨fun n => (hv n).phys,h.summable,h.tsum_eq.le⟩

theorem universal_iff {E : ℝ → ℝ} (he : ∀ᶠ t in 𝓝[>] 0, 0 ≤ E t) :
    universal E ↔ Tendsto (fun t => t*(log t)^2*E t) (𝓝[>] 0) (𝓝 0) := by
  have hp : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  have hl : ∀ᶠ t : ℝ in 𝓝[>] 0, log t ≠ 0 := by
    filter_upwards [hp,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds zero_lt_one)] with t ht hu
    exact (log_neg ht hu).ne
  constructor
  · intro hu
    have ha := hu (fun t => firstSubstitution t (E t))
      ((hp.and he).mono fun _ ht => first_admissible ht.1 ht.2)
    have hb := ha.sub discrete_limit
    rw [sub_self] at hb
    have hd : Tendsto (fun t => surface t*E t) (𝓝[>] 0) (𝓝 0) := by
      apply squeeze_zero' _ _ hb
      · filter_upwards [hp,he] with t ht hE
        exact mul_nonneg (mul_nonneg ht.le (density_nonneg ht)) hE
      exact (hp.and he).mono fun _ ht => first_energy ht.1 ht.2
    have hr := hd.div density_low (by positivity)
    rw [zero_div] at hr
    apply hr.congr'
    filter_upwards [hp,hl] with t ht hlog
    have hn : 0 < density t := mul_pos (by have := rate_pos 1 t;positivity) (ground_gap_pos ht)
    rw [Pi.div_apply,surface]
    field_simp
  intro h V hv
  apply uniform_limit V E (hv.mono fun _ hx => hx.1) (hv.mono fun _ hx => hx.2.1)
    (hv.mono fun _ hx => hx.2.2)
  have hu := allowance_leading.mul h
  rw [mul_zero] at hu
  apply hu.congr'
  filter_upwards [hp,hl] with t ht hlog
  field_simp

end ModularTime.Gowdy.Early
