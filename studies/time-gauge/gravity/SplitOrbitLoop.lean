import SplitOrbitLoopTransport

/-! # The flat lapse pair and a quantitative obstruction for its boost -/
noncomputable section
namespace ADM.Split.Finite.GNS.Orbit.Loop
open MeasureTheory Filter
open scoped Topology ENNReal InnerProductSpace Asymptotics
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 4200
set_option maxHeartbeats 1050000
set_option maxRecDepth 3000

/-- Conventional ordering is obtained by using the inverse pulses as inputs. -/
theorem inverse_word (A B : Pulse) (v : H) :
    loop A.symm B.symm v = A (B (A.symm (B.symm v))) := rfl

theorem local_clock_floor {A B : ℝ → Pulse} (f g : TorusSpace.R) {v : H}
    (hU : profileMiss A B v =o[𝓝[≠] 0] (fun ε : ℝ => ε^2))
    {t : ℝ} (ht : 0 < t) {c : ℝ} (hc : c < dist (profile (U t v)) (profile v) / t) :
    ∀ᶠ ε : ℝ in 𝓝[≠] 0, c < localGap A B f g v ε / ε^2 := by
  obtain ⟨d, hd, hd'⟩ := exists_between hc
  filter_upwards [local_floor A B f g v ht hd',
    hU.tendsto_div_nhds_zero.eventually (gt_mem_nhds (sub_pos.mpr hd))] with ε he hh
  rw [add_div] at he
  linarith only [he, hh]

/-- This is precisely the field defining the boost in the orbit action. -/
theorem flat_bracket :
    SplitADM.beta TorusSpace.chart delta 1 (TorusSpace.cs 0) = ![-TorusSpace.sn 0, 0, 0] :=
  Boost.X_eval

/-- One positive cost for the chosen nonzero input, independent of the
proposed pulses. The repeated and local criteria are separate tests. -/
theorem flat_clock_floor {v : H} (hv : v ≠ 0) :
    ∃ c : ℝ, 0 < c ∧
      (∀ A B : ℕ → Pulse,
        Tendsto (fun j => profile (repeated A B v j)) atTop (𝓝 (profile (U 1 v))) →
        ∀ᶠ j : ℕ in atTop, c < (j : ℝ) * sampledGap A B 1 (TorusSpace.cs 0) v j) ∧
      (∀ A B : ℝ → Pulse, profileMiss A B v =o[𝓝[≠] 0] (fun ε : ℝ => ε^2) →
        ∀ᶠ ε : ℝ in 𝓝[≠] 0, c < localGap A B 1 (TorusSpace.cs 0) v ε / ε^2) := by
  have hp := profile_dist_pos one_ne_zero hv
  refine ⟨_, half_pos hp, fun A B h => repeated_floor A B _ _ v 1 h (half_lt_self hp),
    fun A B h => local_clock_floor _ _ h zero_lt_one ?_⟩
  rw [div_one]
  exact half_lt_self hp

theorem flat_repeated {A B : ℕ → Pulse} {v : H} (hv : v ≠ 0)
    (hR : sampledGap A B 1 (TorusSpace.cs 0) v =o[atTop] (fun j : ℕ => (j : ℝ)⁻¹)) :
    Tendsto (repeated A B v) atTop (𝓝 v) ∧
    ∀ t : ℝ, t ≠ 0 → ¬ Tendsto (repeated A B v) atTop (𝓝 (U t v)) :=
  ⟨repeated_limit hR, fun _ ht => no_repeated_target hR ht hv⟩

theorem flat_local {A B : ℝ → Pulse} {v : H}
    (hR : localGap A B 1 (TorusSpace.cs 0) v =o[𝓝[≠] 0] (fun ε : ℝ => ε^2))
    (hU : (fun ε : ℝ => dist (loop (A ε) (B ε) v) (U (ε^2) v))
      =o[𝓝[≠] 0] (fun ε => ε^2)) : v = 0 :=
  local_zero hR hU

/-- A boost added to each lapse pulse, of arbitrary size and sign, still
leaves the commutator at a positive distance from the spatial target. -/
theorem act_separation (f g : TorusSpace.R) (a b : ℝ) (m : ℕ)
    {t : ℝ} (ht : t ≠ 0) {v : H} (hv : v ≠ 0) :
    0 < dist (profile (U t v)) (profile v) ∧
    dist (profile (U t v)) (profile v) ≤ dist (U t v) ((loop (act f a) (act g b))^[m] v) :=
  ⟨profile_dist_pos ht hv, (translates_act f a).separation (translates_act g b) m v t⟩

#print axioms inverse_word
#print axioms local_clock_floor
#print axioms flat_bracket
#print axioms flat_clock_floor
#print axioms flat_repeated
#print axioms flat_local
#print axioms act_separation

end ADM.Split.Finite.GNS.Orbit.Loop
