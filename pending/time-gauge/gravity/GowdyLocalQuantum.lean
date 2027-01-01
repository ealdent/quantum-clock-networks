import GowdyOrbitMeterCompact
import GowdyOrbitClockBase

/-!
# Radius-independent dials for a single occupied harmonic

The unknown radius enters the predicted response. It cancels from the dial
setting and the error bound. All other harmonics are retained in the
projected state.
-/
noncomputable section
namespace ADM.Gowdy.LocalQuantum
open Filter Weyl Single OrbitMeter OrbitClock
open OrbitPack (budget reserve reserve_pos)
open scoped InnerProductSpace Topology
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3100
set_option maxRecDepth 3000

variable {X Y : ℕ → ℝ} {r B : ℝ} {K : Set Point}

/-- Before compactness, this bound holds for an arbitrary dial direction
and every profile whose selected radius is positive. -/
theorem pointwise (i : ℕ) (s : Time) (c : ℝ) (hr : 1 ≤ r)
    (hb : ∀ S, budget S X Y ≤ B) (z : Point) (hρ : radius X Y i = z.1.val) (a : Pair) :
    ‖(dial i a (c/r)).B (out X Y r (s,z.2)) -
      response (c * (z.1.val * signal i a (s,z.2))) • out X Y r (s,z.2)‖^2 ≤
      (|c| * gain i a (s,z.2) / 2)^2 / reserve B / r := by
  have hp : 0 < z.1.val := z.1.property
  have ht := out_limit hb r (s,z.2)
  apply le_of_tendsto
    (((((dial i a (c/r)).B.continuous.tendsto _).comp ht).sub
      (ht.const_smul (response (c * (z.1.val * signal i a (s,z.2)))))).norm.pow 2)
  filter_upwards [eventually_ge_atTop ({i} : Finset ℕ)] with S hS
  have hi : i ∈ S := hS (Finset.mem_singleton_self i)
  have he := approximate hr hi (show 0 < radius X Y i from hρ.symm ▸ hp)
    (reserve_pos B) (OrbitPack.weight_lower hr (hb S)) (s,z.2) a (c*z.1.val)
  have hc : OrbitMeter.cost (reserve B) X Y i a (c*z.1.val) (s,z.2) =
      (|c| * gain i a (s,z.2) / 2)^2 / reserve B := by
    rw [OrbitMeter.cost,hρ,abs_mul,abs_of_pos hp]
    have hb' := reserve_pos B
    field_simp
  rw [hc,calibrated,hρ,mul_div_mul_right _ _ hp.ne',mul_assoc c] at he
  exact he

/-- Uniform squared residual on a compact set of unknown radius and target
area. The instrument depends only on the fixed harmonic, axis and c/r. -/
theorem residual (i : ℕ) (s : Time) (c B : ℝ) (hK : IsCompact K) :
    ∃ C : ℝ, 0 < C ∧ ∀ {X Y : ℕ → ℝ} {r : ℝ}, 1 ≤ r → (∀ S, budget S X Y ≤ B) →
      ∀ z ∈ K, radius X Y i = z.1.val → ∀ a ∈ axes,
      ‖(dial i a (c/r)).B (out X Y r (s,z.2)) -
        response (c * (z.1.val * signal i a (s,z.2))) • out X Y r (s,z.2)‖^2 ≤ C/r := by
  let g := fun z : Point => ∑ a ∈ axes, (|c| * gain i a (s,z.2) / 2)^2
  have hg : Continuous g := by
    refine continuous_finset_sum _ fun a _ => ?_
    exact ((continuous_const.mul ((gain_cont i a).comp
      (continuous_const.prodMk continuous_snd))).div_const 2).pow 2
  obtain ⟨D,hD⟩ := hK.exists_bound_of_continuousOn hg.continuousOn
  refine ⟨max 1 D / reserve B,div_pos (zero_lt_one.trans_le (le_max_left _ _))
    (reserve_pos _),?_⟩
  intro X Y r hr hb z hz hρ a ha
  have hd : (|c| * gain i a (s,z.2) / 2)^2 ≤ g z :=
    Finset.single_le_sum (f := fun a => (|c| * gain i a (s,z.2) / 2)^2)
      (fun _ _ => sq_nonneg _) ha
  have h := (hd.trans (le_abs_self _)).trans
    ((Real.norm_eq_abs _).ge.trans ((hD z hz).trans (le_max_right 1 D)))
  exact (pointwise i s c hr hb z hρ a).trans
    (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right h (reserve_pos B).le)
      (zero_le_one.trans hr))

#print axioms pointwise
#print axioms residual

end ADM.Gowdy.LocalQuantum
