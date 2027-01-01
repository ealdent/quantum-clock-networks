import GowdyOrbitMeter

/-!
# Uniform single-dial estimate on a compact area prior

One constant covers the full finite design. The selected lower radius,
the support, and the momentum profile may vary with the launch scale.
-/
noncomputable section
namespace ADM.Gowdy.OrbitMeter
open Weyl Physical Single
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 325000
set_option synthInstance.maxSize 2900
set_option maxRecDepth 3200

variable {K : Set Point}

private def strength (d : Design K) (z : Point) :=
  ∑ j : d.Setting, (|d.c| * gain j.1.val j.2.val z / 2)^2

private theorem strength_cont (d : Design K) : Continuous (strength d) :=
  continuous_finset_sum _ (fun _ _ => ((continuous_const.mul (gain_cont _ _)).div_const 2).pow 2)

private theorem strength_le (d : Design K) (z : Point) (j : d.Setting) :
    (|d.c| * gain j.1.val j.2.val z / 2)^2 ≤ strength d z :=
  Finset.single_le_sum (f := fun j : d.Setting => (|d.c| * gain j.1.val j.2.val z / 2)^2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ j)

theorem compact_bound (d : Design K) (hc : IsCompact K) :
    ∃ C : ℝ, 0 < C ∧ ∀ {S : Finset ℕ} {X Y : ℕ → ℝ} {r B δ : ℝ},
      1 ≤ r → d.sites ⊆ S → 0 < δ → (∀ i ∈ d.sites, δ ≤ radius X Y i) →
      0 < B → B / r ≤ OrbitPack.weight S X Y r ^ 2 →
      ∀ z ∈ K, ∀ j : d.Setting,
        ‖(tests d X Y r j).B (output S X Y r z) -
          d.readings z j • output S X Y r z‖ ^ 2 ≤ C / (B * r * δ^2) := by
  obtain ⟨C,hC⟩ := hc.exists_bound_of_continuousOn (strength_cont d).continuousOn
  refine ⟨max 1 C,zero_lt_one.trans_le (le_max_left _ _),?_⟩
  intro S X Y r B δ hr hs hδ hρ hB hw z hz j
  have hr' := zero_lt_one.trans_le hr
  have hnum := (strength_le d z j).trans
    ((le_abs_self (strength d z)).trans ((Real.norm_eq_abs _).ge.trans
      ((hC z hz).trans (le_max_right 1 C))))
  have hden := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hδ.le (hρ j.1.val j.1.property) 2) hB.le
  refine (setting_error d hr hs (fun i hi => hδ.trans_le (hρ i hi)) hB hw z j).trans ?_
  unfold cost
  rw [show max 1 C / (B * r * δ^2) = max 1 C / (B * δ^2) / r by ring]
  exact div_le_div_of_nonneg_right
    (div_le_div₀ ((sq_nonneg _).trans hnum) hnum (by positivity) hden) hr'.le

#print axioms compact_bound

end ADM.Gowdy.OrbitMeter
