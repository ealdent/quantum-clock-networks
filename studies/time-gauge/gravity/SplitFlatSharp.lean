import SplitFlatTail

/-! # The sharp rate of the uniform normal on the displaced flat vacuum -/
noncomputable section
namespace ADM.Split.FlatPair
open SplitLimit SplitWick TorusSpace Finset Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open SplitADM Repeat
variable {n : ℕ}
attribute [local irreducible] SplitADM.kinetic SplitADM.potential Moment.cell Moment.A

theorem upper : ∃ A : ℝ, 0 ≤ A ∧ ∀ (n : ℕ) (d : ℝ), d^2 * count n ≤ 1 →
    ‖Finite.embed (displacedNormal n d 1)‖ ≤ A * cost n d := by
  obtain ⟨b,hb,h⟩ := Cost.mass_bounds
  let T := fun k : ℕ => tailConst 2 (Ico 2 (k+1))
  have ht (k : ℕ) : 0 ≤ T k := tailConst_nonneg _ _
  refine ⟨T 10 * (2^10*b) + T 8 * (2^8*b),
    add_nonneg (mul_nonneg (ht _) (by positivity)) (mul_nonneg (ht _) (by positivity)),?_⟩
  intro n d hd
  let N := ((n+1:ℕ):ℝ)
  have hn : 1 ≤ N := by unfold N; exact_mod_cast Nat.le_add_left 1 n
  have ha : b ≤ b * N^2 := le_mul_of_one_le_right hb.le (one_le_pow₀ hn)
  have hc : 0 ≤ b * N^2 := hb.le.trans ha
  have k := value_bound kinetic hd hc (fun x => ((h n x).1).trans ha)
    Cost.kinetic_degree Cost.kinetic_local (kinetic_zero n) kinetic_linear
  have p := value_bound potential hd hc (fun x => (h n x).2)
    Cost.potential_degree Cost.potential_local (potential_zero n) potential_linear
  rw [unweighted,map_add]
  refine (norm_add_le _ _).trans ((add_le_add k p).trans_eq ?_)
  unfold cost
  dsimp only [T,N]
  ring

variable {α : Type} {l : Filter α} {s : α → ℕ} {d : α → ℝ}

theorem necessary (hs : Tendsto s l atTop) {v : α → Repeat.State}
    (hv : ∀ᶠ j in l, ∀ x : Cell (s j), Grid.gram (packet x) (v j) = 0)
    (h : Tendsto (fun j => Finite.embed (displacedNormal (s j) (d j) 1 - v j)) l (𝓝 0)) :
    Tendsto (fun j => cost (s j) (d j)) l (𝓝 0) := by
  have b := h.norm.div_const prefactor
  rw [norm_zero,zero_div] at b
  refine squeeze_zero' (Eventually.of_forall fun _ => cost_nonneg _ _) ?_ b
  filter_upwards [hv,hs.eventually (eventually_ge_atTop 20)] with j hj hn
  rw [le_div_iff₀ prefactor_pos,mul_comm]
  exact lower_for hn (d j) _ hj

theorem sufficient (h : Tendsto (fun j => cost (s j) (d j)) l (𝓝 0)) :
    Tendsto (fun j => Finite.embed (displacedNormal (s j) (d j) 1)) l (𝓝 0) := by
  obtain ⟨A,_,ha⟩ := upper
  have b := h.const_mul A
  rw [mul_zero] at b
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ b
  filter_upwards [h.eventually (gt_mem_nhds zero_lt_one)] with j hj
  exact ha _ _ ((density_le _ _).trans (le_of_lt hj))

/-- No hypothesis on the sign or asymptotic size of d is needed. -/
theorem flat_iff (hs : Tendsto s l atTop) :
    Tendsto (fun j => Finite.embed (displacedNormal (s j) (d j) 1)) l (𝓝 0) ↔
    Tendsto (fun j => cost (s j) (d j)) l (𝓝 0) := by
  refine ⟨fun h => necessary (d:=d) hs (v:=fun _ => 0) ?_ ?_,sufficient⟩
  · exact Eventually.of_forall fun j x => by simp [Grid.gram]
  · simpa only [sub_zero] using h

theorem renormalized_iff (hs : Tendsto s l atTop) :
    (∃ c : α → ℂ, Tendsto (fun j => Finite.embed
       (displacedNormal (s j) (d j) 1 - c j • (1:Repeat.State))) l (𝓝 0)) ↔
    Tendsto (fun j => cost (s j) (d j)) l (𝓝 0) := by
  constructor
  · rintro ⟨c,hc⟩
    refine necessary hs ?_ hc
    filter_upwards [hs.eventually (eventually_ge_atTop 20)] with j hj x
    rw [Grid.gram_smul_right,vacuum_packet hj,mul_zero]
  · exact fun h => ⟨fun _ => 0, by simpa only [zero_smul,sub_zero] using sufficient h⟩

#print axioms upper
#print axioms necessary
#print axioms sufficient
#print axioms flat_iff
#print axioms renormalized_iff

end ADM.Split.FlatPair
