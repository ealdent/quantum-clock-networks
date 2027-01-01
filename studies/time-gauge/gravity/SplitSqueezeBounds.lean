import SplitSqueezePacket

/-! # Control of the two fluctuation scales before interference -/
noncomputable section
namespace ADM.Split.Squeeze
open SplitLimit SplitWick TorusSpace Finset Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open SplitADM Repeat FlatPair
variable {n : ℕ}
attribute [local irreducible] SplitADM.kinetic SplitADM.potential Moment.cell Moment.A

def kineticCost (n : ℕ) (d r : ℝ) := r^2 * d^2 * Real.sqrt (count n)

def uncertaintyCost (n : ℕ) (d r : ℝ) :=
  d^2 * r * Real.sqrt (count n) * ((n+1:ℕ):ℝ)

theorem balance (n : ℕ) (d r : ℝ) :
    (uncertaintyCost n d r)^2 = cost n d * kineticCost n d r := by
  unfold uncertaintyCost cost kineticCost
  ring

theorem kineticCost_nonneg (n : ℕ) (d r : ℝ) : 0 ≤ kineticCost n d r := by
  unfold kineticCost
  positivity

theorem optimal (n : ℕ) (d : ℝ) :
    kineticCost n d ((n+1:ℕ):ℝ) = cost n d ∧
    uncertaintyCost n d ((n+1:ℕ):ℝ) = cost n d := by
  unfold cost kineticCost uncertaintyCost
  constructor <;> ring

/-- Both terms are controlled separately before interference. -/
theorem bounds : ∃ A B : ℝ, ∀ (n : ℕ) (d r : ℝ), d^2 * count n ≤ 1 →
    ‖Finite.embed ((r:ℂ)^2 • value n d kinetic)‖ ≤ A * kineticCost n d r ∧
    ‖Finite.embed (value n d potential)‖ ≤ B * cost n d := by
  obtain ⟨b,hb,h⟩ := Cost.mass_bounds
  refine ⟨tailConst 2 (Ico 2 (10+1)) * (2^10*b),tailConst 2 (Ico 2 (8+1)) * (2^8*b),?_⟩
  intro n d r hd
  have k := value_bound kinetic hd hb.le (fun x => (h n x).1)
    Cost.kinetic_degree Cost.kinetic_local (kinetic_zero n) kinetic_linear
  have p := value_bound (b:=b * ((n+1:ℕ):ℝ)^2) potential hd (by positivity) (fun x => (h n x).2)
    Cost.potential_degree Cost.potential_local (potential_zero n) potential_linear

  constructor
  · rw [map_smul,norm_smul,norm_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs]
    exact (mul_le_mul_of_nonneg_left k (sq_nonneg r)).trans_eq (by unfold kineticCost; ring)
  · exact p.trans_eq (by unfold cost; ring)

variable {α : Type} {l : Filter α} {s : α → ℕ} {d r : α → ℝ}

theorem small_density (h : Tendsto (fun j => cost (s j) (d j)) l (𝓝 0)) :
    ∀ᶠ j in l, d j ^ 2 * count (s j) ≤ 1 := by
  filter_upwards [h.eventually (gt_mem_nhds zero_lt_one)] with j hj
  exact (density_le _ _).trans (le_of_lt hj)

theorem potential_vanishes (h : Tendsto (fun j => cost (s j) (d j)) l (𝓝 0)) :
    Tendsto (fun j => Finite.embed (value (s j) (d j) potential)) l (𝓝 0) := by
  obtain ⟨_,B,H⟩ := bounds
  have b := h.const_mul B
  rw [mul_zero] at b
  rw [tendsto_zero_iff_norm_tendsto_zero]
  exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
    ((small_density h).mono fun _ hj => (H _ _ 1 hj).2) b

theorem sufficient (hq : Tendsto (fun j => cost (s j) (d j)) l (𝓝 0))
    (hp : Tendsto (fun j => kineticCost (s j) (d j) (r j)) l (𝓝 0)) :
    Tendsto (fun j => Finite.embed (state (s j) (d j) (r j))) l (𝓝 0) := by
  obtain ⟨A,_,H⟩ := bounds
  have b := hp.const_mul A
  rw [mul_zero] at b
  have k : Tendsto (fun j => Finite.embed ((r j:ℂ)^2 • value (s j) (d j) kinetic))
      l (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
      ((small_density hq).mono fun j hj => (H _ _ (r j) hj).1) b
  simp only [split,map_add]
  simpa only [add_zero] using k.add (potential_vanishes hq)

theorem necessaryQ (hs : Tendsto s l atTop) {c : α → ℂ}
    (h : Tendsto (fun j => Finite.embed
      (state (s j) (d j) (r j) - c j • (1:Repeat.State))) l (𝓝 0)) :
    Tendsto (fun j => cost (s j) (d j)) l (𝓝 0) := by
  have b := h.norm.div_const prefactor
  rw [norm_zero,zero_div] at b
  refine squeeze_zero' (Eventually.of_forall fun _ => cost_nonneg _ _) ?_ b
  filter_upwards [hs.eventually (eventually_ge_atTop 20)] with j hn
  rw [le_div_iff₀ prefactor_pos,mul_comm]
  exact lower hn _ _ _

#print axioms balance
#print axioms kineticCost_nonneg
#print axioms optimal
#print axioms bounds
#print axioms small_density
#print axioms potential_vanishes
#print axioms sufficient
#print axioms necessaryQ

end ADM.Split.Squeeze
