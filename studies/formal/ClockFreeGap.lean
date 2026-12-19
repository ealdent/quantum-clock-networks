import Formal.ClockLocalForm
import Formal.ClockWallGap

/-!
The compressed Hamiltonian has the same sharp leading gap. The
comparison includes arbitrary superpositions, including erroneous words,
and excludes the full kernel even when the ground state is degenerate.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Fresh
open Token Circle Program Records

variable {n q : ℕ} [NeZero n] [Fact (2 < n)] [NeZero q]

open Readout
open scoped Wall
variable (h : Program.Field (ZMod n)) (e : (n:ZMod q) ≠ 0)

def excited (u : Psi n q) := ∀ v, localEnergy h v = 0 → dot v u = 0
def quotients (q : ℕ) [NeZero q] : Set ℝ := {r | ∃ u : Psi n q,
  excited h u ∧ 0 < weight u ∧ localEnergy h u / weight u = r}
def gap (q : ℕ) [NeZero q] := sInf (quotients h q)

include e
theorem orthogonal (u : Psi n q) :
    excited h u ↔ Wall.normal (parity (graph n)) h (encode h q u) := by
  rw [Wall.no_projection _ h e]
  have d (g : Wall.Labels n q) :
      Wall.sqDistance (encode h q u) (Wall.zeroMap (parity (graph n)) h q g) =
        weight (u - zeros h q g) := by
    rw [← isometry h,map_sub,show encode h q (zeros h q g) =
      Wall.zeroMap (parity (graph n)) h q g from image h e _]
    rfl
  simp only [d,isometry]
  constructor
  · intro k g
    have z := k (zeros h q g) (by rw [← physical,ground_iff h e]; exact ⟨g,rfl⟩)
    simpa only [one_mul,Pi.sub_def] using (Wall.normal_iff ..).mp z 1
  intro k v a
  rw [← physical,ground_iff h e] at a
  obtain ⟨g,rfl⟩ := a
  refine (Wall.normal_iff ..).mpr fun c => ?_
  have b := k (c • g)
  rw [map_smul] at b
  exact b

theorem bounds :
    0 < Wall.low n q ∧ Wall.low n q ≤ gap h q ∧ gap h q ≤ Wall.high n q := by
  let F := parity (graph n)
  have t : Wall.high n q ∈ quotients h q := by
    refine ⟨sheet h (Wall.harmonic n q),?_,?_,?_⟩
    · rw [orthogonal h e,image h e]
      exact Wall.trial_normal F h e
    · rw [sheet_weight h e,Wall.harmonic_mass]
      have m := multiplicity_pos n
      have a := Nat.pos_of_ne_zero (NeZero.ne n)
      have b := Nat.pos_of_ne_zero (NeZero.ne q)
      positivity
    rw [← physical,cost,← isometry h,image h e]
    exact Wall.trial_cost F h e
  have k := zero_lt_one.trans_le (branch_ge n (Wall.factor_ge e))
  refine ⟨(Wall.estimates F h e).1,le_csInf ⟨_,t⟩ ?_,csInf_le ⟨0,?_⟩ t⟩
  · rintro _ ⟨u,c,p,rfl⟩
    rw [Wall.low_eq,le_div_iff₀ p,inv_mul_le_iff₀ k,← physical,← isometry h]
    exact Wall.lower_control F h e ((orthogonal h e u).mp c)
  rintro _ ⟨u,_,p,rfl⟩
  rw [← physical]; exact div_nonneg (cost_nonneg h _ e) p.le

open Filter Topology Real
omit e [NeZero n] [Fact (2 < n)] [NeZero q] in
theorem leading {N Q : ℕ → ℕ} [∀ i, NeZero (N i)] [∀ i, Fact (2 < N i)]
    [∀ i, NeZero (Q i)] (growth : Tendsto N atTop atTop)
    (b : ∀ i, Program.Field (ZMod (N i))) (w : ∀ i, (N i : ZMod (Q i)) ≠ 0) :
    Tendsto (fun i => (N i:ℝ)^2 * ((N i).lcm (Q i):ℝ)^2 * gap (b i) (Q i))
      atTop (𝓝 (8*π^2)) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le (Wall.scaled_low (Q:=Q) growth)
    (Wall.scaled_high (Q:=Q) growth) (fun i => ?_) (fun i => ?_)
  · exact mul_le_mul_of_nonneg_left (bounds (b i) (w i)).2.1 (by positivity)
  exact mul_le_mul_of_nonneg_left (bounds (b i) (w i)).2.2 (by positivity)

end ClockNetwork.Fresh
