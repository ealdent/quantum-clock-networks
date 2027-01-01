import LatticeAtlasLoss

/-! # Simultaneous solution in the weaker analytic Fourier norm -/
noncomputable section
namespace ADM.Quantum.LatticeAtlas
open TorusSpace Wheeler Filter
open LocalHessian (sine cosine phase sine_eval cosine_eval)
open LatticeTT (TT Lattice freqSq tensor mode)
open scoped Topology
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 680000
open LatticeLift LatticeReduced
open LatticeCharge (Site Data charge synth idx)
open LatticeChart
open scoped ContDiff
open LatticeExact (sum_three sum_mean center)
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
open TensorForm (Index K vector amplitude)
open LatticeTT (pol)
variable {s c t : ℝ} {d : State}

def spread (L : Index → State →L[ℝ] ℝ) (i : Index) (s : State) := loss i • beam L i s

theorem reserve : Summable (fun i => |loss i| * budget i) := by
  refine Summable.of_nonneg_of_le (fun i => by unfold budget; positivity) ?_
    (reciprocal_sum.mul_left (2 * (Nat.factorial 10 : ℝ) * Real.exp 1))
  intro i
  have hk := TensorForm.K_pos i
  have he : (K i)^10 ≤ (Nat.factorial 10:ℝ) * Real.exp (K i) :=
    (div_le_iff₀' (by positivity)).mp (Real.pow_div_factorial_le_exp (K i) hk.le 10)
  rw [abs_of_pos (loss_pos _),budget,Real.exp_sub,← mul_div_assoc,← mul_div_assoc,
    ← mul_div_assoc,mul_one,div_le_div_iff₀ (Real.exp_pos _) (loss_pos i),loss]
  convert mul_le_mul_of_nonneg_left he (show 0 ≤ 2 * Real.exp 1 by positivity) using 1 <;> ring

theorem spread_budget (L : Index → State →L[ℝ] ℝ) (hL : ∀ i, ‖L i‖ ≤ 1) :
    FamilyBudget (spread L) (fun i => |loss i| * budget i) := by
  have h := beam_budget _ hL
  refine ⟨reserve,fun i y => (h.tt i y).scale _,fun i a b => (h.cost i a b).scale _,?_,?_⟩
  · intro i j a b
    simp only [spread,Pi.smul_apply,Derivation.map_smul]
    exact (h.first i j a b).scale _
  · intro i j k a b
    simp only [spread,Pi.smul_apply,Derivation.map_smul]
    exact (h.second i j k a b).scale _

theorem spread_eq {L : Index → State →L[ℝ] ℝ} {F : Mat State} (h : Represents (spread L) F)
    (w : State) {x : Sequence}
    (hx : ∀ i, t * (envelope i * Real.sin (L i w)) = coefficient (lighter x) i)
    {A : Tensor R} (he : Expansion (coefficient x) A) : t • F w = A := by
  funext a b
  apply eval_ext
  intro y
  have e := (h a b w y).mul_left t
  rw [Pi.smul_apply,Pi.smul_apply,map_smul,smul_eq_mul]
  apply e.unique
  refine (he.point a b y).congr_fun ?_
  intro i
  have eh : t * (loss i * (envelope i * Real.sin (L i w))) = coefficient x i := by
    rw [mul_left_comm,hx,coefficient,lighter_apply,mul_left_comm,mul_div_cancel₀ _ (loss_pos i).ne']
    rfl
  simp only [spread,beam,Pi.smul_apply,map_smul,smul_eq_mul,← mul_assoc,← eh]

structure Soft (s c : ℝ) where
  t : ℝ
  M : ℝ
  D : ℝ
  h : Mat State
  k : Mat State
  Y : Mat State
  radius : 0 < t
  hsum : Represents (spread position) h
  ksum : Represents (spread impulse) k
  bounds : Patch (rawQ h t) (rawD s c t) (rawP k s t) (t • h) M D
  regular : Regular (linked (rawQ h t) (rawD s c t) (rawP k s t)) Y (2*M)
  solves : system (rawQ h t) (rawD s c t) (rawP k s t) Y = 0

theorem soft_exists (s c : ℝ) : Nonempty (Soft s c) := by
  obtain ⟨h,eh,hh⟩ := (spread_budget _ position_le).realize
  obtain ⟨k,ek,hk⟩ := (spread_budget _ impulse_le).realize
  obtain ⟨t,M,D,Y,ht,hw,hr,he⟩ := solve_profile hh hk (Real.exp (-s)) c altitude
  exact ⟨⟨t,M,D,h,k,Y,ht,eh,ek,hw,hr,he⟩⟩

theorem nested_exists (s : ℝ) {c : ℝ} (hc : c ≠ 0) : ∃ (u : Atlas s c) (v : Soft s c), u.t ≤ v.t := by
  obtain ⟨v⟩ := soft_exists s c
  obtain ⟨h,eh,hh⟩ := (beam_budget _ position_le).realize
  obtain ⟨k,ek,hk⟩ := (beam_budget _ impulse_le).realize
  obtain ⟨M,D,hv⟩ := patch hh hk (Real.exp (-s)) c altitude
  have ht : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
  obtain ⟨t,ht,hw,htv⟩ := (ht.and
    ((hv.and (gt_mem_nhds v.radius)).filter_mono nhdsWithin_le_nhds)).exists
  obtain ⟨Z,hz,he⟩ := hw.solve
  exact ⟨⟨t,M,D,h,k,Z,hc,ht,eh,ek,hw,hz,he⟩,v,htv.le⟩

#print axioms spread_eq
#print axioms nested_exists
end ADM.Quantum.LatticeAtlas
