import GowdyVolumeRotorSingular

/-! # Complete initial rate classification

The distance to the set of unnormalized products grows to first
order exactly on the reciprocal domain. Outside the domain, its
ratio to elapsed time tends to positive infinity. An arbitrary
local phase, even varying with time, preserves the entire distance.
-/
noncomputable section
namespace ADM.Gowdy.VolumeRotor
open History MeasureTheory Filter ArealFourier VolumeProp
open scoped InnerProductSpace Topology
set_option maxHeartbeats 1100000
set_option maxRecDepth 2900

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable (B : Model E) {f F g : Weyl.H} {x : E}

theorem soft_distance {n : ℕ} (h : SoftPair f n F g) (a t : ℝ) (x : E) :
    separation ((dynamics B).U a t (tensor F x)) ≤
      separation ((dynamics B).U a t (tensor f x)) := by
  apply separation_filter
  filter_upwards [dynamics_ae B a t (tensor F x),dynamics_ae B a t (tensor f x),
    tensor_ae F x,tensor_ae f x,h] with k hF hf h₁ h₂ hk
  refine ⟨_,soft_contract n k,?_⟩
  rw [hF,hf,h₁,h₂,hk.1,← smul_smul,map_smul]

theorem infinite_rate (a : ℝ) (hf : f ≠ 0) (hs : ¬ ∃ y, Reciprocal f y)
    (hx : x ≠ 0) (hC : ∀ z : ℂ, B.C a x ≠ z • x) :
    Tendsto (fun t => separation ((dynamics B).U a t (tensor f x)) / |t-a|)
      (𝓝[≠] a) atTop := by
  refine tendsto_atTop.2 fun D => ?_
  have hw := norm_pos_iff.mpr (reject_ne hC)
  obtain ⟨n,F,g,h,hD⟩ := unbounded_transverse hf hs (D / ‖reject x (B.C a x)‖)
  have ht := (separation_rate B a h.reciprocal (h.ne_zero hf) hx).eventually
    (lt_mem_nhds ((div_lt_iff₀ hw).mp hD))
  filter_upwards [ht] with t hp
  exact hp.le.trans (div_le_div_of_nonneg_right (soft_distance B h a t x) (abs_nonneg _))

def Phased (a : ℝ) (f : Weyl.H) (x : E) (X : ℝ → Kin E) : Prop :=
  ∀ t, ∀ᵐ k : ℝ ∂volume, ∃ z : ℂ, ‖z‖ = 1 ∧
    X t k = z • ((dynamics B).U a t (tensor f x)) k

theorem unphased (a : ℝ) (f : Weyl.H) (x : E) :
    Phased B a f x (fun t => (dynamics B).U a t (tensor f x)) :=
  fun _ => ae_of_all _ fun _ => ⟨1,norm_one,by rw [one_smul]⟩

def Rate (f : Weyl.H) (a σ : ℝ) (X : ℝ → Kin E) : Prop :=
  (∀ g : Weyl.H, Reciprocal f g →
    Tendsto (fun t => separation (X t) / |t-a|) (𝓝[≠] a) (𝓝 (‖reject f g‖ * σ))) ∧
  ((¬ ∃ g, Reciprocal f g) →
    Tendsto (fun t => separation (X t) / |t-a|) (𝓝[≠] a) atTop)

theorem rate (a : ℝ) (hf : f ≠ 0) (hx : x ≠ 0) (hC : ∀ z : ℂ, B.C a x ≠ z • x)
    {X : ℝ → Kin E} (h : Phased B a f x X) : Rate f a ‖reject x (B.C a x)‖ X := by
  refine ⟨fun _ hg => phase_rate B a hg hf hx h,fun hs => ?_⟩
  exact (infinite_rate B a hf hs hx hC).congr' (Eventually.of_forall fun t => by
    dsimp only
    rw [separation_phase (h t)])

omit [CompleteSpace E] in
theorem Rate.finite_iff {a σ : ℝ} {X : ℝ → Kin E} (h : Rate f a σ X) :
    (∃ d : ℝ, Tendsto (fun t => separation (X t) / |t-a|) (𝓝[≠] a) (𝓝 d)) ↔
      ∃ g, Reciprocal f g := by
  constructor
  · rintro ⟨_,hd⟩
    by_contra hn
    exact not_tendsto_atTop_of_tendsto_nhds hd (h.2 hn)
  · rintro ⟨g,hg⟩
    exact ⟨_,h.1 g hg⟩

omit [CompleteSpace E] in
theorem Rate.infinite_iff {a σ : ℝ} {X : ℝ → Kin E} (h : Rate f a σ X) :
    Tendsto (fun t => separation (X t) / |t-a|) (𝓝[≠] a) atTop ↔
      ¬ ∃ g, Reciprocal f g := by
  refine ⟨fun ht => ?_,h.2⟩
  rintro ⟨g,hg⟩
  exact not_tendsto_atTop_of_tendsto_nhds (h.1 g hg) ht


#print axioms soft_distance
#print axioms infinite_rate
#print axioms Phased
#print axioms unphased
#print axioms Rate
#print axioms rate
#print axioms Rate.finite_iff
#print axioms Rate.infinite_iff
end ADM.Gowdy.VolumeRotor
