import GowdyVolumeUVFieldDecode

/-! # Empty sites in the finite binary field instrument

The reflection in a site's vacuum line fixes the input there, while the
centered observable applied at that site changes sign. Reading out earlier
sites leaves these identities available at every unused site.
-/
noncomputable section
namespace ADM.Gowdy.VolumeUV.Field
open Filter Set
open scoped Topology InnerProductSpace
set_option maxHeartbeats 850000
set_option maxRecDepth 3000
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
open Product (Op)
open MeasureTheory VolumeUVDirect

variable {x y : State} {M N n : ℕ}

/-- Total squared overlap of all unnormalized branches with a fixed test vector. -/
def retain (b : ℝ) (N : ℕ) (x y : State) : ℝ :=
  ∑ e, ‖⟪y,(instrument b N).branch e x⟫_ℂ‖^2

theorem Tail.mono (hx : Tail M x) (h : M ≤ N) : Tail N x :=
  Eventually.mono hx fun _ hk n hn => hk n (h.trans hn)

theorem Tail.inner_observable (hx : Tail M x) (hy : Tail M y) (b : ℝ) (hn : M ≤ n) :
    ⟪y,observable b n x⟫_ℂ = point b * ⟪y,x⟫_ℂ := by
  rw [L2.inner_def,L2.inner_def,← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [hx,hy,constLift_ae (site b n) x] with k h₁ h₂ h₃
  have he := (Product.one ground (Product.mirror ground.val) n).inner_map_map
    (y k) (Product.fluctuation ground (gate b) n (x k))
  rw [h₂ n hn,h₁.odd (gate b) hn,inner_neg_right,Product.fluctuation_apply,
    inner_sub_right,inner_smul_right] at he
  unfold observable
  rw [h₃]
  unfold site point
  linear_combination (-1/2 : ℂ) * he

private theorem tail_port (hx : Tail M x) (b : ℝ) (s : Bool) (hn : n < M) :
    Tail M (Binary.port (observable b n) s x) := by
  rw [Binary.port_apply,← Complex.coe_smul,← Complex.coe_smul (Binary.sign s)]
  let u := observable b n x
  let c := (Binary.sign s : ℂ)
  let r := ((1/2:ℝ):ℂ)
  filter_upwards [hx,Lp.coeFn_smul r (x+c • u),Lp.coeFn_add x (c • u),Lp.coeFn_smul c u,
    constLift_ae (site b n) x] with k hk hr ha hs ho
  intro i hi
  change Product.one _ _ _ ((r • (x+c • u) : State) k) = (r • (x+c • u) : State) k
  have hu : u k = site b n (x k) := ho
  have hc : Product.one ground (Product.mirror ground.val) i (site b n (x k)) =
      site b n (Product.one ground (Product.mirror ground.val) i (x k)) :=
    Product.site_commute ground (hn.trans_le hi).ne' _ _ _
  simp only [hr,ha,hs,Pi.smul_apply,Pi.add_apply,hu,map_smul,map_add,hc,hk i hi]

theorem Tail.branch (hx : Tail M x) (b : ℝ) (hn : n ≤ M) (e : Fin n → Bool) :
    Tail M ((instrument b n).branch e x) := by
  change Tail M (Binary.branch (observable b) n e x)
  induction n generalizing x with
  | zero => exact hx
  | succ n ih =>
    rw [Binary.branch,ContinuousLinearMap.mul_apply]
    exact ih (tail_port hx b _ hn) (Nat.le_of_succ_le hn) _

#print axioms retain
#print axioms Tail.mono
#print axioms Tail.inner_observable
#print axioms Tail.branch

end ADM.Gowdy.VolumeUV.Field
