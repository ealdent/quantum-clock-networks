import TorusChargeCostRay

/-! # Escaping frequencies and charge in iterated occupation probability -/
noncomputable section
namespace ADM.Quantum.AntiWick.Infinite.Packet.Cost
open Filter MeasureTheory Set
open scoped Topology Real BigOperators ComplexConjugate InnerProductSpace ENNReal
open LatticeCharge (Site)
open TorusQuantum (Mode Occ)
open TorusSpace
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1150000

open Charge
variable {α β : Labels} {ψ : ℝ → ↥neutral}


abbrev Sample := Finset Site × ℝ × AllOcc

/-- First take the semiclassical limit for fixed retained sites, then let
the retained section grow. The two quantifiers are deliberately ordered. -/
def escaping (ψ : ℝ → ↥neutral) : Filter Sample := atTop.curry (occupationLaw ψ)

theorem escaping_iff {P : Sample → Prop} :
    (∀ᶠ p in escaping ψ, P p) ↔ ∀ᶠ F in atTop, ∀ᶠ p in occupationLaw ψ, P (F,p) :=
  eventually_curry_iff

def omitted (x : Sample) := x.2.2.toFinset \ Active.modes x.1
def intensity (x : Sample) (a : AllMode) := x.2.1 * (x.2.2.count a : ℝ)
def tail (w : AllMode → ℝ) (x : Sample) := ∑ a ∈ omitted x, intensity x a * w a
def vectorAt (a : AllMode) : I → ℝ := fun i => component i a
def energy := tail freq
def flux (x : Sample) (i : I) := tail (component i) x
def stress (x : Sample) (i j : I) := tail (fun a => tensor (vectorAt a) i j) x

theorem tail_eq (w : AllMode → ℝ) (x : Sample) :
    tail w x = budget w x.2 - slice (Active.modes x.1) w x.2 := by
  rw [budget_eq,eq_sub_iff_add_eq,add_comm]
  have hh := Finset.sum_inter_add_sum_diff x.2.2.toFinset (Active.modes x.1)
    (fun a => intensity x a * w a)
  refine Eq.trans ?_ hh
  congr 1
  symm
  refine Finset.sum_subset Finset.inter_subset_right fun i hi hn => ?_
  have hz : i ∉ x.2.2 := fun h => hn (Finset.mem_inter.mpr ⟨Multiset.mem_toFinset.mpr h,hi⟩)
  simp [intensity,Multiset.count_eq_zero_of_notMem hz]

theorem law_limit (ψ : ℝ → ↥neutral) :
    Tendsto Prod.snd (escaping ψ) (occupationLaw ψ) :=
  fun _ hu => escaping_iff.mpr (Eventually.of_forall fun _ => hu)

theorem iterated_limit {γ δ : Type} {f : γ → δ → ℝ} {g : γ → ℝ}
    {l : Filter γ} {m : Filter δ} {W : ℝ}
    (hg : Tendsto g l (𝓝 W)) (hf : ∀ j, Tendsto (f j) m (𝓝 (g j))) :
    Tendsto (fun p : γ × δ => f p.1 p.2) (l.curry m) (𝓝 W) := by
  intro U hU
  change ∀ᶠ p in l.curry m, f p.1 p.2 ∈ U
  rw [eventually_curry_iff]
  filter_upwards [hg.eventually (interior_mem_nhds.mpr hU)] with j hj
  exact (hf j) (mem_interior_iff_mem_nhds.mp hj)

theorem retained_limit (hp : Localized α ψ) {w : AllMode → ℝ} {W : ℝ}
    (hs : HasSum (fun i => ‖α i‖^2 * w i) W) :
    Tendsto (fun x : Sample => slice (Active.modes x.1) w x.2) (escaping ψ) (𝓝 W) := by
  have ht : Tendsto (Active.modes) atTop atTop :=
    tendsto_atTop.2 (fun R => Active.covers R)
  change Tendsto (fun F => ∑ i ∈ F, ‖α i‖^2 * w i) atTop (𝓝 W) at hs
  exact iterated_limit (f:=fun F => slice (Active.modes F) w) (hs.comp ht)
    (fun F => slice_limit hp (Active.modes F) w)

theorem flux_limit (hp : Localized α ψ) (ha : HasFirst α) (j : I) :
    Tendsto (fun x => flux x j) (escaping ψ) (𝓝 ((-flow α) j)) := by
  refine (retained_limit hp (ha.component_sum j)).neg.congr' ?_
  filter_upwards [(law_limit ψ).eventually (neutral_ae ψ)] with x hz
  have he : (x.2.2.map (component j)).sum = 0 := congrFun hz j
  rw [flux,tail_eq,budget,he,mul_zero,zero_sub]

theorem energy_limit (hp : Localized α ψ) (ha : HasFirst α) {E : ℝ}
    (hc : Tendsto (budget freq) (occupationLaw ψ) (𝓝 E)) :
    Tendsto energy (escaping ψ) (𝓝 (E - first α)) := by
  have hs : HasSum (fun i => ‖α i‖^2 * freq i) (first α) := (show Summable _ from ha).hasSum
  refine ((hc.comp (law_limit ψ)).sub (retained_limit hp hs)).congr ?_
  exact fun x => (tail_eq freq x).symm

theorem tail_proj (x : Sample) (d : I → ℝ) :
    tail (fun a => proj d (vectorAt a)) x = proj d (flux x) := by
  simp only [tail,proj,flux,Finset.mul_sum,vectorAt]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem gap_eq (x : Sample) (d : I → ℝ) :
    tail (tilt d) x = energy x + proj d (flux x) := by
  rw [← tail_proj,energy]
  simp only [tail,tilt,mul_add,Finset.sum_add_distrib]
  rfl

theorem tail_linear (x : Sample) (d : I → ℝ) (i j : I) :
    tail (fun a => linear d (vectorAt a) i j) x = linear d (flux x) i j := by
  rw [linear,← tail_proj]
  simp only [tail,flux,linear,vectorAt,Finset.sum_mul,Finset.mul_sum,← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- Deterministic bound on *each* occupation sample at every finite cutoff. -/
theorem stress_bound (x : Sample) (hh : 0 ≤ x.2.1) {d : I → ℝ} (hd : size d ≤ 1)
    (i j : I) :
    |stress x i j - linear d (flux x) i j| ≤ 2 * (energy x + proj d (flux x)) := by
  rw [← gap_eq,← tail_linear,stress,tail,tail,tail,← Finset.sum_sub_distrib,Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  have hn : 0 ≤ intensity x a := mul_nonneg hh (Nat.cast_nonneg _)
  rw [← mul_sub,abs_mul,abs_of_nonneg hn,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (by
    have h := tensor_bound hd (vectorAt a) i j
    rw [show size (vectorAt a) = freq a from size_component a] at h
    exact h) hn

#print axioms retained_limit
#print axioms flux_limit
#print axioms stress_bound

end ADM.Quantum.AntiWick.Infinite.Packet.Cost
