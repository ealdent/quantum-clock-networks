import TorusQuadraticLaunchModes
/-! The radial Husimi moments count the whole selected set of oscillators.
No product decomposition of the prepared state is used. -/

noncomputable section
namespace ADM.Quantum.Osgood.Quadratic
open Filter MeasureTheory
open scoped Topology InnerProductSpace ComplexConjugate
open AntiWick (Fock basis basis_left)
open AntiWick.Infinite (AllMode AllOcc Space neutral analyze law)
open AntiWick.Infinite.Occupation (ParticleCap fock_mass raised raised_sq raised_analyze_ae)
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

variable {ι : Type} [Fintype ι] {x : Space} {N : ℕ}

def launchRadius (e : ι ↪ AllMode) (z : AllMode → ℂ) := ∑ i, ‖z (e i)‖^2

private theorem count_le (e : ι ↪ AllMode) (μ : AllOcc) :
    ∑ i, (μ.count (e i) : ℝ) ≤ μ.card := by
  let s := Finset.univ.image e
  have he := Multiset.sum_count_eq_card (s:=s ∪ μ.toFinset)
    (m:=μ) (fun a ha => Finset.mem_union.mpr (.inr (Multiset.mem_toFinset.mpr ha)))
  have hb := Finset.sum_le_sum_of_subset (f:=fun k => μ.count k)
    (show s ⊆ s ∪ μ.toFinset from Finset.subset_union_left)
  rw [he,show s = Finset.univ.image e from rfl,Finset.sum_image e.injective.injOn] at hb
  exact_mod_cast hb

theorem launch_first (hc : ParticleCap x N) (e : ι ↪ AllMode) :
    Integrable (fun z => launchRadius e z * ‖analyze AllMode x z‖^2) (law AllMode) ∧
    (∫ z, launchRadius e z * ‖analyze AllMode x z‖^2 ∂law AllMode) ≤
      ((Fintype.card ι:ℝ)+N)*‖x‖^2 := by
  letI := AntiWick.Infinite.allMode_countable
  let f (i : ι) (μ : AllOcc) := (μ.count (e i) : ℝ) * ‖x μ‖^2
  have hs (i : ι) : Summable (f i) := by
    refine Summable.of_nonneg_of_le (fun _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)) ?_
      ((fock_mass x).summable.mul_left (N:ℝ))
    intro μ
    by_cases hz : x μ = 0
    · simp [f,hz]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ((Multiset.count_le_card _ _).trans
      (hc μ hz))) (sq_nonneg _)
  have ht (i : ι) := AntiWick.Infinite.Occupation.mode_moment
    (i:=e i) (x:=x) (hs i).hasSum
  simp only [launchRadius,Finset.sum_mul]
  refine ⟨integrable_finset_sum _ fun i _ => (ht i).1,?_⟩
  rw [integral_finset_sum _ fun i _ => (ht i).1]
  simp only [fun i => (ht i).2,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
    nsmul_eq_mul,add_mul]
  apply add_le_add_left
  refine hasSum_le ?_ (hasSum_sum fun i _ => (hs i).hasSum) ((fock_mass x).mul_left (N:ℝ))
  intro μ
  by_cases hz : x μ = 0
  · simp [f,hz]
  simp only [f,← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right ((count_le e μ).trans (Nat.cast_le.mpr (hc μ hz))) (sq_nonneg _)

theorem launch_radial (hc : ParticleCap x N) (e : ι ↪ AllMode) :
    Integrable (fun z => launchRadius e z ^ 2 * ‖analyze AllMode x z‖^2) (law AllMode) ∧
    (∫ z, launchRadius e z ^ 2 * ‖analyze AllMode x z‖^2 ∂law AllMode) ≤
      ((Fintype.card ι:ℝ)+N+1)^2 * ‖x‖^2 := by
  let f (i : ι) (z : AllMode → ℂ) := launchRadius e z * (‖z (e i)‖^2 * ‖analyze AllMode x z‖^2)
  let g (i : ι) (z : AllMode → ℂ) := ‖z (e i)‖^2 * ‖analyze AllMode x z‖^2
  let B := (Fintype.card ι:ℝ)+N+1
  have h (i : ι) : Integrable (f i) (law AllMode) ∧ Integrable (g i) (law AllMode) ∧
      (∫ z, f i z ∂law AllMode) ≤ B * ∫ z, g i z ∂law AllMode := by
    obtain ⟨v,hv,_,ha⟩ := raise_cap hc (e i)
    have eq : (fun z => ‖analyze AllMode v z‖^2) =ᵐ[law AllMode] g i := by
      filter_upwards [ha] with z hz
      simp only [g,hz,norm_mul,Complex.norm_conj,mul_pow]
    have eq' : (fun z => launchRadius e z * ‖analyze AllMode v z‖^2) =ᵐ[law AllMode] f i :=
      eq.mono fun z hz => congrArg (launchRadius e z * ·) hz
    have hi := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable (analyze AllMode v))).mp
      (Lp.memLp (analyze AllMode v))
    obtain ⟨hi',hl⟩ := launch_first hv e
    refine ⟨hi'.congr eq',hi.congr eq,?_⟩
    rw [integral_congr_ae eq'.symm,integral_congr_ae eq.symm,AntiWick.Infinite.resolution_sq]
    simpa only [B,Nat.cast_add,Nat.cast_one,add_assoc] using hl
  have ef : (fun z => launchRadius e z ^ 2 * ‖analyze AllMode x z‖^2) = fun z => ∑ i, f i z := by
    funext z
    rw [sq (launchRadius e z),mul_assoc]
    simp only [f,← Finset.mul_sum,← Finset.sum_mul,launchRadius]
  have eg : (fun z => launchRadius e z * ‖analyze AllMode x z‖^2) = fun z => ∑ i, g i z := by
    funext z
    simp only [g,launchRadius,Finset.sum_mul]
  rw [ef]
  refine ⟨integrable_finset_sum _ fun i _ => (h i).1,?_⟩
  rw [integral_finset_sum _ fun i _ => (h i).1]
  refine (Finset.sum_le_sum (fun i _ => (h i).2.2)).trans ?_
  rw [← Finset.mul_sum,← integral_finset_sum _ fun i _ => (h i).2.1,← eg]
  change B * _ ≤ B^2 * _
  rw [sq B,mul_assoc]
  exact mul_le_mul_of_nonneg_left ((launch_first hc e).2.trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (sq_nonneg _)))
    (by unfold B; positivity)

#print axioms launch_first
#print axioms launch_radial

end ADM.Quantum.Osgood.Quadratic
