import ModularTime.AreaAdaptive
import ModularTime.AreaRoot

/-! The full-design certificate implies the same two-point risk bound for
the raw position experiment and the calibrated canonical experiment.
In the former, the Protocol vectors purify synthetic position laws. -/
noncomputable section
namespace ModularTime.Gowdy.Design
open Real Finset Pair
set_option maxHeartbeats 950000

variable {ι H : Type*} [Fintype ι] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {m T E L δ : ℝ} {b h d a : ι → ℝ}

/-- Bounds on mean absolute error imply the two probability inequalities
by the randomized test that clips the estimate between the two labels. -/
def obstructs (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (F : ι → ℝ) (m T L δ : ℝ) :=
  ∀ (P : Protocol H F m T) (A : H →ₗ[ℝ] H), (∀ v, ‖A v‖ ≤ ‖v‖) →
    ∀ R S : ℝ, (min L δ/2)*Protocol.test A P.out₀ ≤ R →
      (min L δ/2)*(1-Protocol.test A P.out₁) ≤ S →
      7/32*min L δ ≤ max R S

theorem obstruction (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {F : ι → ℝ} (hL : 0 < L) (hδ : 0 < δ) (hf : ∀ i, F i ∈ Set.Icc (0:ℝ) 1)
    (hc : ∀ t ∈ feasible m T, (∑ i, t i * (1-F i)) ≤ 1/256) :
    obstructs H F m T L δ := by
  intro P A ha R S hr hs
  have h := P.risk hf hc A ha (by positivity : 0 ≤ min L δ/2) hr hs
  linarith only [h]

theorem raw_converse (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (hL : 0 < L) (hE0 : 0 ≤ E)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 < b i) (hd : ∀ i, 0 ≤ d i)
    (hE : ∀ i, b i*d i = E)
    (hr : root m T (fun i => h i^2) a d δ) :
    let x := L/2
    let y := x + min L δ/2
    ∃ g z : ι → ℝ, (∀ i, 1 ≤ g i ∧ g i-1 ≤ a i ∧ 1 ≤ z i) ∧
      (∑ i, b i * charge (freq (h i) y) (z i)) ≤ E/64 ∧
      obstructs H (fun i => fidelity (freq (h i) x) (z i/g i)) m T L δ := by
  obtain ⟨hδ,n,hn,ho,hv⟩ := hr
  let x := L/2
  let y := x+min L δ/2
  have hx : 0 ≤ x := by unfold x;positivity
  have hxy : x ≤ y := le_add_of_nonneg_right (by positivity)
  have hy : y-x ≤ δ := by unfold y;linarith [min_le_right L δ]
  obtain ⟨g,z,hg,hcost,hc⟩ :=
    uniform_pair hx hxy hy ha hb hd hE hE0 hn ho hv.le
  refine ⟨g,z,fun i => ⟨(hg i).1,(hg i).2.1,(hg i).2.2.1⟩,hcost,
    obstruction H hL hδ (fun i => ?_) hc⟩
  have hi := one (h i) hx
  have hf := fidelity_gap hi (hi.trans (hg i).2.2.2)
  exact ⟨hf.1,hf.2.1⟩

theorem quantum_converse (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (hL : 0 < L) (hE0 : 0 ≤ E) (hh : ∀ i, 0 ≤ h i)
    (hb : ∀ i, 0 < b i) (hd : ∀ i, 0 ≤ d i) (hE : ∀ i, b i*d i = E)
    (hr : root m T (fun i => h i^2) 0 d δ) (phase : Bool) :
    let x := L/2
    let y := x + min L δ/2
    let β := fun (i : ι) (z : ℝ) => if phase then shear (√z*h i) else 0
    ∃ z w : ι → ℝ, (∀ i, 1 ≤ z i) ∧
      (∑ i, b i*(Cov.ref (freq (h i) y) (β i y)).loss (Cov.ref (z i) (w i))) ≤ E/64 ∧
      obstructs H (fun i => overlap (freq (h i) x) (β i x) (z i) (w i)) m T L δ := by
  obtain ⟨hδ,n,hn,ho,hv⟩ := hr
  let x := L/2
  let y := x+min L δ/2
  let β := fun (i : ι) (z : ℝ) => if phase then shear (√z*h i) else 0
  let u := excess δ (fun i => h i^2) 0
  have hx : 0 ≤ x := by unfold x;positivity
  have hxy : x ≤ y := le_add_of_nonneg_right (by positivity)
  have hy : y-x ≤ δ/2 := by unfold y;linarith [min_le_right L δ]
  have hg (i : ι) : (freq (h i) y-freq (h i) x)^2+(β i y-β i x)^2 ≤ (u i)^2/64 := by
    have he : u i = δ*(h i)^2 := by
      simp [u,excess,max_eq_left (by positivity : 0 ≤ δ*h i^2)]
    rw [he]
    have hu := wkb_gap (hh i) hx hxy hy
    unfold β
    split
    · exact hu
    · linarith only [hu,sq_nonneg (shear (√y*h i)-shear (√x*h i))]
  obtain ⟨z,w,hz,hcost,hc⟩ := joint_pair (fun i => one (h i) hx)
    (fun i => one (h i) (hx.trans hxy)) hg hb hd hE hE0 hn ho hv.le
  exact ⟨z,w,fun i => (hz i).1,hcost,obstruction H hL hδ (fun i => (hz i).2) hc⟩

end ModularTime.Gowdy.Design
