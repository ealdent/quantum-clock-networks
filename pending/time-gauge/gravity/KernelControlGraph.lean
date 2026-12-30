import KernelControl
import DustKernel

/-! # Excluding the false graph in the polynomial domain -/

noncomputable section
namespace ADM.Quantum.KernelControl
open TorusSpace Wheeler Filter HJ HJ.Oscillation
open scoped Topology
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 850000

theorem regular_continuous (z : Q) (p : Wave) (i j : J) :
    Continuous (regular z p i j) := by
  obtain ⟨a,b,rfl⟩ := Domain.cases _ p
  rw [regular_wave]
  exact (Complex.continuous_ofReal.comp (region.entry_continuous z a i j)).add
    (continuous_const.mul (Complex.continuous_ofReal.comp (region.entry_continuous z b i j)))

theorem controlled_const (z : Q) (p : Wave) : ControlledAt z (fun _ => p) := by
  intro i j x
  apply Metric.equicontinuousAt_iff_right.mpr
  intro ε hε
  filter_upwards [Metric.tendsto_nhds.mp
    ((regular_continuous z p i j).continuousAt (x := (x,x))).tendsto ε hε] with y hy
  exact fun _ => by rw [dist_comm]; exact hy

theorem force_normal (u : Interaction) (Λ : ℝ) (N : R) {F : ℕ → Wave} {p q : Wave}
    (h : JetLimit F p) (hc : ∀ z, ControlledAt z F)
    (hout : ∀ z, Tendsto (fun n => (H u Λ N (F n)).val z) atTop (𝓝 (q.val z))) :
    H u Λ N p = q := by
  apply Subtype.ext
  funext z
  exact tendsto_nhds_unique
    (normal_limit u Λ N z (tested_of_jetLimit h z) (hc z)) (hout z)

/-- Within the existing class of polynomial limits, the controlled
sequential graph is exactly the original graph. -/
theorem graph_iff (u : Interaction) (Λ : ℝ) (N : R) (p q : Wave) :
    (∃ F : ℕ → Wave, JetLimit F p ∧ (∀ z, ControlledAt z F) ∧
      (∀ z, Tendsto (fun n => (H u Λ N (F n)).val z) atTop (𝓝 (q.val z)))) ↔
    H u Λ N p = q := by
  constructor
  · rintro ⟨F,h,hc,ho⟩
    exact force_normal u Λ N h hc ho
  · rintro rfl
    exact ⟨fun _ => p,fun _ _ => tendsto_const_nhds, fun z => controlled_const z p,
      fun _ => tendsto_const_nhds⟩

/-- Even one nonzero lapse with zero limiting output excludes every
nonzero polynomial limit under this condition. -/
theorem constrained_zero (u : Interaction) (Λ : ℝ) {N : R} (hN : N ≠ 0)
    {F : ℕ → Wave} {p : Wave} (h : JetLimit F p) (hc : ∀ z, ControlledAt z F)
    (hout : ∀ z, Tendsto (fun n => (H u Λ N (F n)).val z) atTop (𝓝 0)) : p = 0 :=
  H_injective u Λ N hN ((force_normal u Λ N (q := 0) h hc hout).trans (map_zero _).symm)

/-- The oscillatory sequence from the graph obstruction fails the
criterion at every smooth configuration, including flat ones. -/
theorem probe_uncontrolled (z : Q) {N : R} (hN : N ≠ 0) :
    ¬ ControlledAt z (probe N seed) := by
  intro he
  have h := normal_limit (Interaction.const 0) 0 N z
    (tested_of_jetLimit (probe_family N seed).jetLimit z) he
  rw [map_zero] at h
  have ho := (H_family (Interaction.const 0) 0 N N).limit z
  exact residue_ne_at (p := seed) (z := z) hN (by rw [seed_apply]; norm_num)
    (tendsto_nhds_unique ho h)

/-- Adding any one integrated local density changes only the contact
part of the Hessian. Its spatial oscillation and jet order are unrestricted. -/
theorem regular_add_atom (z : Q) (p : Wave) (a : L) (i j : J) :
    regular z (atom a + p) i j = regular z p i j := by
  obtain ⟨b,c,rfl⟩ := Domain.cases _ p
  have e : atom a + Domain.wave region.calculus.value b c =
      Domain.wave region.calculus.value (.add (.atom a) b) (.add (.lit 0) c) :=
    Subtype.ext (Domain.amp_add _ _ _ _ _).symm
  rw [e,regular_wave,regular_wave]
  simp only [Region.entry,Region.mixedKernel,Region.mixedRow,zero_add]

theorem controlled_add_atom (z : Q) (p : Wave) (a : ℕ → L) :
    ControlledAt z (fun n => atom (a n) + p) := by
  intro i j x
  simp only [regular_add_atom]
  exact controlled_const z p i j x

/-- One fast volume perturbation is allowed, in contrast with its
product with a second fast volume in probe_uncontrolled. -/
theorem single_fast (p : Wave) (a : R) :
    JetLimit (fun n => atom (tag a n) + p) p ∧
      ∀ z : Q, ControlledAt z (fun n => atom (tag a n) + p) := by
  refine ⟨?_,fun z => controlled_add_atom z p (tag a)⟩
  simpa only [mult_seed,zero_add] using
    (((Family.fixed seed).fast a).add (Family.fixed p)).jetLimit

/-- An incorrect normal output forces persistent spatial oscillation
about one fixed diagonal point. The points can be arbitrarily close
and the violating indices arbitrarily late. -/
theorem escape {F : ℕ → Wave} {z : Q} (h : ¬ ControlledAt z F) :
    ∃ (i j : J) (x : Point) (ε : ℝ), 0 < ε ∧ ∀ δ > (0:ℝ), ∀ m : ℕ,
      ∃ (y : Point × Point) (n : ℕ), m ≤ n ∧ dist y (x,x) < δ ∧
        ε ≤ dist (regular z (F n) i j (x,x)) (regular z (F n) i j y) := by
  simp only [ControlledAt,Metric.equicontinuousAt_iff] at h
  push_neg at h
  obtain ⟨i,j,x,ε,hε,h⟩ := h
  refine ⟨i,j,x,ε,hε,fun δ hδ m => ?_⟩
  have ev : ∀ᶠ y in 𝓝 (x,x), ∀ n : Fin m,
      dist (regular z (F n) i j (x,x)) (regular z (F n) i j y) < ε := by
    apply eventually_all.mpr
    intro n
    filter_upwards [Metric.tendsto_nhds.mp
      ((regular_continuous z (F n) i j).continuousAt (x := (x,x))).tendsto ε hε] with y hy
    rwa [dist_comm]
  obtain ⟨r,hr,hb⟩ := Metric.eventually_nhds_iff_ball.mp ev
  obtain ⟨y,hy,n,hn⟩ := h (min δ r) (lt_min hδ hr)
  refine ⟨y,n,?_,(lt_min_iff.mp hy).1,hn⟩
  by_contra! hm
  exact hn.not_gt (hb y (lt_min_iff.mp hy).2 ⟨n,hm⟩)

#print axioms graph_iff
#print axioms constrained_zero
#print axioms probe_uncontrolled
#print axioms single_fast
#print axioms escape
end ADM.Quantum.KernelControl
