import TorusShellCritical

/-! # Common-translation tests on the actual raw standing blocks and homogeneous shears -/
noncomputable section
namespace ADM.Quantum.AntiWick.Infinite.Shell
open Filter MeasureTheory Set
open scoped Topology Real BigOperators ComplexConjugate InnerProductSpace ENNReal
open LatticeCharge (Site)
open TorusQuantum (Mode Occ)
open TorusSpace
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1150000

variable {S : Finset Site}


open TorusAtlas.Clip
open LatticeCharge (idx)
open LatticeAtlas (envelope envelope_pos)
variable (b : ScaleTT.Frame) (ρ : TorusQuantum.Width)


def moved (v : Point) (i : Site) (q : Slots) :=
  spin (LocalHessian.phase i.1.val v) (q.2 i)

def closeTo (T : Set Site) (R : ℝ) (v : Point) (u q : Slots) : Prop :=
  (∀ g, (u.1 g - q.1 g)^2 ≤ R^2) ∧
  (∀ i ∈ T, sqLength (u.2 i - moved v i q) ≤ R^2)

/-- The chart is already normalized by the envelope. R = M*a corresponds to
error at most M measured in units of the site clipping radius. A single
translation acts on the position and momentum reference blocks together. -/
def orbitTest (T : Set Site) (R : ℝ) (q p : Slots) : Set Labels :=
  {z | ∃ v : Point, closeTo T R v (rawQ b ρ 1 z) q ∧ closeTo T R v (rawP b ρ 1 z) p}

def confined (T : Set Site) (a : ℝ) := orbitTest b ρ T (a/2) 0 0

def inside (T : Set Site) (a : ℝ) (u : Slots) :=
  (∀ g, (u.1 g)^2 ≤ a^2/4) ∧ (∀ i ∈ T, sqLength (u.2 i) ≤ a^2/4)

theorem confined_iff (T : Set Site) (a : ℝ) (z : Labels) :
    z ∈ confined b ρ T a ↔
      inside T a (rawQ b ρ 1 z) ∧ inside T a (rawP b ρ 1 z) := by
  have hm (v : Point) (i : Site) : moved v i 0 = 0 := by
    funext j
    simp [moved,spin]
  simp [confined,orbitTest,closeTo,hm,inside,show (a/2)^2 = a^2/4 by ring]

theorem confined_all (a : ℝ) (z : Labels) :
    z ∈ confined b ρ univ a ↔ interior a (rawQ b ρ 1 z) ∧ interior a (rawP b ρ 1 z) := by
  simp [confined_iff,inside,TorusAtlas.Clip.interior]

private theorem rawQ_cont : Continuous (rawQ b ρ 1) := by
  unfold rawQ sumLabel diffLabel
  refine Continuous.prodMk (continuous_pi fun _ => by fun_prop)
    (continuous_pi fun _ => continuous_pi fun j => ?_)
  split <;> fun_prop

private theorem rawP_cont : Continuous (rawP b ρ 1) := by
  unfold rawP sumLabel diffLabel
  refine Continuous.prodMk (continuous_pi fun _ => by fun_prop)
    (continuous_pi fun _ => continuous_pi fun j => ?_)
  split <;> fun_prop

private theorem close_closed {Y : Type} [TopologicalSpace Y] (T : Set Site)
    (R : ℝ) {v : Y → Point} (hv : Continuous v) {u : Y → Slots} (hu : Continuous u)
    (q : Slots) : IsClosed {y | closeTo T R (v y) (u y) q} := by
  simp only [closeTo,setOf_and,setOf_forall]
  apply IsClosed.inter
  · refine isClosed_iInter fun g => isClosed_le ?_ continuous_const
    fun_prop
  refine isClosed_iInter fun i => isClosed_iInter fun _ => isClosed_le ?_ continuous_const
  simp [sqLength,moved,spin,LocalHessian.phase]
  fun_prop

/-- Measurability holds even for tests over infinitely many sites. The
translation is quantified over all displacement vectors in real 3-space. -/
theorem orbit_meas (T : Set Site) (R : ℝ) (q p : Slots) :
    MeasurableSet (orbitTest b ρ T R q p) := by
  let B (n : ℕ) := Metric.closedBall (0:Point) (n : ℝ)
  let U (n : ℕ) : Set (Labels × ↥(B n)) := {y |
    closeTo T R y.2.val (rawQ b ρ 1 y.1) q ∧ closeTo T R y.2.val (rawP b ρ 1 y.1) p}
  have he : orbitTest b ρ T R q p = ⋃ n : ℕ, Prod.fst '' U n := by
    ext z
    constructor
    · rintro ⟨v,hv⟩
      obtain ⟨n,hn⟩ := exists_nat_gt ‖v‖
      have hi : v ∈ B n := by simpa [B,Metric.mem_closedBall] using hn.le
      exact mem_iUnion.mpr ⟨n,(z,⟨v,hi⟩),hv,rfl⟩
    intro h
    obtain ⟨n,⟨z',v⟩,hv,he⟩ := mem_iUnion.mp h
    change z' = z at he
    subst z'
    exact ⟨v.val,hv⟩
  rw [he]
  apply MeasurableSet.iUnion
  intro n
  haveI : CompactSpace ↥(B n) := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have hv : Continuous (fun y : Labels × ↥(B n) => y.2.val) :=
    continuous_subtype_val.comp continuous_snd
  apply IsClosed.measurableSet
  apply isClosedMap_fst_of_compactSpace
  exact (close_closed T R hv ((rawQ_cont b ρ).comp continuous_fst) q).inter
    (close_closed T R hv ((rawP_cont b ρ).comp continuous_fst) p)

#print axioms confined_iff
#print axioms orbit_meas


/-- A common rotation preserves the norm of each reference block. -/
theorem sqLength_bound {u d : Plane} {A R : ℝ} (hA : 0 ≤ A) (hR : 0 ≤ R)
    (hd : sqLength d ≤ A^2) (hu : sqLength (u-d) ≤ R^2) : sqLength u ≤ (R+A)^2 := by
  let f : Plane → ℂ := fun w => (w 0 : ℂ) + (w 1:ℂ)*Complex.I
  have hf (w : Plane) : ‖f w‖^2 = sqLength w := by
    rw [Complex.sq_norm]
    simp [f,Complex.normSq_apply,sqLength,sq]
  have hf' : f (u-d) = f u - f d := by simp [f]; ring
  rw [← hf] at hd
  rw [← hf,hf'] at hu
  rw [← hf]
  apply pow_le_pow_left₀ (norm_nonneg _)
  exact (norm_le_norm_sub_add (f u) (f d)).trans
    (add_le_add (le_of_sq_le_sq hu hR) (le_of_sq_le_sq hd hA))

theorem orbit_block {T : Set Site} {R A : ℝ} (hR : 0 ≤ R) (hA : 0 ≤ A)
    {q p : Slots} {z : Labels} (hz : z ∈ orbitTest b ρ T R q p)
    {i : Site} (hi : i ∈ T)
    (hq : sqLength (q.2 i) ≤ A^2) (hp : sqLength (p.2 i) ≤ A^2) :
    sqLength (selected b ρ z i) ≤ (R+A)^2 := by
  obtain ⟨v,hv,hw⟩ := hz
  rw [selected]
  split
  · exact sqLength_bound hA hR (by rw [moved,spin_length]; exact hp) (hw.2 i hi)
  exact sqLength_bound hA hR (by rw [moved,spin_length]; exact hq) (hv.2 i hi)

#print axioms orbit_block

end ADM.Quantum.AntiWick.Infinite.Shell
