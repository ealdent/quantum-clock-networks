import SliceLorentzSplit

/-! # Oriented spacelike immersions from the ambient metric -/
noncomputable section
namespace ADM.Slice.Lorentz
open Filter Set
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1100000

variable {g : Metric} {O : Set V} {z : Jet} {n : V}

/-- Exact decomposition of the ambient direction into lapse and shift. -/
theorem time_split {T : V → V} (hl : 0 < lengthSq g T z) :
    T z.1 = Real.sqrt (lengthSq g T z) • normal g T z + z.2 (parallel g z (T z.1)) := by
  rw [normal,smul_inv_smul₀ (Real.sqrt_pos.mpr hl).ne',residual,sub_add_cancel]

theorem orientation {T : V → V} (hq : Spacelike g z) (hl : 0 < lengthSq g T z) :
    g z.1 (normal g T z) (T z.1) = -Real.sqrt (lengthSq g T z) := by
  have he := congrArg (g z.1 (normal g T z)) (time_split hl)
  rwa [map_add,map_smul,unit hl,orth hq,smul_eq_mul,mul_neg,mul_one,add_zero] at he

/-- Membership needs only an algebraic witness at one jet. Signed orientation
    relative to the chosen time direction fixes the normal uniquely. -/
theorem locus_iff (T : V → V) :
    z ∈ locus g O T ↔ z.1 ∈ O ∧ Spacelike g z ∧
      ∃ v : V, g z.1 v v = -1 ∧ (∀ x, g z.1 v (z.2 x) = 0) ∧ g z.1 v (T z.1) < 0 := by
  constructor
  · rintro ⟨hp,hq,hl⟩
    refine ⟨hp,hq,normal g T z,unit hl,orth hq T,?_⟩
    rw [orientation hq hl]
    exact neg_neg_of_pos (Real.sqrt_pos.mpr hl)
  · rintro ⟨hp,hq,v,hu,hn,ht⟩
    refine ⟨hp,hq,?_⟩
    rw [length_eq hq hu hn]
    exact sq_pos_of_pos (neg_pos.mpr ht)

variable {ho : IsOpen O} {hg : ContDiffOn ℝ ∞ g O}
  {hs : ∀ p ∈ O, ∀ v w : V, g p v w = g p w v}

theorem fromField_mem_of_normal {T : V → V} {hT : ContDiffOn ℝ ∞ T O}
    (hp : z.1 ∈ O) (hq : Spacelike g z)
    (hu : g z.1 n n = -1) (hn : ∀ x, g z.1 n (z.2 x) = 0)
    (ht : g z.1 (T z.1) n < 0) :
    z ∈ (fromField g O T ho hg hs hT).dom :=
  (locus_iff T).mpr ⟨hp,hq,n,hu,hn,(hs _ hp n _).trans_lt ht⟩

theorem fromField_normal_eq {T : V → V} {hT : ContDiffOn ℝ ∞ T O}
    (hp : z.1 ∈ O) (hq : Spacelike g z)
    (hu : g z.1 n n = -1) (hn : ∀ x, g z.1 n (z.2 x) = 0)
    (ht : g z.1 (T z.1) n < 0) :
    (fromField g O T ho hg hs hT).n z = n :=
  normal_eq hq hu hn ((hs _ hp n _).trans_lt ht)

theorem mem_of_normal {T : V} (hp : z.1 ∈ O) (hq : Spacelike g z)
    (hu : g z.1 n n = -1) (hn : ∀ x, g z.1 n (z.2 x) = 0)
    (ht : g z.1 T n < 0) : z ∈ (frame g O T ho hg hs).dom :=
  fromField_mem_of_normal (T:=fun _ => T) hp hq hu hn ht

theorem frame_normal_eq {T : V} (hp : z.1 ∈ O) (hq : Spacelike g z)
    (hu : g z.1 n n = -1) (hn : ∀ x, g z.1 n (z.2 x) = 0)
    (ht : g z.1 T n < 0) : (frame g O T ho hg hs).n z = n :=
  fromField_normal_eq (T:=fun _ => T) hp hq hu hn ht

theorem frame_up_eq {T : V} (hq : Spacelike g z) (l : Cov) (x : X) :
    (frame g O T ho hg hs).up z l = x ↔ ∀ y, l y = g z.1 (z.2 x) (z.2 y) :=
  up_eq hq l x

/-- Every frame in the slice API already provides an actual linear splitting
    into normal time and positive space at each of its immersion jets. -/
theorem splitting (f : Frame) (hz : z ∈ f.dom) :
    Function.Bijective (adapted z (f.n z)) ∧
    ∀ a b, f.g z.1 (adapted z (f.n z) a) (adapted z (f.n z) b) =
      -(a.1 * b.1) + induced f.g z a.2 b.2 :=
  ⟨adapted_bijective (g:=f.g) (f.pos z hz) (f.unit z hz) (f.orth z hz),
    adapted_metric (f.sym z hz) (f.unit z hz) (f.orth z hz)⟩

#print axioms locus_iff
#print axioms mem_of_normal
#print axioms frame_normal_eq
#print axioms splitting

end ADM.Slice.Lorentz
