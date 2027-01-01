import SliceHypersurface

/-! # No residual embedding dependence on a connected component -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {f : Frame} {S : Finset X} {A : Surface} {F H : Surface → E}
  {Y Z : ℝ → Surface} {U W : Surface → Surface}
  {N M : X → ℝ} {B C : X → X}

variable {d : Surface} {h : ℝ} {Φ : ↥(domain f S E)}

/-- The simultaneous kernel, before quotienting by restriction to a
component. All lapse and shift germs enter, on one and the same domain. -/
def Solution (h : ℝ) (Φ : ↥(domain f S E)) : Prop :=
  ∀ {N : X → ℝ} {B : X → X} (hn : Regular S ℝ N) (hb : Regular S X B),
    generator E h (Direction.deform f hn hb) Φ = 0

theorem Solution.constant (f : Frame) (S : Finset X) (h : ℝ) (v : E) :
    Solution h (⟨fun _ => v,Test.const f S v⟩ : ↥(domain f S E)) := by
  intro N B hn hb
  apply Subtype.ext
  funext A
  change (-Complex.I * (h:ℂ)) • delta f S (deform f N B) (fun _ => v) A = 0
  by_cases hg : Good f S A
  · rw [delta_at hg,vary,deriv_const',smul_zero]
  · rw [delta_off hg,smul_zero]

theorem Solution.annihilate (hs : Solution h Φ) (hh : h ≠ 0)
    (hg : Good f S A) (hd : Regular S V d) : vary Φ.val A d = 0 := by
  have ht : Test f S Φ.val := Φ.property
  rw [← ht.germs hg (hg.deform (hg.lapseOf hd) (hg.shiftOf hd)) hd (fun _ hx => hg.span d hx)]
  have hz := congrArg (fun Ψ : ↥(domain f S E) => Ψ.val A)
    (hs (hg.lapseOf hd) (hg.shiftOf hd))
  change (-Complex.I * (h:ℂ)) • delta f S
    (deform f (lapseOf f A d) (shiftOf f A d)) Φ.val A = 0 at hz
  rw [delta_at hg] at hz
  exact (smul_eq_zero.mp hz).resolve_left (mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero)
    (Complex.ofReal_ne_zero.mpr hh))

theorem Solution.iff_vary (hh : h ≠ 0) :
    Solution h Φ ↔ ∀ {A d}, Good f S A → Regular S V d → vary Φ.val A d = 0 := by
  refine ⟨fun hs _ _ => hs.annihilate hh,?_⟩
  intro hv N B hn hb
  apply Subtype.ext
  funext A
  change (-Complex.I * (h:ℂ)) • delta f S (deform f N B) Φ.val A = 0
  by_cases hg : Good f S A
  · rw [delta_at hg,hv hg (hg.deform hn hb),smul_zero]
  · rw [delta_off hg,smul_zero]

/-- A regular path between two admissible surfaces. It may reverse course,
and it need only be smooth near the finitely many labels of the domain. -/
def Step (f : Frame) (S : Finset X) (A D : Surface) : Prop :=
  ∃ (Y : ℝ → Surface) (r t : ℝ), Y r = A ∧ Y t = D ∧
    ∀ s ∈ uIcc r t, Plot S Y s ∧ Good f S (Y s)

def Connected (f : Frame) (S : Finset X) := Relation.EqvGen (Step f S)

theorem Solution.step (hs : Solution h Φ) (hh : h ≠ 0)
    {D : Surface} (he : Step f S A D) : Φ.val A = Φ.val D := by
  obtain ⟨Y,r,t,rfl,rfl,hp⟩ := he
  have ht : Test f S Φ.val := Φ.property
  have hd (s : ℝ) (hx : s ∈ uIcc r t) : HasDerivAt (fun r => Φ.val (Y r)) 0 s := by
    obtain ⟨hy,hg⟩ := hp s hx
    exact (ht.speed_at hy hg).congr_deriv (hs.annihilate hh hg hy.velocity)
  have hm := (convex_uIcc r t).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f:=fun r => Φ.val (Y r)) (f':=fun _ => (0:E)) (C:=0)
    (fun s hx => (hd s hx).hasDerivWithinAt) (fun _ _ => norm_zero.le)
    right_mem_uIcc left_mem_uIcc
  exact sub_eq_zero.mp (by simpa using hm)

theorem Solution.connected (hs : Solution h Φ) (hh : h ≠ 0)
    {D : Surface} (he : Connected f S A D) : Φ.val A = Φ.val D := by
  induction he with
  | rel _ _ he => exact hs.step hh he
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih jh => exact ih.trans jh
#print axioms Solution.constant
#print axioms Solution.annihilate
#print axioms Solution.iff_vary
#print axioms Solution.step
#print axioms Solution.connected

end ADM.Slice
