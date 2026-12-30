import ModularTime.DateMatrix

noncomputable section
namespace ModularTime.Words
variable {A : Type*} [Ring A] {S : Set A} {a b : A} {m n i j : ℕ}

open Finset
variable {D F : Type*} [Fintype D] [DecidableEq D] [Fintype F] [DecidableEq F]

def Simple (E : D → ℝ) (g : D) := ∀ i, i ≠ g → E g < E i

theorem excited_terms (E : D → ℝ) (g : D) (X Y : Mat D) (t : ℝ) :
    residual (date E) (readAt g) X Y t =
      ∑ i ∈ univ.erase g, (X g i * Y i g) * osc (E i-E g) t := by
  change (date E t X * Y) g g - X g g*Y g g = _
  rw [Matrix.mul_apply,← add_sum_erase _ _ (mem_univ g)]
  simp only [dated,sub_self,show osc 0 t = 1 by simp [osc],one_mul,
    add_sub_cancel_left]
  refine sum_congr rfl (fun i _ => ?_)
  ring

theorem simple_vacuum {E : D → ℝ} {g : D} (p : Simple E g) :
    Vacuum (date E) (readAt g) where
  stationary := at_rest E g
  spectrum x y := by
    rw [funext (excited_terms E g x y)]
    apply high_sum (univ.erase g) (fun i t => (x g i * y i g)*osc (E i-E g) t)
    intro i h
    exact line (sub_pos.mpr (p i (mem_erase.mp h).1)) _

abbrev together (E : D → ℝ) (L : F → ℝ) (t : ℝ) :=
  RingHom.prodMap (date E t) (date L t)

def book (X : Mat D) (Y : Mat F) (E : D → ℝ) (L : F → ℝ) :=
  Set.range (fun t => (date E t X, date L t Y))

theorem closed_book (X : Mat D) (Y : Mat F) (E : D → ℝ) (L : F → ℝ)
    (s : ℝ) (x : Mat D × Mat F) (h : x ∈ book X Y E L) :
    together E L s x ∈ book X Y E L := by
  obtain ⟨t,rfl⟩ := h
  exact ⟨s+t,Prod.ext (date_add E X s t).symm (date_add L Y s t).symm⟩

/-- Different dimensions, spectra, projections, degeneracies above the
ground, or choices of basis are permitted. The data are paired by date. -/
theorem finite_records {E : D → ℝ} {L : F → ℝ} {g : D} {f : F}
    (p : Simple E g) (q : Simple L f) (X : Mat D) (Y : Mat F)
    (data : ∀ k ≤ n, ∀ z, Outcome (book X Y E L) k z → z.1 g g = z.2 f f)
    {z : Mat D × Mat F} (e : m ≤ n) (h : Word (book X Y E L) m z) :
    z.1 g g = z.2 f f := by
  let a := (readAt g).comp (RingHom.fst (Mat D) (Mat F)).toAddMonoidHom
  let b := (readAt f).comp (RingHom.snd (Mat D) (Mat F)).toAddMonoidHom
  have u : Vacuum (together E L) a := by
    exact ⟨fun x y => (simple_vacuum p).stationary x.1 y.1,
           fun x y => (simple_vacuum p).spectrum x.1 y.1⟩
  have v : Vacuum (together E L) b := by
    exact ⟨fun x y => (simple_vacuum q).stationary x.2 y.2,
           fun x y => (simple_vacuum q).spectrum x.2 y.2⟩
  exact lueders u v (fun z => Prod.ext (date_zero E z.1) (date_zero L z.2))
    (closed_book X Y E L) data e h
end ModularTime.Words
