import ModularTime.BackPolar

noncomputable section
namespace ModularTime.ReturnTest
open Set Filter Submodule
open scoped InnerProductSpace ComplexConjugate Topology

def Nonzero (f : Table) := ∀ n, f (List.replicate n (0:ℝ)) ≠ 0
def Pivot (f : Table) (n : ℕ) := ∃ w : Word, w.length=n ∧ area (f w) (f w.dropLast) ≠ 0
def Copies (f : Table) := ∀ t w, f (t::t::w) = f (t::w)


variable {f g : Table} {m n : ℕ}

theorem begin_real (a : Regular f m) (b : Varies g m) (e : Readings f g m)
    (p : Nonzero f) (prev : Agree f g n) (real : RealThrough f n) (le : n+1 ≤ m)
    (w : Word) (hw : w.length=n+1) : (f w).re = (g w).re := by
  obtain ⟨r,hr,h0,h1⟩ := segment (List.replicate (n+1) 0) w (by simp [hw])
  rw [List.length_replicate] at hr
  have lo := hr.le.trans le
  have h := a r.tail (by simp only [List.length_tail]; omega)
  simp only [at_tail] at h
  have nz : f (atTime r 0).tail ≠ 0 := by
    rw [h0,List.replicate_succ,List.tail_cons]
    exact p n
  rw [← h1]
  refine cancel_line h nz (Complex.continuous_re.comp (a r lo).continuous)
    (Complex.continuous_re.comp (b r lo)) (fun t ht => ?_) 1
  exact real_fix (e.forward prev (w:=atTime r t) (by simp [hr]) le)
    (real _ (by simp [hr])) ht

theorem more_real (a : Regular f m) (b : Varies g m) (e : Readings f g m)
    (p : Nonzero f) (prev : Agree f g n) (real : RealThrough f (n+1)) (le : n+1 ≤ m) :
    Agree f g (n+1) := by
  intro w hw
  rcases lt_or_eq_of_le hw with lt|len
  · exact prev w (by omega)
  have hr := begin_real a b e p prev (fun v hv => real v (by omega)) le w len
  apply Complex.ext hr
  have ht := im_sq (e.yes w (hw.trans le)) hr
  rw [real w hw,zero_pow (by decide : 2 ≠ 0)] at ht
  exact (real w hw).trans (sq_eq_zero_iff.mp ht.symm).symm

theorem first_pivot (a : Regular f m) (p : Nonzero f) (real : RealThrough f n)
    (later : ¬ RealThrough f (n+1)) (le : n+1 ≤ m) : Pivot f (n+1) := by
  unfold RealThrough at later
  push Not at later
  obtain ⟨w,hlo,hn⟩ := later
  have hw : w.length=n+1 := by
    by_contra h
    exact hn (real w (by omega))
  obtain ⟨r,hr,h0,h1⟩ := segment (List.replicate (n+1) 0) w (by simp [hw])
  rw [List.length_replicate] at hr
  have h := a r.dropLast (by simp only [List.length_dropLast]; omega)
  simp only [at_drop] at h
  have nz : f (atTime r 0).dropLast ≠ 0 := by
    rw [h0,List.dropLast_replicate]
    exact p n
  obtain ⟨t,ht,hnz⟩ := choose_nonzero h nz (im_line (a r (hr.le.trans le))).continuous
    (by simpa [h1] using hn)
  have hi := real (atTime r t).dropLast (by simp [hr])
  have hx : (f (atTime r t).dropLast).re ≠ 0 := fun h' => ht (Complex.ext h' hi)
  refine ⟨atTime r t,by simp [hr],?_⟩
  simpa [area,hi] using mul_ne_zero hnz hx

end ModularTime.ReturnTest

