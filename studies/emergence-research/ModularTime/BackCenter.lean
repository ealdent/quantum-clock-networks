import ModularTime.BackContinue

noncomputable section
namespace ModularTime.ReturnTest
open Set Filter Submodule
open scoped InnerProductSpace ComplexConjugate Topology

variable {f g : Table} {m n : ℕ}

theorem center (a : Regular f m) (nz : Nonzero f) (k : ℕ)
    (lo : k+k ≤ n) (hi : n≤k+k+1) (le : n≤m)
    (w : Word) (hw : w.length=n) (ne : (f w).im ≠ 0) :
    ∃ u v c : Word, u.length=k ∧ v.length=k ∧ c.length≤1 ∧
      (join u c v).length=n ∧ weight f u v ≠ 0 ∧ (f (join u c v)).im ≠ 0 := by
  obtain ⟨x,c,y,hx,hy,hc,he⟩ := halves w (k:=k) (by omega) (by omega)
  rw [he] at ne hw
  rw [join_len] at hw
  let z := List.replicate k (0:ℝ)
  have hz : z.length=k := List.length_replicate
  obtain ⟨p,hp,hp0,hp1⟩ := segment z x (hz.trans hx.symm)
  obtain ⟨q,hq,hq0,hq1⟩ := segment z y (hz.trans hy.symm)
  have ep : p.length+c.length+q.length ≤ m := by omega
  have e : weight f (atTime p 0) (atTime q 0) ≠ 0 := by
    rw [hp0,hq0]
    exact mul_ne_zero (nz k) (by simpa only [map_ne_zero] using nz k)
  obtain ⟨t,ht,hn⟩ := choose_nonzero (a.weights p q (by omega) (by omega)) e
    (im_line (a.whole p q c ep)).continuous (by simpa only [hp1,hq1] using ne)
  refine ⟨_,_,_,?_,?_,hc,?_,ht,hn⟩ <;> simp only [join_len,at_len] <;> omega

theorem same_depth (a : Regular f m) (af : Fixed f) (b : Varies g m)
    (bp : WeightedAnalytic g m) (prev : Agree f g n) (ch : Choice f g (n+1))
    (le : n+1 ≤ m) (u v c : Word) (hu : u.length=(n+1)/2)
    (hv : v.length=(n+1)/2) (hc : c.length≤1) (hl : (join u c v).length=n+1)
    (nw : weight f u v ≠ 0) (ne : (f (join u c v)).im ≠ 0)
    (same : f (join u c v) = g (join u c v)) : Agree f g (n+1) := by
  intro w hw
  rcases lt_or_eq_of_le hw with lt|len
  · exact prev w (by omega)
  obtain ⟨x,d,y,hx,hy,_,he⟩ := halves w (k:=(n+1)/2) (by omega) (by omega)
  rw [he] at len ⊢
  rw [join_len] at len
  have hh := hl
  rw [join_len] at hh
  obtain ⟨s,hs⟩ := shift_middle c d (by omega) hc
  have hm := ch.shift af b hl le same s
  have im : (f (moved (join u c v) s)).im ≠ 0 := by rwa [af]
  rw [moved_join,hs] at hm im
  have hW : weight f (moved u s) (moved v s) ≠ 0 := by simpa [weight,af _ _] using nw
  exact slice a b bp prev ch le _ _ _ _ _ (by rw [moved_len]; omega)
    (by rw [moved_len]; omega) (by omega) len (by omega) hW hm im

end ModularTime.ReturnTest

