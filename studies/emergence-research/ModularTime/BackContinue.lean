import ModularTime.BackSlice

noncomputable section
namespace ModularTime.ReturnTest
open Set Filter Submodule
open scoped InnerProductSpace ComplexConjugate Topology

variable {f g : Table} {m n : ℕ}

def weight (f : Table) (b a : Word) := f a * conj (f b)

theorem Regular.weights (a : Regular f m) (p q : Path)
    (hp : p.length ≤ m) (hq : q.length ≤ m) :
    AnalyticLine (fun t => weight f (atTime p t) (atTime q t)) :=
  (a q hq).mul (conj_line (a p hp))

theorem Regular.whole (a : Regular f m) (p q : Path) (c : Word)
    (le : p.length+c.length+q.length ≤ m) :
    AnalyticLine (fun t => f (join (atTime p t) c (atTime q t))) := by
  simpa only [at_join,at_still] using a (join p (still c) q) (by simpa using le)

theorem Varies.whole (a : Varies f m) (p q : Path) (c : Word)
    (le : p.length+c.length+q.length ≤ m) :
    Continuous (fun t => f (join (atTime p t) c (atTime q t))) := by
  simpa only [at_join,at_still] using a (join p (still c) q) (by simpa using le)

theorem slice (a : Regular f m) (b : Varies g m) (bp : WeightedAnalytic g m)
    (prev : Agree f g n) (ch : Choice f g (n+1)) (le : n+1 ≤ m)
    (u v c x y : Word) (hu : u.length=x.length) (hv : v.length=y.length)
    (h : x.length=y.length) (hl : x.length+c.length+y.length=n+1)
    (hs : x.length≤n) (nw : weight f u v ≠ 0)
    (same : f (join u c v)=g (join u c v)) (ne : (f (join u c v)).im ≠ 0) :
    f (join x c y) = g (join x c y) := by
  obtain ⟨p,hp,hp0,hp1⟩ := segment _ _ hu
  obtain ⟨q,hq,hq0,hq1⟩ := segment _ _ hv
  have ep : p.length+c.length+q.length ≤ m := by omega
  have hb := bp p q c (by omega) ep
  have eq (r : Path) (hr : r.length≤n) (t) : g (atTime r t) = f (atTime r t) :=
    (prev _ (by simpa using hr)).symm
  unfold weighs at hb
  simp only [eq p (by omega),eq q (by omega)] at hb
  have ee := choose_weighted (a.whole p q c ep) (b.whole p q c ep)
    (a.weights p q (by omega) (by omega)) (by simpa only [hp0,hq0] using nw)
    hb (fun t => ch _ (by simp only [join_len,at_len]; omega))
    (by simpa only [hp0,hq0] using same) (by simpa only [hp0,hq0] using ne)
  simpa only [hp1,hq1] using ee

end ModularTime.ReturnTest

