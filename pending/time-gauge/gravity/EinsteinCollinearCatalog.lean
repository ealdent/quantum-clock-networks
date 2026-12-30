import EinsteinCollinearSelection
import DeSitterBurstOrder

/-! # Completeness of the ordered catalog for spatial cubic TT vertices -/
noncomputable section
namespace ADM.Quantum.EinsteinVertex
open TorusSpace Filter Finset LatticeTT
open scoped Topology
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2200
set_option maxHeartbeats 1500000

namespace Collinear

open HJ.Flow.DeSitter.Torus
open TensorForm (Ray forward_ne Forward)

theorem forward_sum {p q : Lattice} (hp : Forward p) (hq : Forward q) :
    Forward (p+q) := by
  simp only [Forward,Pi.add_apply] at *
  omega

theorem forward_related (p q r : Ray) (h : Related p.val q.val r.val) :
    p.val + q.val = r.val ∨ p.val + r.val = q.val ∨ q.val + r.val = p.val := by
  rcases h with h | h
  · exact (forward_ne (forward_sum (forward_sum p.property q.property) r.property) h).elim
  · exact h

theorem orient_support (e : Catalog) (g : Triad) :
    (Burst.orient e g).val.support = g.support := by
  rw [Burst.orient]
  split
  · rfl
  · exact Finset.insert_comm _ _ _

theorem support_sum (g : Triad) :
    ∑ x ∈ g.support, x.1.val = g.d.1.val + g.d.1.val := by
  have ab : g.a ≠ g.b := fun h => g.ab (congrArg Prod.fst h)
  have ad : g.a ≠ g.d := fun h => g.ad (congrArg Prod.fst h)
  have bd : g.b ≠ g.d := fun h => g.bd (congrArg Prod.fst h)
  rw [Triad.support,sum_insert (by simp [ab,ad]),sum_pair bd,← add_assoc,g.sum]

theorem support_injective (e : Catalog) :
    Function.Injective (fun g : Ordered e => g.val.support) := by
  intro g f h
  change g.val.support = f.val.support at h
  have sum := support_sum g.val
  rw [h,support_sum] at sum
  have hd : g.val.d.1 = f.val.d.1 := by
    apply Subtype.ext
    funext i
    have hi := congrFun sum i
    simp only [Pi.add_apply] at hi
    omega
  have mem : ∀ x ∈ g.val.support, x = f.val.a ∨ x = f.val.b ∨ x = f.val.d := by
    rw [h,Triad.support]
    simp
  have hd' : g.val.d = f.val.d := by
    rcases mem g.val.d (by simp [Triad.support]) with w|w|w
    · exact (f.val.ad ((congrArg Prod.fst w).symm.trans hd)).elim
    · exact (f.val.bd ((congrArg Prod.fst w).symm.trans hd)).elim
    · exact w
  have ha := mem g.val.a (by simp [Triad.support])
  have hb := mem g.val.b (by simp [Triad.support])
  have hap := ha.imp_right (fun w => w.resolve_right (fun v => g.val.ad (congrArg Prod.fst (v.trans hd'.symm))))
  have hbp := hb.imp_right (fun w => w.resolve_right (fun v => g.val.bd (congrArg Prod.fst (v.trans hd'.symm))))
  have hg := g.property
  have hf := f.property
  rcases hap with ha|ha <;> rcases hbp with hb|hb
  · exact (g.val.ab (congrArg Prod.fst (ha.trans hb.symm))).elim
  · exact Burst.ordered_ext e ha hb hd'
  · rw [ha,hb] at hg; exact (asymm hg hf).elim
  · exact (g.val.ab (congrArg Prod.fst (ha.trans hb.symm))).elim

theorem cover (e : Catalog) {x y z : Site}
    (ab : x.1 ≠ y.1) (ad : x.1 ≠ z.1) (bd : y.1 ≠ z.1)
    (h : Related x.1.val y.1.val z.1.val) :
    ∃! g : Ordered e, g.val.support = {x,y,z} := by
  suffices ∃ g : Triad, g.support = {x,y,z} by
    obtain ⟨g,hg⟩ := this
    have t := (orient_support e g).trans hg
    exact ⟨Burst.orient e g,t,fun f hf => support_injective e (hf.trans t.symm)⟩
  rcases forward_related x.1 y.1 z.1 h with d|d|d
  · exact ⟨⟨x,y,z,ab,ad,bd,d⟩,rfl⟩
  · refine ⟨⟨x,z,y,ad,ab,bd.symm,d⟩,?_⟩
    change ({x,z,y}:Finset Site) = _
    ext t; simp only [Finset.mem_insert,Finset.mem_singleton]; tauto
  · refine ⟨⟨y,z,x,bd,ab.symm,ad.symm,d⟩,?_⟩
    change ({y,z,x}:Finset Site) = _
    ext t; simp only [Finset.mem_insert,Finset.mem_singleton]; tauto

theorem vertex_distinct {x y z : Site} {A B C : Tensor ℝ} {a b c : ℝ}
    (ha : TT x.1.val A) (hb : TT y.1.val B) (hc : TT z.1.val C)
    (hv : vertex (tensor x.1.val A a) (tensor y.1.val B b) (tensor z.1.val C c) ≠ 0) :
    x.1 ≠ y.1 ∧ x.1 ≠ z.1 ∧ y.1 ≠ z.1 := by
  have hx := forward_ne x.1.property
  have hy := forward_ne y.1.property
  have hz := forward_ne z.1.property
  refine ⟨fun h => hv ?_, fun h => hv ?_, fun h => hv ?_⟩
  · exact vertex_repeat hx hy hz ha hb hc a b c (.inl (congrArg Subtype.val h))
  · rw [vertex_cycle,vertex_cycle]
    exact vertex_repeat hz hx hy hc ha hb c a b (.inl (congrArg Subtype.val h.symm))
  · rw [vertex_cycle]
    exact vertex_repeat hy hz hx hb hc ha b c a (.inl (congrArg Subtype.val h))

/-- For arbitrary TT polarizations on the given sites, a nonzero vertex
determines a unique member of the ordered catalog carrying those sites. -/
theorem vertex_ordered (e : Catalog) (x y z : Site) {A B C : Tensor ℝ} {a b c : ℝ}
    (ha : TT x.1.val A) (hb : TT y.1.val B) (hc : TT z.1.val C)
    (hv : vertex (tensor x.1.val A a) (tensor y.1.val B b) (tensor z.1.val C c) ≠ 0) :
    ∃! g : Ordered e, g.val.support = {x,y,z} := by
  obtain ⟨ab,ad,bd⟩ := vertex_distinct (x:=x) (y:=y) (z:=z) ha hb hc hv
  exact cover e ab ad bd (vertex_related hv)

#print axioms support_injective
#print axioms vertex_distinct
#print axioms vertex_ordered
end Collinear
end ADM.Quantum.EinsteinVertex
