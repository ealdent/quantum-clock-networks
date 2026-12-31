import LapseMatchNextProjection

/-! # Real orthogonal splitting of both signed flux and measured signal -/
noncomputable section
namespace ADM.LapseShell.Dual.Split
open Filter Set Torus TorusSpace Phase Quantum MeasureTheory Finset
open scoped Real Topology InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000
set_option maxRecDepth 3500


variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  (T : E →+ E) (J : Cut E) (s : Array 1 E)

def both (x : Two E) : Two E := (T x.1,T x.2)

def view (s : Array 1 E) : Array 1 E where
  mark k := both T (s.mark k)
  unit k := both T (s.unit k)
  back k := both T (s.back k)
  up k i := both T (s.up k i)
  down k i := both T (s.down k i)

theorem keep_power (x : Two E) : power (both J.keep x) ≤ power x :=
  add_le_add (pow_le_pow_left₀ (norm_nonneg _) (J.keep_le x.1) 2)
    (pow_le_pow_left₀ (norm_nonneg _) (J.keep_le x.2) 2)

theorem split_pair (x y : Two E) : pairing (both J.keep x) (both J.keep y) +
    pairing (both J.drop x) (both J.drop y) = pairing x y := by
  simp only [pairing,both]
  linarith only [J.pair x.1 y.1,J.pair x.2 y.2]

theorem split_edge (k : Index 1) :
    (view J.keep s).skew k 0 + (view J.drop s).skew k 0 = s.skew k 0 := by
  simp only [Array.skew,view,flux]
  linarith only [split_pair J (s.unit (next k 0)) (s.up k 0),split_pair J (s.down k 0) (s.unit k)]

theorem split_flux (N : ℕ) :
    Band.fluxSum (view J.keep s) N + Band.fluxSum (view J.drop s) N = Band.fluxSum s N := by
  simp only [Band.fluxSum,← sum_add_distrib,← add_div,split_edge]

variable {S : Type} [CommRing S] (t : Cayley 1 S) (u : Study S E)

def cross (u : Study S E) (l m p q : S) :=
  realPair (T (u.hit l p)) (T (u.hit m q)) - realPair (T (u.hit m p)) (T (u.hit l q))

theorem cross_edge (k : Index 1) :
    (view T (t.table u)).skew k 0 =
    cross T u t.L (t.M 0) (t.w.s k) (t.w.c k) +
    cross T u t.L (t.M 0) (t.w.s k) (t.w.c (next k 0)) +
    cross T u t.L (t.M 0) (t.w.s (next k 0)) (t.w.c k) +
    cross T u t.L (t.M 0) (t.w.s (next k 0)) (t.w.c (next k 0)) := by
  simp only [Array.skew,view,both,Cayley.table,Cayley.unit,Cayley.edge,flux,pairing,cross,realPair,
    Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub,map_add,map_sub,inner_add_left,
    inner_sub_left,inner_add_right,inner_sub_right,Complex.add_re,Complex.sub_re]
  have h (p q : S) : (⟪T (u.hit t.L p),T (u.hit (t.M 0) q)⟫_ℂ).re =
      (⟪T (u.hit (t.M 0) q),T (u.hit t.L p)⟫_ℂ).re := flip _ _
  simp only [h]
  ring

theorem cut_defect (k : Index 1) :
    (view T (t.table u)).defect k 0 = 2 * power (both T (t.edge u k 0)) := by
  have hh (x y : Two E) : both T (x-y) = both T x - both T y := by
    simp only [both,Prod.fst_sub,Prod.snd_sub,map_sub]
    rfl
  simp only [Array.defect,view,Cayley.table,← hh,sub_sub_cancel,add_sub_cancel_left,two_mul]

variable {l m : R} (P : Patch l m) (v : Study R E)

theorem patch_cross (p q : R) :
    cross T (pulled P v) P.turn.L (P.turn.M 0) p q = cross T v l m (P.w*p) (P.w*q) := by
  rw [cross,show P.turn.L = 1 from rfl,show P.turn.M 0 = P.b from rfl]
  simp only [Study.hit,primary,secondary]
  rfl

theorem patch_edge (n : ℕ) :
    (view T (P.probes v)).skew (ray n) 0 =
    cross T v l m (P.S n) (P.C n) + cross T v l m (P.S n) (P.C (n+1)) +
    cross T v l m (P.S (n+1)) (P.C n) + cross T v l m (P.S (n+1)) (P.C (n+1)) := by
  rw [Patch.probes,cross_edge,ray_step,patch_cross,patch_cross,patch_cross,patch_cross]
  rfl

theorem same_signal (h : ∀ p, J.drop (v.F p v.ψ.val) = 0) (n : ℕ) :
    Band.signal (view J.keep (P.probes v)) n = Band.signal (P.probes v) n := by
  let x := (P.probes v).mark (ray n)
  have hz : both J.drop x = 0 := Prod.ext (h (P.C n)) (h (P.S n))
  let y := (P.probes v).unit (ray n) - (P.probes v).back (ray n)
  have he := split_pair J y x
  rw [hz,show pairing (both J.drop y) 0 = 0 by simp [pairing,realPair],add_zero] at he
  simp only [y,x,both,Prod.fst_sub,Prod.snd_sub,map_sub] at he
  exact congrArg abs he

#print axioms keep_power
#print axioms split_pair
#print axioms split_edge
#print axioms split_flux
#print axioms cross_edge
#print axioms cut_defect
#print axioms patch_cross
#print axioms patch_edge
#print axioms same_signal

end ADM.LapseShell.Dual.Split
