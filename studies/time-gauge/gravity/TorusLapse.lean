import TorusLapseBounds
import LatticeChartOrbit

/-! # The normalized small-data metric gauge respects spatial translations -/
noncomputable section
namespace ADM.Quantum.TorusLapse
open TorusSpace Filter
open LocalHessian (sine cosine)
open LatticeTT (Lattice freqSq tensor removed radial)
open LatticeLift (div_add tensor_trace tensor_div)
open LatticeChart
open LatticeGauge (strain strain_entry)
open LatticeAtlas (Free)
open scoped Topology
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 930000


def move (a : Point) (X : Vec R) : Vec R := fun i => translate a (X i)

theorem shift_sum (a : Point) (f : I → R) :
    translate a (∑ i, f i) = ∑ i, translate a (f i) := by
  apply eval_ext
  intro x
  simp only [eval_translate,map_sum]

theorem shift_free {A : Tensor R} (a : Point) (h : Free A) : Free (shifted a A) := by
  refine ⟨fun i j => congrArg (translate a) (h.sym i j),?_,?_⟩
  · have e : pair delta (shifted a A) = translate a (pair delta A) := by
      rw [pair_delta,pair_delta,diag,diag,shift_sum]
      rfl
    rw [e,h.trace]
    rfl
  · funext j
    have e : divT chart (shifted a A) j = translate a (divT chart A j) := by
      simp only [divT,shifted,d_translate,shift_sum]
    rw [e,h.div]
    rfl

theorem shift_cap {A : Tensor R} {n : ℝ} (ha : ∀ x, Cap x A n) (a : Point) :
    ∀ x, Cap x (shifted a A) n := fun x i j => ha (x+a) i j

theorem shift_lie (a : Point) (X : Vec R) (A : Tensor R) :
    shifted a (lie chart X A) = lie chart (move a X) (shifted a A) := by
  funext i j
  simp only [lie,shifted,move,shift_sum,d_translate,translate_mul,translate_add]

theorem shift_tangent (a : Point) (c : ℝ) (h B : Tensor R) (N : R) (X : Vec R) :
    shifted a (tangent c h B N X) =
      tangent c (shifted a h) (shifted a B) (translate a N) (move a X) := by
  have e (A : Tensor R) : shifted a (N • A) = translate a N • shifted a A := rfl
  simp only [tangent,shifted_sub,shifted_add,shifted_scale,shifted_delta,shift_lie,e]

variable {h B : Tensor R} {n c : ℝ} {N N' : R} {X X' : Vec R}

/-- The normalized gauge has zero average shift. No assumption on
its spectrum or on the spectrum of a competing solution is made. -/
structure Gauge (c : ℝ) (h B : Tensor R) (N : R) (X : Vec R) : Prop where
  free : Free (tangent c h B N X)
  mean : ∀ i, avg (X i) = 0

theorem Gauge.translate (hu : Gauge c h B N X) (a : Point) :
    Gauge c (shifted a h) (shifted a B) (TorusSpace.translate a N) (move a X) := by
  refine ⟨by rw [← shift_tangent]; exact shift_free a hu.free,?_⟩
  intro i
  rw [move,avg_translate,hu.mean]

theorem covariant (hc : c ≠ 0) (hh : Free h) (hn : 0 ≤ n) (hs : 297*n < 1)
    (ha : ∀ x, Cap x h n) (hz : ∀ x, Cap x (h + (-2/c:ℝ) • B) n)
    (hu : Gauge c h B N X) (a : Point) (hv : Gauge c (shifted a h) (shifted a B) N' X') :
    N' = translate a N ∧ X' = move a X := by
  have hu' := hu.translate a
  have hz' := shift_cap hz a
  rw [shifted_add,shifted_scale] at hz'
  exact normalize (shift_free a hh) hc hn hs (shift_cap ha a) hz' hu'.free hv.free
    fun j => (hv.mean j).trans (hu'.mean j).symm

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Jointly smooth lapse and shift with a fixed lapse sign. At each
parameter they give the unique normalized gauge among all smooth
competitors, equivariantly on every pair of translated inputs. -/
theorem gauge {h B : Mat E} {ε : ℝ} (hc : c ≠ 0) (he : 0 < ε) (hs : ε ≤ 1/1000)
    (hh : Mcost h ε) (hd : ∀ l i j, Cost (fun s => chart.d l (h s i j)) ε)
    (hy : Mcost ((-4/c : ℝ) • B) ε) (hz : Mcost (h + (-2/c : ℝ) • B) ε)
    (sh : ∀ s, Free (h s)) (sb : ∀ s, Sym (B s)) :
    ∃ (f : Family E) (X : E → Vec R), Bounded f X (96*ε) ∧
      (∀ s, (∀ x, c * eval x (lapse c (f s)) < 0) ∧
        Gauge c (h s) (B s) (lapse c (f s)) (X s)) ∧
      (∀ s N' X', Gauge c (h s) (B s) N' X' → N' = lapse c (f s) ∧ X' = X s) ∧
      ∀ s t a, h t = shifted a (h s) → B t = shifted a (B s) →
        lapse c (f t) = translate a (lapse c (f s)) ∧ X t = move a (X s) := by
  obtain ⟨f,X,hf,ht⟩ := physical hc he hs hh hd hy hz (fun s => (sh s).sym) sb
  have hu (s : E) : Gauge c (h s) (B s) (lapse c (f s)) (X s) := ⟨(ht s).2,hf.mean s⟩
  have ha (s : E) : ∀ x, Cap x (h s) ε := fun x i j => (hh i j).eval s x
  have hb (s : E) : ∀ x, Cap x (h s + (-2/c:ℝ) • B s) ε := fun x i j => (hz i j).eval s x
  have he' : 297*ε < 1 := by linarith
  refine ⟨f,X,hf,fun s => ⟨(ht s).1,hu s⟩,?_,?_⟩
  · intro s N' X' h'
    exact normalize (sh s) hc he.le he' (ha s) (hb s) (hu s).free h'.free
      fun j => (h'.mean j).trans ((hu s).mean j).symm
  · intro s t a eh eb
    have hv := hu t
    rw [eh,eb] at hv
    exact covariant hc (sh s) he.le he' (ha s) (hb s) (hu s) a hv

end

#print axioms covariant
#print axioms gauge
end ADM.Quantum.TorusLapse
