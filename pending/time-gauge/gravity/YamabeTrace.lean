import YamabeHelix

/-! A relative tensor test of conformal shape for a path with both shift
and normal drift. The two arguments may have different lapse profiles. -/
noncomputable section
namespace ADM.Quantum.Yamabe
open TorusSpace Wheeler HJ
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
open Half (Positive)
open Filter
open scoped Topology

open ShapeTime (MovingAt drift_eq scale scale_project)

def comparison (y z : Q) := pair (g y).b (g z).q

theorem comparison_self (z : Q) : comparison z z = 3 := by
  rw [comparison,pair_comm,(g z).trace_dim]

private theorem sum_variation {F : I → ℝ → R} {d : I → R} (h : ∀ i, Variation (F i) (d i)) :
    Variation (fun t => ∑ i, F i t) (∑ i, d i) := by
  simpa only [Fin.sum_univ_three] using ((h 0).add (h 1)).add (h 2)

private theorem pair_variation {F G : ℝ → Tensor R} {d e : Tensor R} {t : ℝ}
    (h : ∀ i j, Variation (fun a => F (t+a) i j) (d i j))
    (k : ∀ i j, Variation (fun a => G (t+a) i j) (e i j)) :
    Variation (fun a => pair (F (t+a)) (G (t+a))) (pair d (G t) + pair (F t) e) := by
  have u (i j : I) := (h i j).mul (k i j)
  simp only [add_zero] at u
  simp only [pair,← Finset.sum_add_distrib]
  exact sum_variation (fun i => sum_variation (u i))

variable {Z Y : ℝ → Q} {c d t : ℝ} {N Lp : R} {X : Vec R}

theorem moving_q (h : MovingAt Z c N X t) (i j : I) :
    Variation (fun a => (g (Z (t+a))).q i j)
      ((lie chart X (g (Z t)).q + ((-c/2:ℝ) • N) • (g (Z t)).q) i j) := by
  have e := h.read (metric.q i j)
  rw [velocity_q,tangent_X,project_pack _ (Symbol.v_sym _ _ _),unpack_pack,
    drift_eq,velocity_q,scale_project] at e
  exact e

theorem moving_b (h : MovingAt Z c N X t) (i j : I) :
    Variation (fun a => (g (Z (t+a))).b i j)
      ((up chart X (g (Z t)).b - ((-c/2:ℝ) • N) • (g (Z t)).b) i j) := by
  have e (v : Fields J) : region.velocity (Z t) (metric.b i j) v =
      (-both (g (Z t)).b (unpack (project region.flip v)).1) i j :=
    congrArg Prod.snd (congrFun (congrFun
      ((region.prolong (Z t) v).inverse_j metric (g (Z t)) (metric_prolongation (Z t) v)
        (read_b (Z t))) i) j)
  have a := h.read (metric.b i j)
  rw [e,tangent_X,project_pack _ (Symbol.v_sym _ _ _),unpack_pack,
    drift_eq,e,scale_project,scale,unpack_pack,Invariant.raised] at a
  rw [← (g (Z t)).inv_rate,sub_eq_add_neg]
  simpa only [read_b,Metric.shiftT,Symbol.v,Pi.add_apply] using a

theorem moving_comparison (h : MovingAt Y c N X t) (k : MovingAt Z d Lp X t) :
    Variation (fun a => comparison (Y (t+a)) (Z (t+a)))
      (chart.dir X (comparison (Y t) (Z t)) +
        (((-d/2:ℝ) • Lp) - ((-c/2:ℝ) • N)) * comparison (Y t) (Z t)) := by
  have e := pair_variation (F:=fun a => (g (Y a)).b) (G:=fun a => (g (Z a)).q)
    (t:=t) (moving_b h) (moving_q k)
  rw [sub_pair,scale_pair,pair_add,pair_mul] at e
  unfold comparison
  rw [← up_lie,sub_mul]
  convert e using 1
  abel

#print axioms moving_q
#print axioms moving_b
#print axioms moving_comparison
end ADM.Quantum.Yamabe
