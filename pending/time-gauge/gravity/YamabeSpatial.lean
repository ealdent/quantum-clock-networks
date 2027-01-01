import YamabeRate

/-! Scalar curvature and volume under actual spatial ADM motions. -/
noncomputable section
namespace ADM.Quantum.Yamabe
open TorusSpace Wheeler HJ
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
open Half (Positive)
open Filter
open scoped Topology

open ShapeTime (MovingAt moving_derivative vector)

theorem ricci_jet (z : Q) (X : Vec R) :
    (region.prolong z ((tangent X).X z)).j metric.ric =
      ((g z).ric, chart.dir X (g z).ric) := by
  let w := (tangent X).X z
  have hq := metric_prolongation z w
  have hb := (region.prolong z w).inverse_j metric (g z) hq (read_b z)
  have hc := (region.prolong z w).connection_j metric (g z)
    (both_sym _ (project_sym w)) hq hb
  have h := (region.prolong z w).pair_j metric.b (ricci region.space metric.G)
  rw [hb,Prolong.ricci_j,hc,ricci_variation _ _ (g z).torsion,jetPair_eq] at h
  have e : both (g z).b (unpack (project region.flip w)).1 = (g z).shiftT X := by
    rw [show w = (tangent X).X z from rfl,tangent_X,project_pack _ (Symbol.v_sym _ _ _),unpack_pack]
    rfl
  have neg {S : Type} [CommRing S] (A B : Tensor S) : pair (-A) B = -pair A B := by simp [pair]
  rw [e,neg,← (g z).ric_rate] at h
  exact h

theorem read_ric (z : Q) : region.read z metric.ric = (g z).ric :=
  congrArg Prod.fst (ricci_jet z 0)

theorem velocity_ric (z : Q) (X : Vec R) :
    region.velocity z metric.ric ((tangent X).X z) = chart.dir X (g z).ric :=
  congrArg Prod.snd (ricci_jet z X)

def Moves (X : ℝ → Vec R) (Z : ℝ → Q) : Prop := ∀ t, MovingAt Z 0 0 (X t) t

def Traces (X : ℝ → Vec R) (x : ℝ → Point) : Prop :=
  ∀ t, HasDerivAt x (-vector (X t) (x t)) t

def Advected (X : ℝ → Vec R) (F : ℝ → R) : Prop :=
  ∀ t, JetVariation (fun s => F (t+s)) (chart.dir (X t) (F t))

variable {Z : ℝ → Q} {X : ℝ → Vec R} {x : ℝ → Point}

theorem drift_zero (z : Q) : ShapeTime.drift 0 0 z = 0 := by
  rw [ShapeTime.drift,mul_zero,zero_smul]

theorem moves_iff : Moves X Z ↔ Advected X (fun t => phi (Z t)) ∧
    ∀ t i j, JetVariation (fun s => (g (Z (t+s))).q i j) (lie chart (X t) (g (Z t)).q i j) := by
  have e (t : ℝ) : project region.flip ((tangent (X t)).X (Z t) + ShapeTime.drift 0 0 (Z t)) =
      pack (Symbol.v (g (Z t)) (phi (Z t)) (X t)) := by
    rw [drift_zero,add_zero,tangent_X,project_pack _ (Symbol.v_sym _ _ _)]
  unfold Moves MovingAt
  simp only [e]
  constructor
  · exact fun h => ⟨fun t => h t none,fun t i j => h t (some (i,j))⟩
  · rintro ⟨a,b⟩ t (_|⟨i,j⟩)
    · exact a t
    · exact b t i j

theorem advected_at {F : ℝ → R} (h : ∀ t, Variation (fun s => F (t+s)) (chart.dir (X t) (F t)))
    (hx : Traces X x) (s : ℝ) : eval (x s) (F s) = eval (x 0) (F 0) := by
  have hd (t : ℝ) : HasDerivAt (fun a => eval (x a) (F a)) 0 t := by
    simpa only [sub_self] using moving_derivative (F:=F) (h t) (hx t)
  exact is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt) (fun t => (hd t).deriv) s 0

theorem Advected.at_point {F : ℝ → R} (h : Advected X F) (hx : Traces X x) (s : ℝ) :
    eval (x s) (F s) = eval (x 0) (F 0) := advected_at (fun t => (h t).base) hx s

theorem Moves.ric (h : Moves X Z) (hx : Traces X x) (s : ℝ) :
    eval (x s) (g (Z s)).ric = eval (x 0) (g (Z 0)).ric := by
  apply advected_at (F:=fun t => (g (Z t)).ric) _ hx
  intro t
  simpa only [read_ric,velocity_ric,drift_zero,map_zero,add_zero] using (h t).read metric.ric

theorem Moves.volume (h : Moves X Z) (t : ℝ) :
    Variation (fun s => (g (Z (t+s))).v) (densityRate chart (X t) (g (Z t)).v) := by
  simpa only [read_v,ShapeTime.move_v,drift_zero,map_zero,add_zero] using (h t).read metric.v

#print axioms velocity_ric
#print axioms moves_iff
#print axioms Moves.ric
#print axioms Moves.volume
end ADM.Quantum.Yamabe
