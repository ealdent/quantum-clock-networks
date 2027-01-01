import SplitADMTracks

/-!
An admissible metric path. The full polynomial alone is evaluated on the
affine line. For computing derivatives near its base point the existing
smooth ADM connection and inverse variations can be used on this path.
-/

noncomputable section
namespace ADM.SplitADM
open SplitLimit TorusSpace Filter
open scoped Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open Quantum Wheeler

def increment (z : Q) (T : Tensor R) : Fields J := pack (both (g z).q T, 0)
def path (z : Q) (T : Tensor R) (t : ℝ) : Q := region.move z (increment z T) t

def ricJet (G : Metric chart) (T : Tensor R) : Jet R :=
  jetPair (jetT G.b (-T)) (jetRicci chart (jetG G.G (G.change T)))

variable (z : Q) {T : Tensor R}

theorem path_line (h : Sym T) :
    ∀ᶠ t in 𝓝 (0 : ℝ), (g (path z T t)).q = (g z).q + t • both (g z).q T := by
  filter_upwards [move_line z (both (g z).q T,0) (both_sym _ h)] with t he
  exact congrArg (fun v : Fields J => (unpack v).1) he

theorem path_metric (h : Sym T) :
    TracksT (fun t => (g (path z T t)).q) (jetT (g z).q (both (g z).q T)) := by
  intro i j
  exact (Tracks.line _ _).congr ((path_line z h).mono fun _ e => congrFun (congrFun e.symm i) j)

private theorem proj (h : Sym T) :
    project region.flip (increment z T) = increment z T :=
  project_pack _ (both_sym _ h)

private theorem raised (h : Sym T) :
    both (g z).b (unpack (project region.flip (increment z T))).1 = T := by
  rw [proj z h, increment, unpack_pack]
  exact both_cancel _ _ (g z).inverse _

private theorem local_track (T : Tensor R) (a : L) :
    Tracks (fun t => region.read (path z T t) a) ((region.prolong z (increment z T)).j a) := by
  rw [Region.prolong_apply]
  exact ⟨by rw [path,Region.start], region.jet z a _⟩

theorem path_volume (h : Sym T) :
    Tracks (fun t => (g (path z T t)).v) ((g z).v, (g z).dv T) := by
  simpa only [read_v, Region.prolong_apply, velocity_v, raised z h]
    using local_track z T Quantum.metric.v

theorem path_inverse_volume (h : Sym T) :
    Tracks (fun t => (g (path z T t)).w) ((g z).w, (g z).dw T) := by
  simpa only [read_w, Region.prolong_apply, velocity_w, raised z h]
    using local_track z T Quantum.metric.w

private theorem read_ric :
    region.read z Quantum.metric.ric = (g z).ric := by
  simp only [Metric.ric, pair, ricci, dT, Finset.sum_apply, Pi.add_apply, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul, jac, trace, diag, slice, act, map_sum, map_mul,
    map_add, map_sub, Region.read_space, read_b, read_G]

theorem path_ricci (h : Sym T) :
    Tracks (fun t => (g (path z T t)).ric) (ricJet (g z) T) := by
  let P := region.prolong z (increment z T)
  have hq : P.tensor Quantum.metric.q = jetT (g z).q (both (g z).q T) := by
    rw [show P = _ from rfl, metric_prolongation, raised z h]
  have hb := P.inverse_j Quantum.metric (g z) hq (read_b z)
  have hc := P.connection_j Quantum.metric (g z) h hq hb
  have he : P.j Quantum.metric.ric = ricJet (g z) T := by
    rw [Metric.ric, P.pair_j, hb, P.ricci_j, hc]
    rfl
  have hu : Tracks (fun t => region.read (path z T t) Quantum.metric.ric)
      (P.j Quantum.metric.ric) := local_track z T _
  simpa only [read_ric, he] using hu

/-- Actual first variation of the cofactor-expanded curvature potential. -/
theorem potential_track (h : Sym T) :
    Tracks (fun t : ℝ => potentialNum chart ((g z).q + t • both (g z).q T))
      ((0,0) - (((g z).v^5, 5 * (g z).v^4 * (g z).dv T) ⋆
        (((g z).v, (g z).dv T) ⋆ ricJet (g z) T))) := by
  have u := path_volume z h
  refine ((Tracks.const 0).sub (u.fifth.mul (u.mul (path_ricci z h)))).congr ?_
  filter_upwards [path_line z h] with t he
  rw [← he, potentialNum_metric, ← g_square]
  ring

#print axioms path_line
#print axioms path_metric
#print axioms path_volume
#print axioms path_inverse_volume
#print axioms path_ricci
#print axioms potential_track

end ADM.SplitADM
