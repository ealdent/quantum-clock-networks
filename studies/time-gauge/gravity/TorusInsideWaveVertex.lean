import TorusInsideWaveLabels

/-! # Exact vacuum and finite physical support of every corner -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Clip.InsideWave
open Filter Set
open LatticeCharge (Site idx)
open AntiWick.Infinite.Signal (band)
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

variable {s c a d x y z : ℝ} {u : Atlas s c} {i j k : Site}

open AntiWick.Infinite (AllMode embed)
open AntiWick.Infinite.Packet (Balanced SquareSummable)
open AntiWick.Infinite.Packet.Chart (balanced_iff rawQ_canonical rawP_canonical)
open Boundary (band_sq)
variable {b : ScaleTT.Frame} {ρ : TorusQuantum.Width} {ha : Window u a}

/-- The whole filled cube, including the point used in the mean value theorem,
stays inside the physical chart before weakening. -/
theorem Test.solid (t : Test u a i j k d) (hx : band x) (hy : band y) (hz : band z) :
    ‖(point i j k d x y z).1‖ < a/4 ∧ ‖(point i j k d x y z).2‖ < a/4 ∧
    Ball s u.t (datum s i j k d x y z) ∧
    LatticeExact.Vacuum c (u.z (datum s i j k d x y z)) (u.W (datum s i j k d x y z)) := by
  have hd : |d| < a/4 := by rw [abs_of_pos t.pos]; exact t.small
  have hb := t.window.inside _ (datum_mem s t.ij k (by linarith [t.window.pos] : |d| ≤ a) hx hy hz)
  obtain ⟨hq,hp⟩ := point_norm t.ij k d hx hy hz
  refine ⟨hq.trans_lt hd,hp.trans_lt hd,hb,?_⟩
  rw [u.vacuum_series hb]
  funext m
  simp [LatticeAtlas.seriesCharge,LatticeCharge.angular,LatticeAtlas.coefficient,datum,
    position,momentum t.ij]

/-- A launch datum with exact chart, support, charge and recovery information. -/
structure Vertex (ha : Window u a) (b : ScaleTT.Frame) (ρ : TorusQuantum.Width)
    (i j k : Site) (d x y z : ℝ) : Prop where
  q_norm : ‖(point i j k d x y z).1‖ < a/4
  p_norm : ‖(point i j k d x y z).2‖ < a/4
  no_shear : (point i j k d x y z).1.1 = 0 ∧ (point i j k d x y z).2.1 = 0
  ball : Ball s u.t (datum s i j k d x y z)
  vacuum : LatticeExact.Vacuum c (u.z (datum s i j k d x y z)) (u.W (datum s i j k d x y z))
  balanced : Balanced (label b ρ i j k d x y z)
  ne : label b ρ i j k d x y z ≠ 0
  support : Function.support (label b ρ i j k d x y z) = ↑(circular i j k)
  finite : (Function.support (label b ρ i j k d x y z)).Finite
  card : (Function.support (label b ρ i j k d x y z)).ncard = 6
  summable : SquareSummable (label b ρ i j k d x y z)
  shear : ∀ g : Fin 5, label b ρ i j k d x y z (.inl g) = 0
  active : ∀ l e, label b ρ i j k d x y z (.inr (l,e)) ≠ 0 ↔ l ∈ sites i j k
  opposite : ∀ l, label b ρ i j k d x y z (.inr (l,false)) =
    -label b ρ i j k d x y z (.inr (l,true))
  cutoff : ∀ {S : Finset Site}, sites i j k ⊆ S →
    TorusAtlas.cutoff S (datum s i j k d x y z) = datum s i j k d x y z
  recover : data b ρ ha.pos 1 s (label b ρ i j k d x y z) = datum s i j k d x y z

theorem Test.vertex (t : Test u a i j k d) (b : ScaleTT.Frame) (ρ : TorusQuantum.Width)
    (hx : x^2 = 1) (hy : y^2 = 1) (hz : z^2 = 1) : Vertex t.window b ρ i j k d x y z := by
  obtain ⟨hq,hp,hb,hv⟩ := t.solid (band_sq hx) (band_sq hy) (band_sq hz)
  have hs := label_support b ρ t hx hy hz
  have hl := label_active b ρ t hx hy hz
  refine ⟨hq,hp,shear_zero _ _ _ _ _ _ _,hb,hv,(balanced_iff b ρ u hb).mpr hv,
    ?_,hs,?_,?_,label_summable b ρ t hx hy hz,label_shear _ _ _ _ _ _ _ _ _,hl,
    label_opposite b ρ t.ij k d x y z,fun hS => datum_cutoff s d x y z hS,?_⟩
  · intro h
    exact (hl k true).mpr (by simp [sites]) (congrFun h (.inr (k,true)))
  · rw [hs]
    exact Finset.finite_toSet _
  · rw [hs,Set.ncard_coe_finset,t.circular_card]
  · rw [label,data,rawQ_canonical,rawP_canonical,small_identity t.window.pos hq.le,
      small_identity t.window.pos hp.le]
    rfl

theorem Vertex.off (v : Vertex ha b ρ i j k d x y z) (l : Site) (e : Bool)
    (hl : l ∉ sites i j k) : label b ρ i j k d x y z (.inr (l,e)) = 0 :=
  not_ne_iff.mp (mt (v.active l e).mp hl)

/-- Extending the physical label by zero from any containing section returns it exactly. -/
theorem Vertex.extend (v : Vertex ha b ρ i j k d x y z) {S : Finset Site} (hS : sites i j k ⊆ S) :
    Function.extend (embed S) (label b ρ i j k d x y z ∘ embed S) 0 = label b ρ i j k d x y z := by
  funext m
  by_cases hm : ∃ n, embed S n = m
  · obtain ⟨n,rfl⟩ := hm
    exact (embed S).injective.extend_apply _ _ n
  rw [Function.extend_apply' _ _ _ hm,Pi.zero_apply]
  rcases m with g|⟨l,e⟩
  · exact (v.shear g).symm
  · exact (v.off l e (fun hl => hm ⟨.inr (⟨l,hS hl⟩,e),rfl⟩)).symm

#print axioms Test.solid
#print axioms Test.vertex
#print axioms Vertex.off
#print axioms Vertex.extend
end ADM.Quantum.TorusAtlas.Clip.InsideWave
