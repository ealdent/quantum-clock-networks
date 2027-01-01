import KernelControlRecovery
import ADMSplit

/-! # The ADM trace commutes with controlled limits

The spatial separation may change with the polynomial. Equicontinuity
is required only at the limiting graph (x,x+d). The usual kinetic
trace uses d=0.
-/
noncomputable section
namespace ADM.Quantum.KernelControl
open TorusSpace TorusSpace.KernelControl Wheeler Filter
open scoped Topology
set_option synthInstance.maxHeartbeats 180000
set_option maxHeartbeats 750000

variable (N : R) (z : Q) {F : ℕ → Poly L} {G : Poly L} {d : ℕ → Point} {a : Point}
  (h : ∀ v w : Fields J, Separated v w →
    Tendsto (fun n => Wheeler.pairing (region.calculus.secondMap z (F n) v) w)
      atTop (𝓝 (Wheeler.pairing (region.calculus.secondMap z G v) w)))
  (he : ∀ i j : J, ∀ x : Point,
    EquicontinuousAt (fun n => region.entry z (F n) i j) (x,x+a))
  (hd : Tendsto d atTop (𝓝 a))

private theorem symbol_continuous (i j : J) :
    Continuous (fun y => symbolEntry N z y i j) :=
  (smooth ((kernel N).A z (Pi.single j 1) i)).continuous

private theorem joint_path {K : ℕ → Point × Point → ℝ} {c : ℝ} (x : Point)
    (h : Tendsto (fun q : ℕ × (Point × Point) => K q.1 q.2)
      (atTop ×ˢ 𝓝 (x,x+a)) (𝓝 c))
    (hd : Tendsto d atTop (𝓝 a)) :
    Tendsto (fun p : ℕ × Point => K p.1 (p.2,p.2+d p.1))
      (atTop ×ˢ 𝓝 x) (𝓝 c) := by
  have hx : Tendsto (fun p : ℕ × Point => p.2) (atTop ×ˢ 𝓝 x) (𝓝 x) := tendsto_snd
  have hy : Tendsto (fun p : ℕ × Point => p.2 + d p.1)
      (atTop ×ˢ 𝓝 x) (𝓝 (x+a)) := hx.add (hd.comp tendsto_fst)
  exact h.comp (tendsto_fst.prodMk (hx.prodMk_nhds hy))

include h he hd

private theorem entry_path (i j : J) (x : Point) :
    Tendsto (fun p : ℕ × Point => region.entry z (F p.1) i j (p.2,p.2 + d p.1))
      (atTop ×ˢ 𝓝 x) (𝓝 (region.entry z G i j (x,x+a))) :=
  joint_path (K := fun n => region.entry z (F n) i j) x
    (region.entry_joint z (F := F) (G := G) h i j (x,x+a) (he i j x)) hd

private theorem summand_path (i j : J) (x : Point) :
    Tendsto (fun p : ℕ × Point =>
      symbolEntry N z (p.2 + d p.1) i j * region.mixedKernel z (F p.1) p.2 i (p.2+d p.1) j)
      (atTop ×ˢ 𝓝 x) (𝓝 (symbolEntry N z (x+a) i j * region.mixedKernel z G x i (x+a) j)) := by
  have hy : Tendsto (fun p : ℕ × Point => p.2 + d p.1)
      (atTop ×ˢ 𝓝 x) (𝓝 (x+a)) := tendsto_snd.add (hd.comp tendsto_fst)
  have hs := (symbol_continuous N z i j).continuousAt.tendsto.comp hy
  have hr := entry_path z h he hd i j x
  simp only [Region.entry] at hr
  exact hs.mul hr

theorem density_joint (i : J) (x : Point) :
    Tendsto (fun p : ℕ × Point =>
      eval p.2 (region.splitField z (kernel N) (F p.1) (d p.1) i))
      (atTop ×ˢ 𝓝 x) (𝓝 (eval x (region.splitField z (kernel N) G a i))) := by
  simp only [split_density]
  exact tendsto_finset_sum _ fun j _ => summand_path N z h he hd i j x

/-- Uniform convergence of each contracted summand across the full cover. -/
theorem density_uniform (i : J) :
    TendstoUniformly
      (fun n x => eval x (region.splitField z (kernel N) (F n) (d n) i))
      (fun x => eval x (region.splitField z (kernel N) G a i)) atTop :=
  uniform_of_joint (density_joint N z h he hd i)

/-- Finite trace, with the actual metric-dependent symbol and torus mean. -/
theorem kinetic_limit :
    Tendsto (fun n => region.splitKinetic z (kernel N) (F n) (d n))
      atTop (𝓝 (region.splitKinetic z (kernel N) G a)) := by
  unfold Region.splitKinetic
  exact tendsto_finset_sum _ fun i _ => avg_of_joint (density_joint N z h he hd i)

theorem split_limit (U : L)
    (hv : Tendsto (fun n => region.calculus.val z (F n)) atTop (𝓝 (region.calculus.val z G))) :
    Tendsto (fun n => region.splitH z (kernel N) U (F n) (d n))
      atTop (𝓝 (region.splitH z (kernel N) U G a)) :=
  (kinetic_limit N z h he hd).neg.add (tendsto_const_nhds.mul hv)

#print axioms density_uniform
#print axioms kinetic_limit
#print axioms split_limit
end ADM.Quantum.KernelControl
