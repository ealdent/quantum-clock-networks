import GowdyVolumeFrontCompare
import GowdyVolumeEscapeFamily

/-! # Clock cone in the limit of large momentum

A positive floor of size D s² strengthens the limiting speed from
3/4 to 3/4 + D on packets supported in [s,s+1]. The finite estimate
is uniform in the threshold, the Hilbert space and the Hamiltonian.
The limit allows a varying floor and vanishing norm errors in the
preparation.
-/
noncomputable section
namespace ADM.Gowdy.VolumeFront
open History Filter MeasureTheory Set VolumeFlow VolumeProp VolumeTrace VolumeEscape
open VolumeCurrent VolumePack
open ArealFourier (fourier)
open scoped Topology InnerProductSpace
set_option maxHeartbeats 530000
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3200
set_option maxRecDepth 3000


variable {ι : Type*} {E : ι → Type} [∀ i, NormedAddCommGroup (E i)]
  [∀ i, InnerProductSpace ℂ (E i)] [∀ i, CompleteSpace (E i)]
  {u : Filter ι} {A : ∀ i, Model (E i)} {X Y : ∀ i, Kin (E i)}
  {s d : ι → ℝ} {a b c D ε : ℝ}

theorem error_limit (a b : ℝ) (hs : Tendsto s u atTop) (hd : Tendsto d u (𝓝 D))
    {e : ι → ℝ} (he : Tendsto e u (𝓝 0)) :
    Tendsto (fun i => (b-a)*d i/(Real.pi*s i) +
      |D-d i| * (b-a)/(2*Real.pi) + 4*e i) u (𝓝 0) := by
  have h₁ := ((tendsto_const_nhds (x := b-a)).mul hd).div_atTop
    (hs.const_mul_atTop Real.pi_pos)
  have h₂ := (((tendsto_const_nhds (x := D)).sub hd).abs.mul_const (b-a)).div_const (2*Real.pi)
  simpa using (h₁.add h₂).add (he.const_mul 4)

theorem uniform_approximate (hab : a ≤ b) (hs : Tendsto s u atTop) (hd : Tendsto d u (𝓝 D))
    (hx : ∀ᶠ i in u, OnInterval (s i) (X i)) (hn : ∀ᶠ i in u, ‖X i‖ = 1)
    (hp : ∀ᶠ i in u, 0 ≤ d i) (hc : ∀ᶠ i in u, Floor (A i) a b (d i * s i ^ 2))
    (hy : ∀ᶠ i in u, ‖Y i‖ ≤ 1) (he : Tendsto (fun i => ‖X i - Y i‖) u (𝓝 0))
    (hε : 0 < ε) :
    ∀ᶠ i in u, ∀ c, below (A i) (Y i) b (c+(3/4+D)*(b-a)) ≤
      below (A i) (Y i) a c + ε := by
  filter_upwards [hs.eventually (eventually_gt_atTop 0),hx,hn,hp,hc,hy,
    (error_limit a b hs hd he).eventually (gt_mem_nhds hε)] with i hi h₁ h₂ h₃ h₄ h₅ h₆ c
  exact (approximate (A i) hab hi h₁ h₂ h₃ h₄ h₅ D c).trans (add_le_add le_rfl h₆.le)

theorem uniform (hab : a ≤ b) (hs : Tendsto s u atTop)
    (hx : ∀ᶠ i in u, OnInterval (s i) (X i)) (hn : ∀ᶠ i in u, ‖X i‖ = 1)
    (hD : 0 ≤ D) (hc : ∀ᶠ i in u, Floor (A i) a b (D * s i ^ 2)) (hε : 0 < ε) :
    ∀ᶠ i in u, ∀ c, below (A i) (X i) b (c+(3/4+D)*(b-a)) ≤
      below (A i) (X i) a c + ε := by
  refine uniform_approximate hab hs (tendsto_const_nhds (x := D)) hx hn
    (Eventually.of_forall fun _ => hD) hc (hn.mono fun _ h => h.le) ?_ hε
  simp only [sub_self,norm_zero]
  exact tendsto_const_nhds

theorem limit_approximate [u.NeBot] (hab : a ≤ b) (hs : Tendsto s u atTop)
    (hd : Tendsto d u (𝓝 D)) (hx : ∀ᶠ i in u, OnInterval (s i) (X i))
    (hn : ∀ᶠ i in u, ‖X i‖ = 1) (hp : ∀ᶠ i in u, 0 ≤ d i)
    (hc : ∀ᶠ i in u, Floor (A i) a b (d i * s i ^ 2))
    (hy : ∀ᶠ i in u, ‖Y i‖ ≤ 1) (he : Tendsto (fun i => ‖X i - Y i‖) u (𝓝 0))
    {p q : ℝ} {w : ι → ℝ} (ha : Tendsto (fun i => below (A i) (Y i) a (w i)) u (𝓝 p))
    (hb : Tendsto (fun i => below (A i) (Y i) b (w i+(3/4+D)*(b-a))) u (𝓝 q)) :
    q ≤ p := by
  have ht := ha.add (error_limit a b hs hd he)
  rw [add_zero] at ht
  refine le_of_tendsto_of_tendsto hb ht ?_
  filter_upwards [hs.eventually (eventually_gt_atTop 0),hx,hn,hp,hc,hy]
    with i hi h₁ h₂ h₃ h₄ h₅
  exact approximate (A i) hab hi h₁ h₂ h₃ h₄ h₅ D (w i)

theorem limit [u.NeBot] (hab : a ≤ b) (hs : Tendsto s u atTop)
    (hx : ∀ᶠ i in u, OnInterval (s i) (X i)) (hn : ∀ᶠ i in u, ‖X i‖ = 1)
    (hD : 0 ≤ D) (hc : ∀ᶠ i in u, Floor (A i) a b (D * s i ^ 2))
    {p q : ℝ} (ha : Tendsto (fun i => below (A i) (X i) a c) u (𝓝 p))
    (hb : Tendsto (fun i => below (A i) (X i) b (c+(3/4+D)*(b-a))) u (𝓝 q)) :
    q ≤ p := by
  refine limit_approximate (w := fun _ => c) hab hs (tendsto_const_nhds (x := D)) hx hn
    (Eventually.of_forall fun _ => hD) hc (hn.mono fun _ h => h.le) ?_ ha hb
  simp

theorem strict_cone [u.NeBot] (hab : a < b) (hs : Tendsto s u atTop)
    (hx : ∀ᶠ i in u, OnInterval (s i) (X i)) (hn : ∀ᶠ i in u, ‖X i‖ = 1)
    (hg : Grows u s A) {F : ℝ → ℝ → ℝ}
    (hF : ∀ t c, Tendsto (fun i => below (A i) (X i) t c) u (𝓝 (F t c))) :
    ∃ D : ℝ, 0 < D ∧ ∀ c, F b (c+(3/4+D)*(b-a)) ≤ F a c := by
  obtain ⟨D,hD,hc⟩ := hg a b hab
  have he : ∀ᶠ i in u, Floor (A i) a b (D * s i ^ 2) := by
    filter_upwards [hc] with i hi
    rwa [mul_comm]
  exact ⟨D,hD,fun c => limit hab.le hs hx hn hD.le he (hF a c) (hF b _)⟩


#print axioms error_limit
#print axioms uniform_approximate
#print axioms uniform
#print axioms limit_approximate
#print axioms limit
#print axioms strict_cone
end ADM.Gowdy.VolumeFront
