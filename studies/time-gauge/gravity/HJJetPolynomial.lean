import HJJetHilbert
import ADMPositiveWave

/-! # The defect with an arbitrary polynomial spectator

A first commutator with a smeared volume is a sum of oscillatory
multipliers acting on fixed polynomials. This permits every fixed
configuration derivative in both the source and the image.
-/
noncomputable section
namespace ADM.Quantum.HJ.Oscillation
open TorusSpace Wheeler
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 950000

theorem induct_wave (P : Wave → Prop) (hs : P seed)
    (ha : ∀ p q, P p → P q → P (p+q))
    (hc : ∀ c : ℂ, ∀ p, P p → P (c • p))
    (hm : ∀ a p, P p → P (mult a p)) (w : Wave) : P w := by
  have gen (a : Poly L) : ∀ p : Wave, P p → ∃ q : Wave, P q ∧
      ∀ z, q.val z = (Poly.ev (region.calculus.value z) a:ℂ) * p.val z := by
    induction a with
    | lit r =>
      exact fun p h => ⟨_,hc r p h,fun _ => rfl⟩
    | atom b =>
      exact fun p h => ⟨_,hm b p h,fun _ => mult_apply _ _ _⟩
    | add a b ia ib =>
      intro p h
      obtain ⟨x,hx,ex⟩ := ia p h
      obtain ⟨y,hy,ey⟩ := ib p h
      refine ⟨_,ha x y hx hy,fun z => ?_⟩
      rw [Submodule.coe_add, Pi.add_apply, ex, ey, Poly.ev_add, Complex.ofReal_add, add_mul]
    | mul a b ia ib =>
      intro p h
      obtain ⟨y,hy,ey⟩ := ib p h
      obtain ⟨x,hx,ex⟩ := ia y hy
      refine ⟨_,hx,fun z => ?_⟩
      rw [ex, ey, Poly.ev_mul, Complex.ofReal_mul, mul_assoc]
  have real (a : Poly L) : P (region.realWave a) := by
    obtain ⟨q,hq,eq⟩ := gen a seed hs
    have e : region.realWave a = q := by
      apply Subtype.ext
      funext z
      rw [realWave_val, eq, seed_apply, mul_one]
    rwa [e]
  obtain ⟨a,b,rfl⟩ := Domain.cases _ w
  have e : Domain.wave region.calculus.value a b =
      region.realWave a + Complex.I • region.realWave b := by
    apply Subtype.ext
    funext z
    rw [Submodule.coe_add, Pi.add_apply, Submodule.coe_smul_of_tower, Pi.smul_apply,
      realWave_val, realWave_val]
    rfl
  rw [e]
  exact ha _ _ (real a) (hc _ _ (real b))

theorem gamma_family (N a : R) (b : L) (p : Wave) :
    Family (fun k => mult (γ N (tag a k) b) p) 0 := by
  have e (k : ℕ) : mult (γ N (tag a k) b) p =
      mult (region.constant (mode k) * (region.constant a * γ N metric.v b)) p := by
    apply Subtype.ext
    funext z
    rw [mult_apply, mult_apply]
    change (avg (region.read z (γ N (smearedVolume (a * mode k)) b)):ℂ) * p.val z =
      (avg (region.read z _):ℂ) * p.val z
    rw [Majorized.gamma_scale, map_mul (region.read z), map_mul (region.read z),
      Region.read_const, Region.read_const, mul_comm a (mode _), mul_assoc]
  simp only [e]
  simpa only [Smearing.sine, Complex.ofReal_zero, zero_smul] using
    (Family.fixed p).weight Smearing.sine (region.constant a * γ N metric.v b)

theorem comm_family (N a : R) (p : Wave) :
    Family (fun k => br (gravK N) (mult (tag a k)) p) 0 := by
  refine induct_wave (fun p => Family (fun k => br (gravK N) (mult (tag a k)) p) 0)
    ?_ ?_ ?_ ?_ p
  · simp only [gravK_mul]
    exact Family.fixed _
  · intro x y hx hy
    simp only [map_add]
    simpa only [add_zero] using hx.add hy
  · intro c x hx
    simp only [map_smul]
    simpa only [smul_zero] using hx.scale c
  · intro b x hx
    have e (k : ℕ) : br (gravK N) (mult (tag a k)) (mult b x) =
        (-2:ℂ) • mult (γ N (tag a k) b) x + mult b (br (gravK N) (mult (tag a k)) x) := by
      have h := LinearMap.congr_fun (gravK_double N (tag a k) b) x
      rw [br_apply, LinearMap.smul_apply] at h
      exact sub_eq_iff_eq_add.mp h
    simp only [e]
    simpa only [smul_zero, map_zero, add_zero] using
      ((gamma_family N a b x).scale (-2)).add (hx.times b)

private theorem distribute (A : Module.End ℂ Wave) (b : L) (p : Wave) :
    A (mult b p) = br A (mult b) p + mult b (A p) := by rw [br_apply,sub_add_cancel]

theorem all_jets_family (u : Interaction) (Λ : ℝ) (N a : R) (p : Wave) :
    Family (fun k => H u Λ N (probe a p k)) (residue N a p) := by
  have e (b : L) : br (H u Λ N) (mult b) = br (gravK N) (mult b) := by
    rw [H_base, br, br, add_mul, mul_add, mult_comm]
    abel
  have ee (k : ℕ) :
      br (br (H u Λ N) (mult (tag a k))) (mult (tag 1 k)) p =
        (3/4 : ℂ) • mult (smearedVolume (N * a * (mode k * mode k))) p := by
    apply Subtype.ext
    funext z
    rw [tag, tag, H_two_comm, Submodule.coe_smul_of_tower, Pi.smul_apply, smul_eq_mul,
      mult_apply, show N * (a * mode k) * (1 * mode k) = N * a * (mode k * mode k) by ring]
    ring
  have eq (k : ℕ) : H u Λ N (probe a p k) =
      ((3/4 : ℂ) • mult (smearedVolume (N * a * (mode k * mode k))) p +
        mult (tag 1 k) (br (gravK N) (mult (tag a k)) p)) +
      mult (tag a k) (br (gravK N) (mult (tag 1 k)) p +
        mult (tag 1 k) (H u Λ N p)) := by
    rw [probe, distribute, distribute (br _ _) _ _, ee, distribute (H u Λ N) _ _, e, e]
  have h := (((Family.fixed p).twice (N*a)).scale (3/4:ℂ)).add ((comm_family N a p).fast 1)
  have h' := h.add (((comm_family N 1 p).add ((Family.fixed (H u Λ N p)).fast 1)).fast a)
  simp only [smul_smul, show (3/4:ℂ) * (1/2) = 3/8 by norm_num, add_zero] at h'
  simp only [eq]
  exact h'

#print axioms induct_wave
#print axioms gamma_family
#print axioms comm_family
#print axioms all_jets_family
end ADM.Quantum.HJ.Oscillation
