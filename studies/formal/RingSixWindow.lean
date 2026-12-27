import Formal.RingSixReach

/-!
Take the second limit only after obtaining exact intermediate effects.
The chosen coefficients, the complete resolution and every ordinary
amplitude live along the same sequence.
-/
noncomputable section
namespace RingSix
open RingObservation RingProduct RingGram Filter
open scoped ComplexConjugate

variable {E S I L : Type} [Fintype E] [DecidableEq E] [Fintype S] [Fintype I]
    [Fintype L] {B : Basis E S I} {R : RingHaar.Ring E} {D : Screen B}

structure RayRow (D : Screen B) (v : Local E I K) : Prop where
  desc : ∃ (u : E → K) (c : K), (∀ i, u i ≠ 0) ∧
    ∀ w, ordinary w → phased u w * ray v (plain B w) = c ∧
      mag (ray v (D.swap (w,D.ref))) = mag c

structure Window (D : Screen B) (G : ArrayAt E I K) (t : L → Local E I K)
    (r : Local E I K) (e : K) : Prop where
  probe : Probe G D.swap r
  frame : Frame G t
  small : Tiny e
  nz : e ≠ 0
  low : Strong (ray (picked G r) (plain B ∅))
  high : Strong (ray (picked G r) (plain B Finset.univ))
  other : ∀ w, ordinary w → ray (picked G r) (D.swap (w,D.ref)) ≍ₛ e
  endrows : ∀ l, RayRow D (picked G (t l))

omit [Fintype I] [DecidableEq E] in
theorem seq_ray (v : ℕ → Local E I ℂ) (x : Port E I S) :
    seq (fun n => ray (v n) x) = ray (fun i j => seq (fun n => v n i j)) x := by
  simp only [ray,seq_sum,bundle,seq_prod]

omit [Fintype E] [DecidableEq E] in
theorem seq_pick (G : ℕ → E → Mat I) (z : ℕ → Local E I ℂ) :
    (fun i j => seq (fun n => picked (fun i => G n i) (z n) i j)) =
      picked (array G) (fun i j => seq (fun n => z n i j)) := by
  funext i j
  simp only [picked,array,read,seq_sum,seq_mul]

omit [Fintype E] [DecidableEq E] in
theorem seq_mag (f : ℕ → ℂ) : seq (fun n => ↑(‖f n‖^2)) = mag (seq f) := by
  simp only [← star_square,seq_mul,seq_conj,mag]

omit [Fintype I] in
theorem lift_row (v : ℕ → Local E I ℂ) (p : ∀ n, ExactRow D (v n)) :
    RayRow D (fun i j => seq (fun n => v n i j)) := by
  choose u c b f using fun n => (p n).desc
  refine ⟨fun i => seq (fun n => u n i),seq c,fun i => ?_,fun w m => ?_⟩
  · exact (seq_unit zero_lt_one (f := fun n => u n i) (fun n => (b n i).ge)
      (Bdd.of_bound (f := fun n => u n i) (Eventually.of_forall (fun n => (b n i).le)))).ne
  have h := seq_eq fun n => (f n w m).1
  have z := seq_eq fun n => congrArg Complex.ofReal (f n w m).2
  rw [seq_mag,seq_mag,seq_ray] at z
  rw [seq_mul,seq_ray] at h
  have eq : seq (fun n => phased (u n) w) = phased (fun i => seq (fun n => u n i)) w := by
    unfold phased
    rw [← map_prod]
    exact congrArg seq (funext fun n => (Finset.prod_apply n w (fun i n => u n i)).symm)
  exact ⟨by rwa [eq] at h,z⟩

def intensity (G : E → Mat I) (x : Port E I S) :=
  RingTensor.sq (answers (fun i => G i) x)

theorem seq_intensity (G : ℕ → E → Mat I) (x : Port E I S) :
    seq (fun n => ↑(intensity (G n) x)) = mass (answers (array G) x) := by
  simp only [intensity,seq_mass,answers,seq_ray,atGram]
  rfl

theorem mass_live {G : ℕ → E → Mat I} {x : Port E I S}
    (g : ∀ i j a, Bdd (array G i j a))
    {d : ℝ} (p : 0 < d) (h : ∀ n, d ≤ intensity (G n) x) :
    Strong (mass (answers (array G) x)) := by
  have b (y) : boundedRows (atGram (array G) y) := fun i a => g i (y i) a
  have k := bdd_mass (v := answers (array G) x) (fun y => (b y).ray _)
  rw [← seq_intensity] at k ⊢
  exact seq_unit p (fun n => by rw [Complex.norm_real,Real.norm_eq_abs]; exact (h n).trans (le_abs_self _)) k

theorem tiny_root {u : ℕ → ℝ} (p : ∀ n, 0 < u n) (h : Tendsto u atTop (nhds 0)) :
    ∃ e, Tiny e ∧ e ≠ 0 ∧ seq (fun n => (↑(u n) : ℂ)) = mag e := by
  let f (n) := (↑(Real.sqrt (u n)) : ℂ)
  have k : Tendsto f along (nhds 0) := by
    have r := Complex.continuous_ofReal.continuousAt.tendsto.comp
      (h.sqrt.mono_left Nat.hyperfilter_le_atTop)
    simpa only [Real.sqrt_zero,Complex.ofReal_zero] using r
  refine ⟨seq f,lim_seq.mpr k,?_,?_⟩
  · intro z
    obtain ⟨i,hi⟩ := (Germ.coe_eq (l := along) (f := f) (g := 0) |>.mp z).exists
    exact (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (p i)).ne') hi
  rw [← seq_mag]
  exact seq_eq fun n => by rw [Complex.norm_real,Real.norm_eq_abs,sq_abs,Real.sq_sqrt (p n).le]

variable [DecidableEq I] [Nonempty E] [Nonempty I] [Nonempty S]

structure Stage (D : Screen B) (u : ℝ) (G : E → Mat I)
    (t : Width E I → Local E I ℂ) : Prop where
  bdd : ∀ i j k, ‖G i j k‖ ≤ 1
  coeff : ∀ l i j, ‖t l i j‖ ≤ 1
  complete : gram (family t * joint G) = gram (joint G)
  rows : ∀ l, ExactRow D (picked (fun i => G i) (t l))
  low : level E I S / 16 ≤ intensity G (plain B ∅)
  high : level E I S / 16 ≤ intensity G (plain B Finset.univ)
  other : ∀ w, ordinary w → intensity G (D.swap (w,D.ref)) = u

theorem Near.stage (n : Near B R) (f : OneChange B) (D : Screen B)
    {u : ℝ} (p : 0 < u) (q : u < level E I S) : ∃ G t, Stage D u G t := by
  obtain ⟨x,h,y,d,k⟩ := (n.road f D).ideal_level p q
  obtain ⟨a,b,e⟩ := h.2
  let G i := Matrix.of (a i)
  have g : stack (fun i => gram (G i)) = x.1 := e
  obtain ⟨t,c,w,v⟩ := exact_family G k g
  obtain ⟨l,m,r⟩ := ideal_facts f k
  have z (x' : Port E I S) : intensity G x' = watt x' x := by
    rw [intensity,← watt_gram x' G x.2,g]
  refine ⟨G,t,?_,c,w,v,by rw [z]; exact d.trans l,by rw [z]; exact d.trans m,
    fun w o => by rw [z,r w o,y]⟩
  rw [Metric.mem_closedBall,dist_zero_right] at b
  simpa only [pi_norm_le_iff_of_nonneg zero_le_one] using b

theorem Near.window (n : Near B R) (f : OneChange B) (D : Screen B) :
    ∃ G, ∃ t : Width E I → Local E I K, ∃ r e, Window D G t r e := by
  let a := level E I S
  have pos : 0 < a := level_pos
  let u (n : ℕ) := a/2*(1/((n:ℝ)+1))
  have p (i) : 0 < u i := by unfold u; positivity
  have q (i) : u i < a := by
    have m : 1/((i:ℝ)+1) ≤ 1 := (div_le_one (by positivity)).mpr (by simp)
    exact (mul_le_of_le_one_right (by positivity) m).trans_lt (half_lt_self pos)
  have h : Tendsto u atTop (nhds 0) := by
    simpa [u] using tendsto_const_nhds (x := a/2) |>.mul tendsto_one_div_add_atTop_nhds_zero_nat
  choose G t s using fun i => n.stage f D (p i) (q i)
  obtain ⟨e,small,nz,mag'⟩ := tiny_root p h
  have b (i j k) : Bdd (array G i j k) := Bdd.of_bound (f := fun n => G n i j k)
    (Eventually.of_forall fun n => (s n).bdd _ _ _)
  obtain ⟨r,l⟩ := choose_probe b D.swap
  have m := measured_limit G t (fun n => (s n).coeff) (fun n => (s n).complete)
  refine ⟨array G,limitRows t,r,e,l,m,small,nz,?_,?_,?_,?_⟩
  · rw [← D.same]
    apply l.top
    rw [D.same]
    exact mass_live b (by unfold a at pos; positivity) (fun n => (s n).low)
  · rw [← D.same]
    apply l.top
    rw [D.same]
    exact mass_live b (by unfold a at pos; positivity) (fun n => (s n).high)
  · intro w o
    apply l.same _ nz
    rw [← seq_intensity,← mag']
    exact seq_eq fun i => congrArg Complex.ofReal ((s i).other w o)
  intro j
  have y := lift_row _ (fun n => (s n).rows j)
  rw [seq_pick] at y
  exact y

end RingSix
