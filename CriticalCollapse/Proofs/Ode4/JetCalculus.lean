module

public import CriticalCollapse.Proofs.Ode.BNC0902Low

@[expose] public section

namespace CriticalCollapse.Ode4

open Set Filter Topology Asymptotics

/-- BNC09 L169, L177-L179: a within-domain directional partial, used to treat the two
null directions uniformly in the corner difference-quotient calculation. -/
noncomputable def jetPartial (D : Set (ℝ × ℝ)) (e : ℝ × ℝ) (f : ℝ × ℝ → ℝ) : ℝ × ℝ → ℝ :=
  fun p => fderivWithin ℝ f D p e

/-- Graph node BNC09-02 (BNC09 L177-L179), difference-quotient step: a vanishing
 differentiable factor times a continuous factor has the expected within-domain derivative. -/
theorem hasFDerivWithinAt_mul_zero
    {D : Set (ℝ × ℝ)} {f g : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    {L : ℝ × ℝ →L[ℝ] ℝ}
    (hf : HasFDerivWithinAt f L D p) (hg : ContinuousWithinAt g D p) (hz : f p = 0) :
    HasFDerivWithinAt (fun q => f q * g q) (g p • L) D p := by
  have hsmall : (fun q => g q - g p) =o[𝓝[D] p] (fun _ => (1 : ℝ)) :=
    (isLittleO_one_iff ℝ).mpr (by simpa using hg.tendsto.sub_const (g p))
  have hbig : f =O[𝓝[D] p] (fun q => ‖q - p‖) := by
    simpa [hz] using hf.isBigO_sub.norm_right
  have hzero : HasFDerivWithinAt (fun q => f q * (g q - g p)) (0 : ℝ × ℝ →L[ℝ] ℝ) D p := by
    apply HasFDerivWithinAt.of_isLittleO
    simpa [hz] using (hbig.mul_isLittleO hsmall)
  have hconst := hf.mul_const (g p)
  convert hconst.add hzero using 1
  · ext q
    simp only [Pi.add_apply]
    ring
  · simp only [add_zero]


variable {D : Set (ℝ × ℝ)} {f g : ℝ × ℝ → ℝ} {p : ℝ × ℝ}

/-- Graph node BNC09-02 (BNC09 L169): the null directional partial loses one degree
of within-domain regularity. -/
theorem contDiffOn_jetPartial {n : ℕ∞} (hf : ContDiffOn ℝ (n + 1) f D)
    (hD : UniqueDiffOn ℝ D) (e : ℝ × ℝ) :
    ContDiffOn ℝ n (jetPartial D e f) D :=
  (hf.fderivWithin hD (by simp)).clm_apply contDiffOn_const

/-- Graph node BNC09-02 (BNC09 L177-L179): equations on the domain can be differentiated. -/
theorem jetPartial_congr (heq : EqOn f g D) (hp : p ∈ D) (e : ℝ × ℝ) :
    jetPartial D e f p = jetPartial D e g p := by
  simp only [jetPartial, fderivWithin_congr heq (heq hp)]

/-- Graph node BNC09-02 (BNC09 L177-L179): directional product rule. -/
theorem jetPartial_mul (hD : UniqueDiffWithinAt ℝ D p)
    (hf : DifferentiableWithinAt ℝ f D p) (hg : DifferentiableWithinAt ℝ g D p)
    (e : ℝ × ℝ) :
    jetPartial D e (fun q => f q * g q) p =
      jetPartial D e f p * g p + f p * jetPartial D e g p := by
  simp [jetPartial, fderivWithin_fun_mul hD hf hg]
  ring

/-- Graph node BNC09-02 (BNC09 L177-L179): directional sum rule. -/
theorem jetPartial_add (hD : UniqueDiffWithinAt ℝ D p)
    (hf : DifferentiableWithinAt ℝ f D p) (hg : DifferentiableWithinAt ℝ g D p)
    (e : ℝ × ℝ) :
    jetPartial D e (fun q => f q + g q) p =
      jetPartial D e f p + jetPartial D e g p := by
  simp [jetPartial, fderivWithin_fun_add hD hf hg]

/-- Graph node BNC09-02 (BNC09 L177-L179): directional scalar-multiple rule. -/
theorem jetPartial_const_mul (hD : UniqueDiffWithinAt ℝ D p)
    (hf : DifferentiableWithinAt ℝ f D p) (e : ℝ × ℝ) (a : ℝ) :
    jetPartial D e (fun q => a * f q) p = a * jetPartial D e f p := by
  simp [jetPartial, fderivWithin_const_mul hD hf]

/-- Graph node BNC09-02 (BNC09 L177-L179): directional derivative of a product at
its vanishing first factor; only continuity of the second factor is needed. -/
theorem jetPartial_mul_zero (hD : UniqueDiffWithinAt ℝ D p)
    (hf : DifferentiableWithinAt ℝ f D p) (hg : ContinuousWithinAt g D p)
    (hz : f p = 0) (e : ℝ × ℝ) :
    jetPartial D e (fun q => f q * g q) p = jetPartial D e f p * g p := by
  have h := hasFDerivWithinAt_mul_zero hf.hasFDerivWithinAt hg hz
  simp only [jetPartial, h.fderivWithin hD, smul_apply, smul_eq_mul]
  ring

/-- Graph node BNC09-02 (BNC09 L177-L179): the derivative of the first product
partial at a zero exists with f in C2 and g in C1. -/
theorem differentiableWithinAt_jetPartial_mul_zero
    (hf : ContDiffOn ℝ 2 f D) (hg : ContDiffOn ℝ 1 g D)
    (hD : UniqueDiffOn ℝ D) (hp : p ∈ D) (hz : f p = 0) (e : ℝ × ℝ) :
    DifferentiableWithinAt ℝ (jetPartial D e (fun q => f q * g q)) D p := by
  have df := hf.differentiableOn (by norm_num)
  have dg := hg.differentiableOn (by norm_num)
  have hdf := contDiffOn_jetPartial (n := 1) hf hD e
  have hdg := contDiffOn_jetPartial (n := 0) hg hD e
  have hleft := (hdf.differentiableOn (by norm_num) p hp).mul (dg p hp)
  have hright := (hasFDerivWithinAt_mul_zero (df p hp).hasFDerivWithinAt
    (hdg.continuousOn p hp) hz).differentiableWithinAt
  apply (hleft.add hright).congr
  · intro q hq
    exact jetPartial_mul (hD q hq) (df q hq) (dg q hq) e
  · exact jetPartial_mul (hD p hp) (df p hp) (dg p hp) e

/-- Graph node BNC09-02 (BNC09 L177-L179): second product partial at f=0;
no second derivative of g is assumed. This is the corner difference quotient. -/
theorem jetPartial_second_mul_zero
    (hf : ContDiffOn ℝ 2 f D) (hg : ContDiffOn ℝ 1 g D)
    (hD : UniqueDiffOn ℝ D) (hp : p ∈ D) (hz : f p = 0) (a b : ℝ × ℝ) :
    jetPartial D a (jetPartial D b (fun q => f q * g q)) p =
      jetPartial D a (jetPartial D b f) p * g p +
      jetPartial D b f p * jetPartial D a g p +
      jetPartial D a f p * jetPartial D b g p := by
  have df := hf.differentiableOn (by norm_num)
  have dg := hg.differentiableOn (by norm_num)
  have hdf := contDiffOn_jetPartial (n := 1) hf hD b
  have hdg := contDiffOn_jetPartial (n := 0) hg hD b
  have hright := (hasFDerivWithinAt_mul_zero (df p hp).hasFDerivWithinAt
    (hdg.continuousOn p hp) hz).differentiableWithinAt
  rw [jetPartial_congr (fun q hq => jetPartial_mul (hD q hq) (df q hq) (dg q hq) b) hp a]
  rw [jetPartial_add (f := fun q => jetPartial D b f q * g q)
    (g := fun q => f q * jetPartial D b g q) (hD p hp)
    ((hdf.differentiableOn (by norm_num) p hp).mul (dg p hp)) hright a,
    jetPartial_mul (hD p hp) (hdf.differentiableOn (by norm_num) p hp) (dg p hp) a,
    jetPartial_mul_zero (hD p hp) (df p hp) (hdg.continuousOn p hp) hz a]

/-- Graph node BNC09-02 (BNC09 L177-L179): the ordinary second product rule for
two C2 factors, used on the right side of the wave equation. -/
theorem jetPartial_second_mul
    (hf : ContDiffOn ℝ 2 f D) (hg : ContDiffOn ℝ 2 g D)
    (hD : UniqueDiffOn ℝ D) (hp : p ∈ D) (a b : ℝ × ℝ) :
    jetPartial D a (jetPartial D b (fun q => f q * g q)) p =
      jetPartial D a (jetPartial D b f) p * g p +
      jetPartial D b f p * jetPartial D a g p +
      jetPartial D a f p * jetPartial D b g p +
      f p * jetPartial D a (jetPartial D b g) p := by
  have df := hf.differentiableOn (by norm_num)
  have dg := hg.differentiableOn (by norm_num)
  have hdf := (contDiffOn_jetPartial (n := 1) hf hD b).differentiableOn (by norm_num)
  have hdg := (contDiffOn_jetPartial (n := 1) hg hD b).differentiableOn (by norm_num)
  rw [jetPartial_congr (fun q hq => jetPartial_mul (hD q hq) (df q hq) (dg q hq) b) hp a]
  rw [jetPartial_add (f := fun q => jetPartial D b f q * g q)
    (g := fun q => f q * jetPartial D b g q) (hD p hp) ((hdf p hp).mul (dg p hp)) ((df p hp).mul (hdg p hp)) a,
    jetPartial_mul (hD p hp) (hdf p hp) (dg p hp) a,
    jetPartial_mul (hD p hp) (df p hp) (hdg p hp) a]
  ring

/-- Graph node BNC09-02 (BNC09 L169, L177-L179): a second directional partial
is the derivative of the derivative map, applied to its two directions. -/
theorem jetPartial_second_eq
    (hf : ContDiffOn ℝ 2 f D) (hD : UniqueDiffOn ℝ D) (hp : p ∈ D) (a b : ℝ × ℝ) :
    jetPartial D a (jetPartial D b f) p =
      fderivWithin ℝ (fderivWithin ℝ f D) D p a b := by
  have h1 : ContDiffOn ℝ 1 (fderivWithin ℝ f D) D := hf.fderivWithin hD (by norm_num)
  have hd := h1.differentiableOn (by norm_num) p hp
  unfold jetPartial
  rw [fderivWithin_clm_apply (hD p hp) hd (differentiableWithinAt_const (c := b))]
  simp

/-- Graph node BNC09-02 (BNC09 L169, L177-L179): Schwarz symmetry of the outer
two directional partials, including the corner by. -/
theorem jetPartial_comm
    (hf : ContDiffOn ℝ 2 f D) (hD : UniqueDiffOn ℝ D) (hp : p ∈ D)
    (hpi : p ∈ closure (interior D)) (a b : ℝ × ℝ) :
    jetPartial D a (jetPartial D b f) p = jetPartial D b (jetPartial D a f) p := by
  rw [jetPartial_second_eq hf hD hp, jetPartial_second_eq hf hD hp]
  exact (hf p hp).isSymmSndFDerivWithinAt (by simp) hD hpi hp a b

/-- Graph node BNC09-02 (BNC09 L169, L177-L179): inner Schwarz symmetry at order
three, obtained by continuity from interior points rather than differentiating an identity
available only at the corner. -/
theorem jetPartial_comm_inner
    (hf : ContDiffOn ℝ 3 f D) (hD : UniqueDiffOn ℝ D) (hp : p ∈ D)
    (hpi : p ∈ closure (interior D)) (a b c : ℝ × ℝ) :
    jetPartial D a (jetPartial D b (jetPartial D c f)) p =
      jetPartial D a (jetPartial D c (jetPartial D b f)) p := by
  have hf2 : ContDiffOn ℝ 2 f D := hf.of_le (by norm_num)
  have hthird : ∀ a b c : ℝ × ℝ,
      ContinuousOn (jetPartial D a (jetPartial D b (jetPartial D c f))) D := by
    intro a b c
    exact (contDiffOn_jetPartial (n := 0)
      (contDiffOn_jetPartial (n := 1) (contDiffOn_jetPartial (n := 2) hf hD c) hD b) hD a).continuousOn
  have hdiff := (hthird a b c p hp).sub (hthird a c b p hp)
  have hz : (fun q => jetPartial D a (jetPartial D b (jetPartial D c f)) q -
      jetPartial D a (jetPartial D c (jetPartial D b f)) q) p = 0 := by
    apply (hdiff.mono interior_subset).eq_const_of_mem_closure hpi
    intro q hq
    have heq : jetPartial D b (jetPartial D c f) =ᶠ[𝓝 q]
        jetPartial D c (jetPartial D b f) := by
      filter_upwards [isOpen_interior.mem_nhds hq] with z hz
      exact jetPartial_comm hf2 hD (interior_subset hz) (subset_closure hz) b c
    have heq' := heq.fderivWithin_eq_of_nhds (𝕜 := ℝ) (s := D)
    exact sub_eq_zero.mpr (congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ => L a) heq')
  exact sub_eq_zero.mp hz

/-- Graph node BNC09-02 (BNC09 L177-L179): two partials commute with a scalar
multiple when the first partial is differentiable at the point. -/
theorem jetPartial_second_const_mul
    {b : ℝ × ℝ} (hf : DifferentiableOn ℝ f D)
    (hpf : DifferentiableWithinAt ℝ (jetPartial D b f) D p)
    (hD : UniqueDiffOn ℝ D) (hp : p ∈ D) (a : ℝ × ℝ) (t : ℝ) :
    jetPartial D a (jetPartial D b (fun q => t * f q)) p =
      t * jetPartial D a (jetPartial D b f) p := by
  rw [jetPartial_congr (fun q hq => jetPartial_const_mul (hD q hq) (hf q hq) b t) hp a,
    jetPartial_const_mul (hD p hp) hpf a t]

/-- Graph node BNC09-02 (BNC09 L177-L179): second directional partial sum rule. -/
theorem jetPartial_second_add
    (hf : ContDiffOn ℝ 2 f D) (hg : ContDiffOn ℝ 2 g D)
    (hD : UniqueDiffOn ℝ D) (hp : p ∈ D) (a b : ℝ × ℝ) :
    jetPartial D a (jetPartial D b (fun q => f q + g q)) p =
      jetPartial D a (jetPartial D b f) p + jetPartial D a (jetPartial D b g) p := by
  rw [jetPartial_congr (fun q hq => jetPartial_add (hD q hq)
    (hf.differentiableOn (by norm_num) q hq) (hg.differentiableOn (by norm_num) q hq) b) hp a]
  exact jetPartial_add (hD p hp)
    ((contDiffOn_jetPartial (n := 1) hf hD b).differentiableOn (by norm_num) p hp)
    ((contDiffOn_jetPartial (n := 1) hg hD b).differentiableOn (by norm_num) p hp) a

end CriticalCollapse.Ode4
