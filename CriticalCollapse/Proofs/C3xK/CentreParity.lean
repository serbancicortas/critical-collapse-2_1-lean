module

public import CriticalCollapse.Proofs.Gt36Q.Gluing
public import CriticalCollapse.Proofs.BPIds2.Geometry

@[expose] public section
namespace CriticalCollapse.C3xK
open Set BPIds2 Ode4 Gt36Q.Gluing

/-- BN-09 (BRANCH-NEGATIVE L.293–296): the regular-centre
conditions and solution give the GT-04 carrier. The side and
diagonal-segment clauses specify the source's one-sided centre neighbourhood. -/
theorem bn09_regularCentre {Λ : ℝ} {D : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hsol : IsDoubleNullSolution 3 Λ D Ω2 r φ)
    (hRC : GluingRegularCentre Λ D Ω2 r)
    (hside : ∀ p ∈ D, p.1 ≤ p.2) (hseg : HasCentreSegments D) :
    RegularCentre Λ D Ω2 r φ := by
  refine ⟨hsol.2.1, hsol.2.2.2.1.of_le (by norm_num),
    hsol.2.2.1.of_le (by norm_num), hsol.2.2.2.2.1.of_le (by norm_num),
    hsol.2.2.2.2.2.1, hside, ?_, hseg, hRC.radiusZero, hRC.massZero,
    fun p hp => (hsol.2.2.2.2.2.2 p hp).1,
    fun p hp => (hsol.2.2.2.2.2.2 p hp).2.1⟩
  intro p hp
  rcases (hside p hp).eq_or_lt with he | he
  · have ep : p = (p.1,p.1) := Prod.ext rfl he.symm
    rw [ep, hRC.radiusZero _ (ep ▸ hp)]
  · exact (hRC.radiusPositive p hp he).le

/-- BN-09 (BRANCH-NEGATIVE L.294–295): differentiation
of a centre identity f=c*g, including a one-sided centre endpoint. -/
theorem bn09_diagonal_relation {D : Set (ℝ × ℝ)} {f g : ℝ × ℝ → ℝ} {c t : ℝ}
    (hD : UniqueDiffOn ℝ D) (hseg : HasCentreSegments D)
    (hf : DifferentiableOn ℝ f D) (hg : DifferentiableOn ℝ g D)
    (he : ∀ s, (s,s) ∈ D → f (s,s) = c * g (s,s)) (hp : (t,t) ∈ D) :
    partialU D f (t,t) + partialV D f (t,t) =
      c * (partialU D g (t,t) + partialV D g (t,t)) := by
  have hd := (hf (t,t) hp).sub ((hg (t,t) hp).const_mul c)
  have hzero := Ode3.partialU_add_partialV_eq_zero_of_const_on_diagonal hd
    (fun s hs => sub_eq_zero.mpr (he s hs))
    (gt04_uniqueDiff_centreTrace hseg hp) (hD _ hp) hp
  have hu := jetPartial_const_mul (hD _ hp) (hg _ hp) (1,0) c
  have hv := jetPartial_const_mul (hD _ hp) (hg _ hp) (0,1) c
  change partialU D (fun q => c * g q) (t,t) = c * partialU D g (t,t) at hu
  change partialV D (fun q => c * g q) (t,t) = c * partialV D g (t,t) at hv
  change partialU D (fun q => f q - c * g q) (t,t) +
    partialV D (fun q => f q - c * g q) (t,t) = 0 at hzero
  rw [DoubleNull.partialU_sub (hD _ hp) (hf _ hp) ((hg _ hp).const_mul c),
    DoubleNull.partialV_sub (hD _ hp) (hf _ hp) ((hg _ hp).const_mul c), hu, hv] at hzero
  linarith

/-- BN-09 (BRANCH-NEGATIVE L.294–295): equal first
null partials on the centre imply equal pure second null partials. -/
theorem bn09_evenSecond {D : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ}
    (hD : UniqueDiffOn ℝ D) (hseg : HasCentreSegments D)
    (hcl : D ⊆ closure (interior D)) (hf : ContDiffOn ℝ 2 f D)
    (he : ∀ s, (s,s) ∈ D → partialU D f (s,s) = partialV D f (s,s))
    {t : ℝ} (hp : (t,t) ∈ D) :
    partialU D (partialU D f) (t,t) = partialV D (partialV D f) (t,t) := by
  have hU := DoubleNull.contDiffOn_partialU (n := 1) hf hD
  have hV := DoubleNull.contDiffOn_partialV (n := 1) hf hD
  have ht := bn09_diagonal_relation hD hseg (hU.differentiableOn (by norm_num))
    (hV.differentiableOn (by norm_num)) (c := 1) (by simpa using he) hp
  have hc := DoubleNull.partialU_partialV_comm hf hD hp (hcl hp)
  linarith

/-- BN-09 (BRANCH-NEGATIVE L.294–295): the mixed third
jets can be written as derivatives of the wave-equation left hand side. -/
theorem bn09_mixedThird {D : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ}
    (hD : UniqueDiffOn ℝ D) (hcl : D ⊆ closure (interior D))
    (hf : ContDiffOn ℝ 3 f D) {p : ℝ × ℝ} (hp : p ∈ D) :
    partialV D (partialU D (partialU D f)) p = partialU D (partialU D (partialV D f)) p ∧
    partialU D (partialV D (partialV D f)) p = partialV D (partialU D (partialV D f)) p := by
  constructor
  · exact (GGGou2.iterate_partialU_partialV_comm hD hcl 2 hf hp).symm
  · exact DoubleNull.partialU_partialV_comm
      (DoubleNull.contDiffOn_partialV (n := 2) hf hD) hD hp (hcl hp)

/-- BN-09 (BRANCH-NEGATIVE L.294–295): differentiating
second centre parity proves third centre parity once the differentiated mixed
forcing has the same parity. This helper is used with the actual field equations. -/
theorem bn09_thirdParity {D : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ} {c t : ℝ}
    (hD : UniqueDiffOn ℝ D) (hseg : HasCentreSegments D)
    (hcl : D ⊆ closure (interior D)) (hf : ContDiffOn ℝ 3 f D)
    (he : ∀ s, (s,s) ∈ D → partialU D (partialU D f) (s,s) =
      c * partialV D (partialV D f) (s,s))
    (hm : partialU D (partialU D (partialV D f)) (t,t) =
      c * partialV D (partialU D (partialV D f)) (t,t)) (hp : (t,t) ∈ D) :
    partialU D (partialU D (partialU D f)) (t,t) =
      c * partialV D (partialV D (partialV D f)) (t,t) := by
  have hU := DoubleNull.contDiffOn_partialU (n := 1)
    (DoubleNull.contDiffOn_partialU (n := 2) hf hD) hD
  have hV := DoubleNull.contDiffOn_partialV (n := 1)
    (DoubleNull.contDiffOn_partialV (n := 2) hf hD) hD
  have ht := bn09_diagonal_relation hD hseg (hU.differentiableOn (by norm_num))
    (hV.differentiableOn (by norm_num)) he hp
  obtain ⟨hc1,hc2⟩ := bn09_mixedThird hD hcl hf hp
  rw [hc1,hc2] at ht
  linarith

/-- BN-09 (BRANCH-NEGATIVE L.294–296): scalar second
parity and log-lapse parity through order two follow from the regular centre.
No normalization of the centre parameter is assumed. -/
theorem bn09_lowParity {Λ : ℝ} {D : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hsol : IsDoubleNullSolution 3 Λ D Ω2 r φ) (hRC : RegularCentre Λ D Ω2 r φ)
    (hcl : D ⊆ closure (interior D)) :
    let U := partialU D
    let V := partialV D
    let ω := fun q => Real.log (Ω2 q)
    (∀ t, (t,t) ∈ D → U φ (t,t) = V φ (t,t)) ∧
    (∀ t, (t,t) ∈ D → U (U φ) (t,t) = V (V φ) (t,t)) ∧
    (∀ t, (t,t) ∈ D → U ω (t,t) = V ω (t,t)) ∧
    (∀ t, (t,t) ∈ D → U (U ω) (t,t) = V (V ω) (t,t)) := by
  dsimp only
  have hD := hsol.2.1
  have hφ : ContDiffOn ℝ 2 φ D := hsol.2.2.2.2.1.of_le (by norm_num)
  have hω : ContDiffOn ℝ 2 (fun q => Real.log (Ω2 q)) D :=
    (hsol.2.2.1.log (fun p hp => (hsol.2.2.2.2.2.1 p hp).ne')).of_le (by norm_num)
  have hφ1 : ∀ t, (t,t) ∈ D → partialU D φ (t,t) = partialV D φ (t,t) := by
    intro t ht
    exact gt04_centre_scalarParity hRC ht
  have hω1 : ∀ t, (t,t) ∈ D → partialU D (fun q => Real.log (Ω2 q)) (t,t) =
      partialV D (fun q => Real.log (Ω2 q)) (t,t) := by
    intro t ht
    have he := (gt04_centre_rayParity hRC ht (hcl ht)
      (hsol.2.2.2.2.2.2 _ ht).2.2.2.1 (hsol.2.2.2.2.2.2 _ ht).2.2.2.2).1
    change partialV D (fun q => Real.log (Ω2 q)) (t,t) -
      partialU D (fun q => Real.log (Ω2 q)) (t,t) = 0 at he
    linarith
  exact ⟨hφ1, fun t ht => bn09_evenSecond hD hRC.segments hcl hφ hφ1 ht,
    hω1, fun t ht => bn09_evenSecond hD hRC.segments hcl hω hω1 ht⟩

/-- BN-09 (BRANCH-NEGATIVE L.294–295): the squared lapse
has equal first null partials at the centre, without centre normalization. -/
theorem bn09_lapseFirstParity {Λ : ℝ} {D : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hsol : IsDoubleNullSolution 3 Λ D Ω2 r φ) (hRC : RegularCentre Λ D Ω2 r φ)
    (hcl : D ⊆ closure (interior D)) {t : ℝ} (hp : (t,t) ∈ D) :
    partialU D Ω2 (t,t) = partialV D Ω2 (t,t) := by
  have he := (bn09_lowParity hsol hRC hcl).2.2.1 t hp
  have hd := hsol.2.2.1.differentiableOn (by norm_num) (t,t) hp
  have hpos := (hsol.2.2.2.2.2.1 _ hp).ne'
  rw [GT03.partialU_log (hsol.2.1 _ hp) hd hpos,
    GT03.partialV_log (hsol.2.1 _ hp) hd hpos] at he
  exact mul_left_cancel₀ (inv_ne_zero hpos) he

/-- BN-09 (BRANCH-NEGATIVE L.294–295): the first two
derivatives of the radius mixed forcing have odd centre parity. These are
computed from wave-r, not imposed as vertex assumptions. -/
theorem bn09_radiusMixedParity {Λ : ℝ} {D : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hsol : IsDoubleNullSolution 3 Λ D Ω2 r φ) (hRC : RegularCentre Λ D Ω2 r φ)
    (hcl : D ⊆ closure (interior D)) {t : ℝ} (hp : (t,t) ∈ D) :
    let U := partialU D
    let V := partialV D
    U (U (V r)) (t,t) = -V (U (V r)) (t,t) ∧
      U (U (U (V r))) (t,t) = -V (V (U (V r))) (t,t) := by
  dsimp only
  have hD := hsol.2.1
  have hΩ : ContDiffOn ℝ 2 Ω2 D := hsol.2.2.1.of_le (by norm_num)
  have hr : ContDiffOn ℝ 2 r D := hsol.2.2.2.1.of_le (by norm_num)
  have heq : EqOn (partialU D (partialV D r)) (fun q => (Λ/2) * (Ω2 q * r q)) D := by
    intro q hq
    have he := (hsol.2.2.2.2.2.2 q hq).2.1
    linarith
  have hd (e : ℝ × ℝ) := jetPartial_congr heq hp e
  have hd2 (e : ℝ × ℝ) := jetPartial_congr
    (fun q hq => jetPartial_congr heq hq e) hp e
  have hprod := hΩ.mul hr
  have hfirst (e : ℝ × ℝ) :
      jetPartial D e (partialU D (partialV D r)) (t,t) =
        (Λ/2) * (jetPartial D e Ω2 (t,t) * r (t,t) + Ω2 (t,t) * jetPartial D e r (t,t)) := by
    have he := hd e
    rw [jetPartial_const_mul (hD _ hp) (hprod.differentiableOn (by norm_num) _ hp) e (Λ/2),
      jetPartial_mul (hD _ hp) (hΩ.differentiableOn (by norm_num) _ hp)
        (hr.differentiableOn (by norm_num) _ hp) e] at he
    exact he
  have hsecond (e : ℝ × ℝ) :
      jetPartial D e (jetPartial D e (partialU D (partialV D r))) (t,t) =
        (Λ/2) * (jetPartial D e (jetPartial D e Ω2) (t,t) * r (t,t) +
          jetPartial D e Ω2 (t,t) * jetPartial D e r (t,t) +
          jetPartial D e Ω2 (t,t) * jetPartial D e r (t,t) +
          Ω2 (t,t) * jetPartial D e (jetPartial D e r) (t,t)) := by
    have he := hd2 e
    rw [jetPartial_second_const_mul (hprod.differentiableOn (by norm_num))
      ((contDiffOn_jetPartial (n := 1) hprod hD e).differentiableOn (by norm_num) _ hp)
      hD hp e (Λ/2), jetPartial_second_mul hΩ hr hD hp e e] at he
    exact he
  have h1U := hfirst (1,0)
  have h1V := hfirst (0,1)
  have h2U := hsecond (1,0)
  have h2V := hsecond (0,1)
  have hju : jetPartial D (1,0) = partialU D := rfl
  have hjv : jetPartial D (0,1) = partialV D := rfl
  simp only [hju,hjv] at h1U h1V h2U h2V
  have hr0 := hRC.radiusZero t hp
  have hr1 := (gt04_centre_firstOrder hRC hp).1
  have hr2 := (gt04_centre_secondOrder hRC hp (hcl hp)).2
  have hΩ1 := bn09_lapseFirstParity hsol hRC hcl hp
  rw [hr0] at h1U h1V h2U h2V
  rw [hr1] at h1U h2U
  rw [hr2,hΩ1] at h2U
  constructor <;> nlinarith [h1U,h1V,h2U,h2V]

/-- BN-09 (BRANCH-NEGATIVE L.294–295): pure radius
jets through order four have odd incoming/outgoing parity at every centre
point. This is the vertex-jet discharge for the radius. -/
theorem bn09_radiusParity {Λ : ℝ} {D : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hsol : IsDoubleNullSolution 3 Λ D Ω2 r φ) (hRC : RegularCentre Λ D Ω2 r φ)
    (hcl : D ⊆ closure (interior D)) :
    ∀ t, (t,t) ∈ D → ∀ j ≤ 4,
      ((partialU D)^[j] r) (t,t) = -((partialV D)^[j] r) (t,t) := by
  have hD := hsol.2.1
  have hr4 := hsol.2.2.2.1
  have hr3 : ContDiffOn ℝ 3 r D := hr4.of_le (by norm_num)
  have h2 : ∀ t, (t,t) ∈ D → partialU D (partialU D r) (t,t) =
      (-1) * partialV D (partialV D r) (t,t) := by
    intro t ht
    simpa using (gt04_centre_secondOrder hRC ht (hcl ht)).2
  have h3 : ∀ t, (t,t) ∈ D → partialU D (partialU D (partialU D r)) (t,t) =
      (-1) * partialV D (partialV D (partialV D r)) (t,t) := by
    intro t ht
    exact bn09_thirdParity hD hRC.segments hcl hr3 h2
      (by simpa using (bn09_radiusMixedParity hsol hRC hcl ht).1) ht
  have h4 : ∀ t, (t,t) ∈ D → partialU D (partialU D (partialU D (partialU D r))) (t,t) =
      -partialV D (partialV D (partialV D (partialV D r))) (t,t) := by
    intro t ht
    have hU := DoubleNull.contDiffOn_partialU (n := 1)
      (DoubleNull.contDiffOn_partialU (n := 2)
        (DoubleNull.contDiffOn_partialU (n := 3) hr4 hD) hD) hD
    have hV3 := DoubleNull.contDiffOn_partialV (n := 3) hr4 hD
    have hV := DoubleNull.contDiffOn_partialV (n := 1)
      (DoubleNull.contDiffOn_partialV (n := 2) hV3 hD) hD
    have htan := bn09_diagonal_relation hD hRC.segments (hU.differentiableOn (by norm_num))
      (hV.differentiableOn (by norm_num)) h3 ht
    have hleft : partialV D (partialU D (partialU D (partialU D r))) (t,t) =
        partialU D (partialU D (partialU D (partialV D r))) (t,t) :=
      (GGGou2.iterate_partialU_partialV_comm hD hcl 3 hr4 ht).symm
    have hright : partialU D (partialV D (partialV D (partialV D r))) (t,t) =
        partialV D (partialV D (partialU D (partialV D r))) (t,t) :=
      (Calc.iterate_partialV_partialU_comm hD hcl 2 hV3 ht).symm
    rw [hleft,hright] at htan
    have hm := (bn09_radiusMixedParity hsol hRC hcl ht).2
    linarith
  intro t ht j hj
  interval_cases j
  · simp [hRC.radiusZero t ht]
  · exact (gt04_centre_firstOrder hRC ht).1
  · simpa only [Function.iterate_succ_apply', Function.iterate_zero_apply, neg_one_mul] using h2 t ht
  · simpa only [Function.iterate_succ_apply', Function.iterate_zero_apply, neg_one_mul] using h3 t ht
  · exact h4 t ht

/-- BN-09 (BRANCH-NEGATIVE L.294–296): the derivative
of the wave-log-lapse forcing has even centre parity, using the scalar
first/second parity already derived from the regular centre. -/
theorem bn09_logMixedParity {Λ : ℝ} {D : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hsol : IsDoubleNullSolution 3 Λ D Ω2 r φ) (hRC : RegularCentre Λ D Ω2 r φ)
    (hcl : D ⊆ closure (interior D)) {t : ℝ} (hp : (t,t) ∈ D) :
    let U := partialU D
    let V := partialV D
    let ω := fun q => Real.log (Ω2 q)
    U (U (V ω)) (t,t) = V (U (V ω)) (t,t) := by
  dsimp only
  have hD := hsol.2.1
  have hφ : ContDiffOn ℝ 3 φ D := hsol.2.2.2.2.1
  have hP := DoubleNull.contDiffOn_partialU (n := 2) hφ hD
  have hQ := DoubleNull.contDiffOn_partialV (n := 2) hφ hD
  have hΩ := hsol.2.2.1
  let P := partialU D φ
  let Q := partialV D φ
  let ω := fun q => Real.log (Ω2 q)
  have heq : EqOn (partialU D (partialV D ω))
      (fun q => -1 * (P q * Q q) + (Λ/2) * Ω2 q) D := by
    intro q hq
    have he := (hsol.2.2.2.2.2.2 q hq).2.2.1
    change 2 * partialU D (partialV D ω) q = -2 * P q * Q q + Λ * Ω2 q at he
    linarith
  have hprod := hP.mul hQ
  have hder (e : ℝ × ℝ) :
      jetPartial D e (partialU D (partialV D ω)) (t,t) =
        -1 * (jetPartial D e P (t,t) * Q (t,t) + P (t,t) * jetPartial D e Q (t,t)) +
          (Λ/2) * jetPartial D e Ω2 (t,t) := by
    have he := jetPartial_congr heq hp e
    rw [jetPartial_add (f := fun q => -1 * (P q * Q q))
      (g := fun q => (Λ/2) * Ω2 q) (hD _ hp)
      ((hprod.differentiableOn (by norm_num) _ hp).const_mul (-1))
      ((hΩ.differentiableOn (by norm_num) _ hp).const_mul (Λ/2)) e,
      jetPartial_const_mul (hD _ hp) (hprod.differentiableOn (by norm_num) _ hp) e (-1),
      jetPartial_mul (hD _ hp) (hP.differentiableOn (by norm_num) _ hp)
        (hQ.differentiableOn (by norm_num) _ hp) e,
      jetPartial_const_mul (hD _ hp) (hΩ.differentiableOn (by norm_num) _ hp) e (Λ/2)] at he
    exact he
  have hU := hder (1,0)
  have hV := hder (0,1)
  have hju : jetPartial D (1,0) = partialU D := rfl
  have hjv : jetPartial D (0,1) = partialV D := rfl
  simp only [hju,hjv] at hU hV
  have hlow := bn09_lowParity hsol hRC hcl
  have hφ1 := hlow.1 t hp
  have hφ2 := hlow.2.1 t hp
  have hΩ1 := bn09_lapseFirstParity hsol hRC hcl hp
  have hmix := DoubleNull.partialU_partialV_comm (hφ.of_le (by norm_num)) hD hp (hcl hp)
  dsimp [P,Q] at hU hV
  rw [hφ1,hφ2,hΩ1,hmix] at hU
  rw [hφ1] at hV
  linarith

/-- BN-09 (BRANCH-NEGATIVE L.294–296): pure log-lapse
jets through order three have even incoming/outgoing centre parity. -/
theorem bn09_logParity {Λ : ℝ} {D : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hsol : IsDoubleNullSolution 3 Λ D Ω2 r φ) (hRC : RegularCentre Λ D Ω2 r φ)
    (hcl : D ⊆ closure (interior D)) :
    ∀ t, (t,t) ∈ D → ∀ j ≤ 3,
      ((partialU D)^[j] (fun q => Real.log (Ω2 q))) (t,t) =
        ((partialV D)^[j] (fun q => Real.log (Ω2 q))) (t,t) := by
  have hlow := bn09_lowParity hsol hRC hcl
  have hω := hsol.2.2.1.log (fun p hp => (hsol.2.2.2.2.2.1 p hp).ne')
  have h3 : ∀ t, (t,t) ∈ D →
      partialU D (partialU D (partialU D (fun q => Real.log (Ω2 q)))) (t,t) =
        partialV D (partialV D (partialV D (fun q => Real.log (Ω2 q)))) (t,t) := by
    intro t ht
    simpa only [one_mul] using bn09_thirdParity hsol.2.1 hRC.segments hcl hω (c := 1)
      (by simpa using hlow.2.2.2)
      (by simpa using bn09_logMixedParity hsol hRC hcl ht) ht
  intro t ht j hj
  interval_cases j
  · rfl
  · exact hlow.2.2.1 t ht
  · exact hlow.2.2.2 t ht
  · exact h3 t ht

/-- BN-09 (BRANCH-NEGATIVE L.290,295): equality of the
cone data gives equality of every available tangential jet, including the
one-sided cone endpoints. The regularity is on the original side domains. -/
theorem bn09_tangentialJets {DL DR : Set (ℝ × ℝ)} {a b : ℝ} {n : ℕ}
    {f g : ℝ × ℝ → ℝ} (hab : a < b)
    (hL : ∀ v ∈ Icc a b, (a,v) ∈ DL) (hR : ∀ v ∈ Icc a b, (a,v) ∈ DR)
    (hDL : UniqueDiffOn ℝ DL) (hDR : UniqueDiffOn ℝ DR)
    (hf : ContDiffOn ℝ n f DL) (hg : ContDiffOn ℝ n g DR)
    (he : ∀ v ∈ Icc a b, f (a,v) = g (a,v)) :
    ∀ j ≤ n, ∀ v ∈ Icc a b,
      ((partialV DL)^[j] f) (a,v) = ((partialV DR)^[j] g) (a,v) := by
  intro j
  induction j with
  | zero => intro _; exact he
  | succ j ih =>
    intro hj
    have hf' : ContDiffOn ℝ (1+j : ℕ) f DL := hf.of_le (by exact_mod_cast (show 1+j ≤ n by omega))
    have hg' : ContDiffOn ℝ (1+j : ℕ) g DR := hg.of_le (by exact_mod_cast (show 1+j ≤ n by omega))
    have hfj := Calc.contDiffOn_iterate_partialV hDL j 1 hf'
    have hgj := Calc.contDiffOn_iterate_partialV hDR j 1 hg'
    simpa only [Function.iterate_succ_apply'] using
      gt20_tangential_eq hab hL hR (hfj.differentiableOn (by norm_num))
        (hgj.differentiableOn (by norm_num)) (ih (by omega))

/-- The domain geometry in BN-09, BRANCH-NEGATIVE L.288–292 and
L.344–364, with the qualified-neighbourhood convention of. The
source's two closed sides are on u≤v and have the usual nondegenerate
one-sided centre segments and dense interiors. These fields contain only
domain geometry; no derivative, jet, equation, or estimate is assumed.
`bn09_triangular_geometry` below discharges all fields for the source cuts. -/
structure BN09Geometry (DL DR : Set (ℝ × ℝ)) (a b : ℝ) where
  outgoing : OutgoingGluingGeometry DL DR a b
  sideL : ∀ p ∈ DL, p.1 ≤ p.2
  sideR : ∀ p ∈ DR, p.1 ≤ p.2
  segmentsL : HasCentreSegments DL
  segmentsR : HasCentreSegments DR
  denseL : DL ⊆ closure (interior DL)
  denseR : DR ⊆ closure (interior DR)

/-- BN-09 (BRANCH-NEGATIVE L.293–300): matching cone
values and the two regular centres determine every radius/log-lapse vertex
jet required by GT-20. No initial jet equality is an input. -/
theorem bn09_vertexJets {DL DR : Set (ℝ × ℝ)} {a b Λ : ℝ}
    {ΩL rL φL ΩR rR φR : ℝ × ℝ → ℝ} (G : BN09Geometry DL DR a b)
    (hL : IsDoubleNullSolution 3 Λ DL ΩL rL φL)
    (hR : IsDoubleNullSolution 3 Λ DR ΩR rR φR)
    (hRCL : GluingRegularCentre Λ DL ΩL rL)
    (hRCR : GluingRegularCentre Λ DR ΩR rR)
    (hΩ : ∀ v ∈ Icc a b, ΩL (a,v) = ΩR (a,v))
    (hr : ∀ v ∈ Icc a b, rL (a,v) = rR (a,v)) :
    (∀ j ≤ 4, ((partialU DL)^[j] rL) (a,a) = ((partialU DR)^[j] rR) (a,a)) ∧
    (∀ j ≤ 3, ((partialU DL)^[j] (fun p => Real.log (ΩL p))) (a,a) =
      ((partialU DR)^[j] (fun p => Real.log (ΩR p))) (a,a)) := by
  have hseam : ∀ v ∈ Icc a b, (a,v) ∈ DL ∩ DR := by
    intro v hv
    rw [G.outgoing.interface]
    exact ⟨rfl,hv⟩
  have hmemL : ∀ v ∈ Icc a b, (a,v) ∈ DL := fun v hv => (hseam v hv).1
  have hmemR : ∀ v ∈ Icc a b, (a,v) ∈ DR := fun v hv => (hseam v hv).2
  have haa : a ∈ Icc a b := ⟨le_rfl,G.outgoing.nondegenerate.le⟩
  have hpL := hmemL a haa
  have hpR := hmemR a haa
  have hcL := bn09_regularCentre hL hRCL G.sideL G.segmentsL
  have hcR := bn09_regularCentre hR hRCR G.sideR G.segmentsR
  have hrV := bn09_tangentialJets G.outgoing.nondegenerate hmemL hmemR hL.2.1 hR.2.1
    hL.2.2.2.1 hR.2.2.2.1 hr
  have hωL := hL.2.2.1.log (fun p hp => (hL.2.2.2.2.2.1 p hp).ne')
  have hωR := hR.2.2.1.log (fun p hp => (hR.2.2.2.2.2.1 p hp).ne')
  have hωV := bn09_tangentialJets G.outgoing.nondegenerate hmemL hmemR hL.2.1 hR.2.1
    hωL hωR (fun v hv => congrArg Real.log (hΩ v hv))
  constructor
  · intro j hj
    rw [bn09_radiusParity hL hcL G.denseL a hpL j hj,
      bn09_radiusParity hR hcR G.denseR a hpR j hj, hrV j hj a haa]
  · intro j hj
    rw [bn09_logParity hL hcL G.denseL a hpL j hj,
      bn09_logParity hR hcR G.denseR a hpR j hj, hωV j hj a haa]

/-- BN-09 (BRANCH-NEGATIVE L.288–300): the glued lapse
and scalar are C³ and the radius C⁴ on the common one-sided neighbourhood
of the full outgoing cone, including its axis vertex. All vertex jets are
derived from the regular centres and matching field values. -/
theorem bn09_gluing {DL DR : Set (ℝ × ℝ)} {a b Λ : ℝ}
    {ΩL rL φL ΩR rR φR : ℝ × ℝ → ℝ} (G : BN09Geometry DL DR a b)
    (hL : IsDoubleNullSolution 3 Λ DL ΩL rL φL)
    (hR : IsDoubleNullSolution 3 Λ DR ΩR rR φR)
    (hRCL : GluingRegularCentre Λ DL ΩL rL)
    (hRCR : GluingRegularCentre Λ DR ΩR rR)
    (hΩ : ∀ v ∈ Icc a b, ΩL (a,v) = ΩR (a,v))
    (hr : ∀ v ∈ Icc a b, rL (a,v) = rR (a,v))
    (hφ : ∀ v ∈ Icc a b, φL (a,v) = φR (a,v)) :
    ∃ Ω r φ : ℝ × ℝ → ℝ,
      EqOn Ω ΩL DL ∧ EqOn Ω ΩR DR ∧ EqOn r rL DL ∧ EqOn r rR DR ∧
      EqOn φ φL DL ∧ EqOn φ φR DR ∧
      ContDiffOn ℝ 3 Ω (DL ∪ DR) ∧ ContDiffOn ℝ 4 r (DL ∪ DR) ∧
      ContDiffOn ℝ 3 φ (DL ∪ DR) := by
  obtain ⟨hrinit,hωinit⟩ := bn09_vertexJets G hL hR hRCL hRCR hΩ hr
  exact gt20_qualified_gluing G.outgoing hL hR hRCL hRCR hΩ hr hφ hrinit hωinit

/-- BN-09 (BRANCH-NEGATIVE L.344–364): the actual
closed cuts of a common centre triangle satisfy every neighbourhood and
centre-segment geometry field. No geometry is left as a consumer premise. -/
theorem bn09_triangular_geometry {A a b : ℝ} (hAa : A < a) (hab : a < b) :
    Nonempty (BN09Geometry (centreLeftPiece A a b) (CentreExt.centreTriangle a b) a b) := by
  obtain ⟨G⟩ := gt20_triangular_geometry hAa hab
  have hsegR : HasCentreSegments (CentreExt.centreTriangle a b) := by
    simpa only [univ_inter] using BPIds2.gt04_segments_inter_centreTriangle hab
      (U := univ) isOpen_univ
  have hsegA : HasCentreSegments (CentreExt.centreTriangle A a) := by
    simpa only [univ_inter] using BPIds2.gt04_segments_inter_centreTriangle hAa
      (U := univ) isOpen_univ
  have hsegL : HasCentreSegments (centreLeftPiece A a b) := by
    intro t ht
    have htA : (t,t) ∈ CentreExt.centreTriangle A a := ⟨ht.1.1,le_rfl,ht.2⟩
    have hmap : ∀ s, (s,s) ∈ CentreExt.centreTriangle A a → (s,s) ∈ centreLeftPiece A a b := by
      intro s hs
      exact ⟨⟨hs.1,le_rfl,hs.2.2.trans hab.le⟩,hs.2.2⟩
    obtain ⟨ε,hε,hforward | hback⟩ := hsegA t htA
    · exact ⟨ε,hε,Or.inl (fun s hs => hmap _ (hforward s hs))⟩
    · exact ⟨ε,hε,Or.inr (fun s hs => hmap _ (hback s hs))⟩
  exact ⟨⟨G,(fun _ hp => hp.1.2.1),(fun _ hp => hp.2.1),hsegL,hsegR,
    (gt20_centreLeft_geometry hAa hab).2.2.1,
    fun _ hp => CentreExt.mem_closure_interior_centreTriangle hab hp⟩⟩

/-- BN-09 (BRANCH-NEGATIVE L.288–300,344–364): the
concrete source triangle gluing. The only analytic inputs are the two C³
solutions, regular centres and equal cone values; C³/C⁴ gluing is the output. -/
theorem bn09_triangular_gluing {A a b Λ : ℝ} {ΩL rL φL ΩR rR φR : ℝ × ℝ → ℝ}
    (hAa : A < a) (hab : a < b)
    (hL : IsDoubleNullSolution 3 Λ (centreLeftPiece A a b) ΩL rL φL)
    (hR : IsDoubleNullSolution 3 Λ (CentreExt.centreTriangle a b) ΩR rR φR)
    (hRCL : GluingRegularCentre Λ (centreLeftPiece A a b) ΩL rL)
    (hRCR : GluingRegularCentre Λ (CentreExt.centreTriangle a b) ΩR rR)
    (hΩ : ∀ v ∈ Icc a b, ΩL (a,v) = ΩR (a,v))
    (hr : ∀ v ∈ Icc a b, rL (a,v) = rR (a,v))
    (hφ : ∀ v ∈ Icc a b, φL (a,v) = φR (a,v)) :
    ∃ Ω r φ : ℝ × ℝ → ℝ,
      EqOn Ω ΩL (centreLeftPiece A a b) ∧ EqOn Ω ΩR (CentreExt.centreTriangle a b) ∧
      EqOn r rL (centreLeftPiece A a b) ∧ EqOn r rR (CentreExt.centreTriangle a b) ∧
      EqOn φ φL (centreLeftPiece A a b) ∧ EqOn φ φR (CentreExt.centreTriangle a b) ∧
      ContDiffOn ℝ 3 Ω (CentreExt.centreTriangle A b) ∧
      ContDiffOn ℝ 4 r (CentreExt.centreTriangle A b) ∧
      ContDiffOn ℝ 3 φ (CentreExt.centreTriangle A b) := by
  obtain ⟨G⟩ := bn09_triangular_geometry hAa hab
  have hu : centreLeftPiece A a b ∪ CentreExt.centreTriangle a b =
      CentreExt.centreTriangle A b := by
    ext p
    constructor
    · rintro (hp | hp)
      · exact hp.1
      · exact ⟨hAa.le.trans hp.1,hp.2⟩
    · intro hp
      by_cases hpa : p.1 ≤ a
      · exact Or.inl ⟨hp,hpa⟩
      · exact Or.inr ⟨(lt_of_not_ge hpa).le,hp.2⟩
  simpa only [hu] using bn09_gluing G hL hR hRCL hRCR hΩ hr hφ

/-- BN-09 (BRANCH-NEGATIVE L.291–292): the
glued fields are C³/C⁴ on a relative neighbourhood of every point of the
truncated outgoing cone, including the centre and retained terminal endpoint. -/
theorem bn09_near_piece {DL DR : Set (ℝ × ℝ)} {a b Λ : ℝ}
    {ΩL rL φL ΩR rR φR : ℝ × ℝ → ℝ} (G : BN09Geometry DL DR a b)
    (hL : IsDoubleNullSolution 3 Λ DL ΩL rL φL)
    (hR : IsDoubleNullSolution 3 Λ DR ΩR rR φR)
    (hRCL : GluingRegularCentre Λ DL ΩL rL)
    (hRCR : GluingRegularCentre Λ DR ΩR rR)
    (hΩ : ∀ v ∈ Icc a b, ΩL (a,v) = ΩR (a,v))
    (hr : ∀ v ∈ Icc a b, rL (a,v) = rR (a,v))
    (hφ : ∀ v ∈ Icc a b, φL (a,v) = φR (a,v)) :
    ∃ Ω r φ : ℝ × ℝ → ℝ,
      EqOn Ω ΩL DL ∧ EqOn Ω ΩR DR ∧ EqOn r rL DL ∧ EqOn r rR DR ∧
      EqOn φ φL DL ∧ EqOn φ φR DR ∧
      ∀ v ∈ Icc a b, ∃ N ∈ nhdsWithin (a,v) (DL ∪ DR),
        ContDiffOn ℝ 3 Ω N ∧ ContDiffOn ℝ 4 r N ∧ ContDiffOn ℝ 3 φ N := by
  obtain ⟨Ω,r,φ,hΩL,hΩR,hrL,hrR,hφL,hφR,hΩc,hrc,hφc⟩ :=
    bn09_gluing G hL hR hRCL hRCR hΩ hr hφ
  exact ⟨Ω,r,φ,hΩL,hΩR,hrL,hrR,hφL,hφR,fun _ _ =>
    ⟨DL ∪ DR,self_mem_nhdsWithin,hΩc,hrc,hφc⟩⟩

/-- BN-09 (BRANCH-NEGATIVE L.291–292,344–364): for a
truncation W₁ strictly below the outer edge, one common glued triangle is
a neighbourhood of the entire truncated cone in the physical half-plane
u≤v. This includes the axis vertex, using the within-domain convention. -/
theorem bn09_triangular_near_truncation {A a b W₁ Λ : ℝ}
    {ΩL rL φL ΩR rR φR : ℝ × ℝ → ℝ}
    (hAa : A < a) (hab : a < b) (hW : W₁ < b)
    (hL : IsDoubleNullSolution 3 Λ (centreLeftPiece A a b) ΩL rL φL)
    (hR : IsDoubleNullSolution 3 Λ (CentreExt.centreTriangle a b) ΩR rR φR)
    (hRCL : GluingRegularCentre Λ (centreLeftPiece A a b) ΩL rL)
    (hRCR : GluingRegularCentre Λ (CentreExt.centreTriangle a b) ΩR rR)
    (hΩ : ∀ v ∈ Icc a b, ΩL (a,v) = ΩR (a,v))
    (hr : ∀ v ∈ Icc a b, rL (a,v) = rR (a,v))
    (hφ : ∀ v ∈ Icc a b, φL (a,v) = φR (a,v)) :
    ∃ Ω r φ : ℝ × ℝ → ℝ,
      EqOn Ω ΩL (centreLeftPiece A a b) ∧ EqOn Ω ΩR (CentreExt.centreTriangle a b) ∧
      EqOn r rL (centreLeftPiece A a b) ∧ EqOn r rR (CentreExt.centreTriangle a b) ∧
      EqOn φ φL (centreLeftPiece A a b) ∧ EqOn φ φR (CentreExt.centreTriangle a b) ∧
      ∃ N : Set (ℝ × ℝ), (∀ v ∈ Icc a W₁, N ∈ nhdsWithin (a,v) {p | p.1 ≤ p.2}) ∧
        ContDiffOn ℝ 3 Ω N ∧ ContDiffOn ℝ 4 r N ∧ ContDiffOn ℝ 3 φ N := by
  obtain ⟨Ω,r,φ,hΩL,hΩR,hrL,hrR,hφL,hφR,hΩc,hrc,hφc⟩ :=
    bn09_triangular_gluing hAa hab hL hR hRCL hRCR hΩ hr hφ
  refine ⟨Ω,r,φ,hΩL,hΩR,hrL,hrR,hφL,hφR,CentreExt.centreTriangle A b,?_,hΩc,hrc,hφc⟩
  intro v hv
  have hopen : IsOpen {p : ℝ × ℝ | A < p.1 ∧ p.2 < b} :=
    (isOpen_lt continuous_const continuous_fst).inter (isOpen_lt continuous_snd continuous_const)
  have hnear := hopen.mem_nhds (show A < (a,v).1 ∧ (a,v).2 < b from ⟨hAa,hv.2.trans_lt hW⟩)
  apply Filter.mem_of_superset (inter_mem_nhdsWithin {p : ℝ × ℝ | p.1 ≤ p.2} hnear)
  intro p hp
  exact ⟨hp.2.1.le,hp.1,hp.2.2.le⟩

end CriticalCollapse.C3xK
