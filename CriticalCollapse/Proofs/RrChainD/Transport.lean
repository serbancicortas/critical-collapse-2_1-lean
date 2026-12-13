module

public import CriticalCollapse.Proofs.RrChainD.RaychaudhuriJets
public import CriticalCollapse.Proofs.Rrx294.ApproximateWithin

@[expose] public section
namespace CriticalCollapse.RrChainD
open Set DoubleNull Rrx294

/-- Graph nodes STRIP2-G/STRIP2-J (STRIP2-CLOSE sections 4.2--4.6):
every closed-strip point is approached from the interior. This supplies
one-sided Schwarz commutation on all four edges and at all corners. -/
theorem strip2_closureInterior {uIn uEnd wEnd : ℝ}
    (hu : uIn < uEnd) (hw : wEnd < 0) :
    closure (interior (strip2 uIn uEnd wEnd)) = strip2 uIn uEnd wEnd := by
  rw [strip2_eq_prod, interior_prod_eq, interior_Icc, interior_Icc,
    closure_prod_eq, closure_Ioo hu.ne, closure_Ioo hw.ne]

/-- Graph node STRIP2-G (STRIP2-CLOSE section 4.3): the first logarithmic
lapse jet has the source ingoing transport derivative. The equation holds
within the closed solution domain. -/
theorem strip2G_lapseTransport {Λ : ℝ} {D : Set (ℝ × ℝ)}
    {Ω r φ : ℝ × ℝ → ℝ} (hsol : IsDoubleNullSolution 3 Λ D Ω r φ)
    {p : ℝ × ℝ} (hp : p ∈ D) :
    partialU D (partialV D (fun q => Real.log (Ω q))) p =
      -partialU D φ p * partialV D φ p + (Λ / 2) * Ω p := by
  have H := (hsol.2.2.2.2.2.2 p hp).2.2.1
  linarith

/-- Graph node STRIP2-G (STRIP2-CLOSE section 4.4): differentiate the
lapse transport once in the outgoing direction. The C3 source regularity
justifies Schwarz commutation, including at points on the closed edges. -/
theorem strip2G_secondLapseTransport {Λ : ℝ} {D : Set (ℝ × ℝ)}
    {Ω r φ : ℝ × ℝ → ℝ} (hsol : IsDoubleNullSolution 3 Λ D Ω r φ)
    {p : ℝ × ℝ} (hp : p ∈ D) (hpi : p ∈ closure (interior D)) :
    partialU D (partialV D (partialV D (fun q => Real.log (Ω q)))) p =
      -(partialU D (partialV D φ) p * partialV D φ p) -
      partialU D φ p * partialV D (partialV D φ) p +
      (Λ / 2) * Ω p * partialV D (fun q => Real.log (Ω q)) p := by
  have hD := hsol.2.1
  obtain ⟨hf, hl, _⟩ := strip2G_regularity hsol
  have hl1 : ContDiffOn ℝ 2 (partialV D (fun q => Real.log (Ω q))) D :=
    contDiffOn_partialV (n := 2) hl hD
  have hf2 : ContDiffOn ℝ 2 φ D := hf.of_le (by norm_num)
  have dU := differentiableWithinAt_partialU hf2 hD hp
  have dV := differentiableWithinAt_partialV hf2 hD hp
  have dO := hsol.2.2.1.differentiableOn (by norm_num) p hp
  have H := partialV_congr (fun q hq => strip2G_lapseTransport hsol hq) hp
  have eneg : partialV D (fun q => -partialU D φ q * partialV D φ q) p =
      -(partialV D (partialU D φ) p * partialV D φ p) -
        partialU D φ p * partialV D (partialV D φ) p := by
    have E := partialV_mul (f := partialU D φ) (g := partialV D φ) (hD p hp) dU dV
    have N := GT03.partialV_const_mul (g := fun q => partialU D φ q * partialV D φ q)
      (-1) (hD p hp) (dU.mul dV)
    simp only [neg_mul, one_mul] at N
    simpa only [neg_mul, neg_add, sub_eq_add_neg] using N.trans (congrArg Neg.neg E)
  rw [partialV_add (f := fun q => -partialU D φ q * partialV D φ q)
    (g := fun q => (Λ / 2) * Ω q) (hD p hp) (dU.neg.mul dV) (dO.const_mul (Λ / 2)),
    eneg, GT03.partialV_const_mul (Λ / 2) (hD p hp) dO] at H
  rw [← partialU_partialV_comm hf2 hD hp hpi] at H
  rw [← partialU_partialV_comm hl1 hD hp hpi] at H
  have eO := GT03.partialV_log (hD p hp) dO (hsol.2.2.2.2.2.1 p hp).ne'
  have eOn := (hsol.2.2.2.2.2.1 p hp).ne'
  rw [eO]
  field_simp [eOn] at H ⊢
  nlinarith [H]

/-- Graph node STRIP2-G (STRIP2-CLOSE sections 4.2--4.4): fundamental
theorem of calculus for a horizontal source trace, with only within-domain
derivatives. The integral may start at any point of the closed strip. -/
theorem strip2_horizontalIntegral {uIn uEnd wEnd u w : ℝ}
    {f g : ℝ × ℝ → ℝ}
    (hp : (u,w) ∈ strip2 uIn uEnd wEnd)
    (hf : DifferentiableOn ℝ f (strip2 uIn uEnd wEnd))
    (hg : ContinuousOn g (strip2 uIn uEnd wEnd))
    (hder : ∀ q ∈ strip2 uIn uEnd wEnd, partialU (strip2 uIn uEnd wEnd) f q = g q) :
    f (u,w) = f (uEnd,w) - ∫ s in u..uEnd, g (s,w) := by
  have hm : MapsTo (fun s => (s,w)) (Icc u uEnd) (strip2 uIn uEnd wEnd) := by
    intro s hs
    exact ⟨hp.1.trans hs.1, hs.2, hp.2.2⟩
  have hpath : ContinuousOn (fun s : ℝ => (s,w)) (Icc u uEnd) :=
    continuousOn_id.prodMk continuousOn_const
  have hc := hf.continuousOn.comp hpath hm
  have hg' := hg.comp hpath hm
  have hd : ∀ s ∈ Ioo u uEnd,
      HasDerivAt (fun t => f (t,w)) (g (s,w)) s := by
    intro s hs
    have hq := hm ⟨hs.1.le, hs.2.le⟩
    have H := strip2_horizontalTrace hq (hf (s,w) hq)
    rw [hder (s,w) hq] at H
    exact H.hasDerivAt (Icc_mem_nhds (hp.1.trans_lt hs.1) hs.2)
  have hgU : ContinuousOn (fun s => g (s,w)) (uIcc u uEnd) := by
    simpa only [uIcc_of_le hp.2.1, Function.comp_def] using hg'
  have HI := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hp.2.1 hc hd
    hgU.intervalIntegrable
  dsimp only [Function.comp_def] at HI
  linarith

/-- Graph node STRIP2-G (STRIP2-CLOSE section 4.3): the exact restarted
lapse formula retains its outgoing-cone term. All four edges are included;
no estimate or vanishing of the initial term is assumed. -/
theorem strip2G_lapseIntegral {Λ uIn uEnd wEnd u w : ℝ}
    {Ω r φ : ℝ × ℝ → ℝ}
    (hsol : IsDoubleNullSolution 3 Λ (strip2 uIn uEnd wEnd) Ω r φ)
    (hp : (u,w) ∈ strip2 uIn uEnd wEnd) :
    partialV (strip2 uIn uEnd wEnd) (fun q => Real.log (Ω q)) (u,w) =
      partialV (strip2 uIn uEnd wEnd) (fun q => Real.log (Ω q)) (uEnd,w) -
      ∫ s in u..uEnd,
        (-partialU (strip2 uIn uEnd wEnd) φ (s,w) *
          partialV (strip2 uIn uEnd wEnd) φ (s,w) + (Λ / 2) * Ω (s,w)) := by
  have hD := hsol.2.1
  obtain ⟨hf, hl, _⟩ := strip2G_regularity hsol
  have hfU := contDiffOn_partialU (n := 2) hf hD
  have hfV := contDiffOn_partialV (n := 2) hf hD
  have hlV := contDiffOn_partialV (n := 2) hl hD
  exact strip2_horizontalIntegral hp (hlV.differentiableOn (by norm_num))
    ((hfU.continuousOn.neg.mul hfV.continuousOn).add
      (hsol.2.2.1.continuousOn.const_mul (Λ / 2)))
    (fun q hq => strip2G_lapseTransport hsol hq)

/-- Graph node STRIP2-G (STRIP2-CLOSE section 4.4): the restarted
second-lapse formula, with its complete outgoing datum and both scalar
source terms. No datum is set to zero at the matching cone. -/
theorem strip2G_secondLapseIntegral {Λ uIn uEnd wEnd u w : ℝ}
    {Ω r φ : ℝ × ℝ → ℝ}
    (hu : uIn < uEnd) (hw : wEnd < 0)
    (hsol : IsDoubleNullSolution 3 Λ (strip2 uIn uEnd wEnd) Ω r φ)
    (hp : (u,w) ∈ strip2 uIn uEnd wEnd) :
    let D := strip2 uIn uEnd wEnd
    let U := partialU D
    let V := partialV D
    let lΩ := fun q => Real.log (Ω q)
    V (V lΩ) (u,w) = V (V lΩ) (uEnd,w) -
      ∫ s in u..uEnd, (-(U (V φ) (s,w) * V φ (s,w)) -
        U φ (s,w) * V (V φ) (s,w) + (Λ / 2) * Ω (s,w) * V lΩ (s,w)) := by
  let D := strip2 uIn uEnd wEnd
  let U := partialU D
  let V := partialV D
  let lΩ := fun q => Real.log (Ω q)
  have hD := hsol.2.1
  obtain ⟨hf, hl, _⟩ := strip2G_regularity hsol
  have hfU := contDiffOn_partialU (n := 2) hf hD
  have hfV := contDiffOn_partialV (n := 2) hf hD
  have hfVV := contDiffOn_partialV (n := 1) hfV hD
  have hfUV := contDiffOn_partialU (n := 1) hfV hD
  have hlV := contDiffOn_partialV (n := 2) hl hD
  have hlVV := contDiffOn_partialV (n := 1) hlV hD
  exact strip2_horizontalIntegral hp (hlVV.differentiableOn (by norm_num))
    (((hfUV.continuousOn.mul hfV.continuousOn).neg.sub
      (hfU.continuousOn.mul hfVV.continuousOn)).add
      ((hsol.2.2.1.continuousOn.const_mul (Λ / 2)).mul hlV.continuousOn))
    (fun q hq => strip2G_secondLapseTransport hsol hq
      (by rwa [strip2_closureInterior hu hw]))

/-- Graph node STRIP2-G (STRIP2-CLOSE section 4.2): the outgoing scalar
transport after multiplication by the positive square root of the radius.
This is derived from the scalar wave equation within the actual domain. -/
theorem strip2G_scalarSqrtTransport {Λ : ℝ} {D : Set (ℝ × ℝ)}
    {Ω r φ : ℝ × ℝ → ℝ} (hsol : IsDoubleNullSolution 3 Λ D Ω r φ)
    {p : ℝ × ℝ} (hp : p ∈ D) (hrp : 0 < r p) :
    partialU D (fun q => Real.sqrt (r q) * partialV D φ q) p =
      -(partialV D r p * partialU D φ p) / (2 * Real.sqrt (r p)) := by
  have hD := hsol.2.1
  have dr := hsol.2.2.2.1.differentiableOn (by norm_num) p hp
  have hf2 : ContDiffOn ℝ 2 φ D := hsol.2.2.2.2.1.of_le (by norm_num)
  have dV := differentiableWithinAt_partialV hf2 hD hp
  have dS := dr.sqrt hrp.ne'
  have eS : partialU D (fun q => Real.sqrt (r q)) p =
      partialU D r p / (2 * Real.sqrt (r p)) := by
    have H := dr.hasFDerivWithinAt.sqrt hrp.ne'
    have E := partialU_eq_of_hasFDerivWithinAt H (hD p hp)
    simpa [partialU, div_eq_mul_inv, mul_comm] using E
  rw [partialU_mul (hD p hp) dS dV, eS]
  have H := (hsol.2.2.2.2.2.2 p hp).1
  have hs := Real.sqrt_pos.mpr hrp
  field_simp [hs.ne']
  rw [Real.sq_sqrt hrp.le]
  linarith

/-- Graph node STRIP2-G (STRIP2-CLOSE section 4.2): the companion
outgoing-direction transport of the ingoing scalar jet. The closed-domain
Schwarz premise is geometric and holds on the source rectangle. -/
theorem strip2G_scalarSqrtCompanion {Λ : ℝ} {D : Set (ℝ × ℝ)}
    {Ω r φ : ℝ × ℝ → ℝ} (hsol : IsDoubleNullSolution 3 Λ D Ω r φ)
    {p : ℝ × ℝ} (hp : p ∈ D) (hpi : p ∈ closure (interior D))
    (hrp : 0 < r p) :
    partialV D (fun q => Real.sqrt (r q) * partialU D φ q) p =
      -(partialU D r p * partialV D φ p) / (2 * Real.sqrt (r p)) := by
  have hD := hsol.2.1
  have dr := hsol.2.2.2.1.differentiableOn (by norm_num) p hp
  have hf2 : ContDiffOn ℝ 2 φ D := hsol.2.2.2.2.1.of_le (by norm_num)
  have dU := differentiableWithinAt_partialU hf2 hD hp
  have dS := dr.sqrt hrp.ne'
  have eS : partialV D (fun q => Real.sqrt (r q)) p =
      partialV D r p / (2 * Real.sqrt (r p)) := by
    have H := dr.hasFDerivWithinAt.sqrt hrp.ne'
    have E := partialV_eq_of_hasFDerivWithinAt H (hD p hp)
    simpa [partialV, div_eq_mul_inv, mul_comm] using E
  rw [partialV_mul (hD p hp) dS dU, eS,
    ← partialU_partialV_comm hf2 hD hp hpi]
  have H := (hsol.2.2.2.2.2.2 p hp).1
  have hs := Real.sqrt_pos.mpr hrp
  field_simp [hs.ne']
  rw [Real.sq_sqrt hrp.le]
  linarith

/-- Graph node STRIP2-G (STRIP2-CLOSE section 4.2): exact restarted
scalar formula from the outgoing cone. The square-root denominator is
positive throughout the actual closed strip, and the boundary term remains. -/
theorem strip2G_scalarSqrtIntegral {Λ uIn uEnd wEnd u w : ℝ}
    {Ω r φ : ℝ × ℝ → ℝ}
    (hsol : IsDoubleNullSolution 3 Λ (strip2 uIn uEnd wEnd) Ω r φ)
    (hrpos : ∀ q ∈ strip2 uIn uEnd wEnd, 0 < r q)
    (hp : (u,w) ∈ strip2 uIn uEnd wEnd) :
    let D := strip2 uIn uEnd wEnd
    Real.sqrt (r (u,w)) * partialV D φ (u,w) =
      Real.sqrt (r (uEnd,w)) * partialV D φ (uEnd,w) -
      ∫ s in u..uEnd, (-(partialV D r (s,w) * partialU D φ (s,w)) /
        (2 * Real.sqrt (r (s,w)))) := by
  have hD := hsol.2.1
  obtain ⟨hf, _, hr⟩ := strip2G_regularity hsol
  have hfU := contDiffOn_partialU (n := 2) hf hD
  have hfV := contDiffOn_partialV (n := 2) hf hD
  have hrV := contDiffOn_partialV (n := 3) hr hD
  have hs := hr.continuousOn.sqrt
  exact strip2_horizontalIntegral hp
    (fun q hq => ((hr.differentiableOn (by norm_num) q hq).sqrt (hrpos q hq).ne').mul
      (hfV.differentiableOn (by norm_num) q hq))
    (((hrV.continuousOn.mul hfU.continuousOn).neg).div
      (hs.const_mul 2) (fun q hq => mul_ne_zero (by norm_num)
        (Real.sqrt_pos.mpr (hrpos q hq)).ne'))
    (fun q hq => strip2G_scalarSqrtTransport hsol hq (hrpos q hq))

/-- Graph node STRIP2-G (STRIP2-CLOSE section 4.2): outgoing FTC on
the source rectangle using its frozen within-domain derivative, including
the incoming edge and the w=0 endpoint. -/
theorem strip2_verticalIntegral {uIn uEnd wEnd u w : ℝ}
    {f g : ℝ × ℝ → ℝ}
    (hp : (u,w) ∈ strip2 uIn uEnd wEnd)
    (hf : DifferentiableOn ℝ f (strip2 uIn uEnd wEnd))
    (hg : ContinuousOn g (strip2 uIn uEnd wEnd))
    (hder : ∀ q ∈ strip2 uIn uEnd wEnd, partialV (strip2 uIn uEnd wEnd) f q = g q) :
    f (u,w) = f (u,wEnd) + ∫ s in wEnd..w, g (u,s) := by
  have hm : MapsTo (fun s => (u,s)) (Icc wEnd w) (strip2 uIn uEnd wEnd) := by
    intro s hs
    exact ⟨hp.1, hp.2.1, hs.1, hs.2.trans hp.2.2.2⟩
  have hpath : ContinuousOn (fun s : ℝ => (u,s)) (Icc wEnd w) :=
    continuousOn_const.prodMk continuousOn_id
  have hc := hf.continuousOn.comp hpath hm
  have hg' := hg.comp hpath hm
  have hd : ∀ s ∈ Ioo wEnd w,
      HasDerivAt (fun t => f (u,t)) (g (u,s)) s := by
    intro s hs
    have hq := hm ⟨hs.1.le, hs.2.le⟩
    have hcpath : HasDerivWithinAt (fun t : ℝ => ((u,t) : ℝ × ℝ))
        (0,1) (Icc wEnd w) s := by
      simpa using (hasDerivWithinAt_const s (Icc wEnd w) u).prodMk
        (hasDerivWithinAt_id s (Icc wEnd w))
    have H := (hf (u,s) hq).hasFDerivWithinAt.comp_hasDerivWithinAt s hcpath hm
    change HasDerivWithinAt (fun t => f (u,t))
      (partialV (strip2 uIn uEnd wEnd) f (u,s)) (Icc wEnd w) s at H
    rw [hder (u,s) hq] at H
    exact H.hasDerivAt (Icc_mem_nhds hs.1 hs.2)
  have hgU : ContinuousOn (fun s => g (u,s)) (uIcc wEnd w) := by
    simpa only [uIcc_of_le hp.2.2.1, Function.comp_def] using hg'
  have HI := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hp.2.2.1 hc hd
    hgU.intervalIntegrable
  dsimp only [Function.comp_def] at HI
  linarith

/-- Graph node STRIP2-G (STRIP2-CLOSE section 4.2): exact scalar
companion formula restarted at the incoming edge. Together with the
horizontal formula this is the actual coupled G1/S1 transport system. -/
theorem strip2G_scalarSqrtCompanionIntegral {Λ uIn uEnd wEnd u w : ℝ}
    {Ω r φ : ℝ × ℝ → ℝ}
    (hu : uIn < uEnd) (hw : wEnd < 0)
    (hsol : IsDoubleNullSolution 3 Λ (strip2 uIn uEnd wEnd) Ω r φ)
    (hrpos : ∀ q ∈ strip2 uIn uEnd wEnd, 0 < r q)
    (hp : (u,w) ∈ strip2 uIn uEnd wEnd) :
    let D := strip2 uIn uEnd wEnd
    Real.sqrt (r (u,w)) * partialU D φ (u,w) =
      Real.sqrt (r (u,wEnd)) * partialU D φ (u,wEnd) +
      ∫ s in wEnd..w, (-(partialU D r (u,s) * partialV D φ (u,s)) /
        (2 * Real.sqrt (r (u,s)))) := by
  have hD := hsol.2.1
  obtain ⟨hf, _, hr⟩ := strip2G_regularity hsol
  have hfU := contDiffOn_partialU (n := 2) hf hD
  have hfV := contDiffOn_partialV (n := 2) hf hD
  have hrU := contDiffOn_partialU (n := 3) hr hD
  have hs := hr.continuousOn.sqrt
  exact strip2_verticalIntegral hp
    (fun q hq => ((hr.differentiableOn (by norm_num) q hq).sqrt (hrpos q hq).ne').mul
      (hfU.differentiableOn (by norm_num) q hq))
    (((hrU.continuousOn.mul hfV.continuousOn).neg).div
      (hs.const_mul 2) (fun q hq => mul_ne_zero (by norm_num)
        (Real.sqrt_pos.mpr (hrpos q hq)).ne'))
    (fun q hq => strip2G_scalarSqrtCompanion hsol hq
      (by rwa [strip2_closureInterior hu hw]) (hrpos q hq))

/-- Graph node STRIP2-J (STRIP2-CLOSE section 5.2): twice outgoing
differentiation distributes over the source linear combination on the
closed domain. This helper uses only C2 regularity. -/
theorem strip2_secondVLinear {D : Set (ℝ × ℝ)} {f g : ℝ × ℝ → ℝ}
    (hD : UniqueDiffOn ℝ D) (hf : ContDiffOn ℝ 2 f D) (hg : ContDiffOn ℝ 2 g D)
    {p : ℝ × ℝ} (hp : p ∈ D) (A B : ℝ) :
    partialV D (partialV D (fun q => A*f q+B*g q)) p =
      A*partialV D (partialV D f) p+B*partialV D (partialV D g) p := by
  have E : EqOn (partialV D (fun q => A*f q+B*g q))
      (fun q => A*partialV D f q+B*partialV D g q) D := by
    intro q hq
    have df := hf.differentiableOn (by norm_num) q hq
    have dg := hg.differentiableOn (by norm_num) q hq
    rw [partialV_add (f := fun t => A*f t) (g := fun t => B*g t)
      (hD q hq) (df.const_mul A) (dg.const_mul B),
      GT03.partialV_const_mul A (hD q hq) df,
      GT03.partialV_const_mul B (hD q hq) dg]
  have df := differentiableWithinAt_partialV hf hD hp
  have dg := differentiableWithinAt_partialV hg hD hp
  rw [partialV_congr E hp,
    partialV_add (f := fun t => A*partialV D f t) (g := fun t => B*partialV D g t)
      (hD p hp) (df.const_mul A) (dg.const_mul B),
    GT03.partialV_const_mul A (hD p hp) df,
    GT03.partialV_const_mul B (hD p hp) dg]

/-- Graph node STRIP2-J (STRIP2-CLOSE section 5.2): the full second
outgoing Leibniz rule, including the coefficient two, for the scalar source
product. Derivatives and congruence are taken within the original domain. -/
theorem strip2_secondVProduct {D : Set (ℝ × ℝ)} {f g : ℝ × ℝ → ℝ}
    (hD : UniqueDiffOn ℝ D) (hf : ContDiffOn ℝ 2 f D) (hg : ContDiffOn ℝ 2 g D)
    {p : ℝ × ℝ} (hp : p ∈ D) :
    partialV D (partialV D (fun q => f q*g q)) p =
      partialV D (partialV D f) p*g p+2*partialV D f p*partialV D g p+
      f p*partialV D (partialV D g) p := by
  have E : EqOn (partialV D (fun q => f q*g q))
      (fun q => partialV D f q*g q+f q*partialV D g q) D := by
    intro q hq
    exact partialV_mul (hD q hq) (hf.differentiableOn (by norm_num) q hq)
      (hg.differentiableOn (by norm_num) q hq)
  have df := hf.differentiableOn (by norm_num) p hp
  have dg := hg.differentiableOn (by norm_num) p hp
  have dfV := differentiableWithinAt_partialV hf hD hp
  have dgV := differentiableWithinAt_partialV hg hD hp
  rw [partialV_congr E hp,
    partialV_add (f := fun q => partialV D f q*g q) (g := fun q => f q*partialV D g q)
      (hD p hp) (dfV.mul dg) (df.mul dgV),
    partialV_mul (f := partialV D f) (g := g) (hD p hp) dfV dg,
    partialV_mul (f := f) (g := partialV D g) (hD p hp) df dgV]
  ring

/-- Graph node STRIP2-J (STRIP2-CLOSE section 5.2): the lapse source
second jet equals Omega squared times the full logarithmic combination.
This derives both terms rather than assuming an exponential-jet formula. -/
theorem strip2J_lapseSecondExponential {Λ : ℝ} {D : Set (ℝ × ℝ)}
    {Ω r φ : ℝ × ℝ → ℝ} (hsol : IsDoubleNullSolution 3 Λ D Ω r φ)
    {p : ℝ × ℝ} (hp : p ∈ D) :
    partialV D (partialV D Ω) p = Ω p *
      (partialV D (partialV D (fun q => Real.log (Ω q))) p+
        (partialV D (fun q => Real.log (Ω q)) p)^2) := by
  have hD := hsol.2.1
  obtain ⟨_, hl, _⟩ := strip2G_regularity hsol
  have E : EqOn (partialV D Ω)
      (fun q => Ω q*partialV D (fun t => Real.log (Ω t)) q) D := by
    intro q hq
    have H := GT03.partialV_log (hD q hq)
      (hsol.2.2.1.differentiableOn (by norm_num) q hq) (hsol.2.2.2.2.2.1 q hq).ne'
    dsimp only
    rw [H]
    have hne := (hsol.2.2.2.2.2.1 q hq).ne'
    field_simp
  have dO := hsol.2.2.1.differentiableOn (by norm_num) p hp
  have hl2 : ContDiffOn ℝ 2 (fun q => Real.log (Ω q)) D := hl.of_le (by norm_num)
  have dL := differentiableWithinAt_partialV hl2 hD hp
  rw [partialV_congr E hp, partialV_mul (hD p hp) dO dL, E hp]
  ring

/-- Graph node STRIP2-J (STRIP2-CLOSE section 5.2, L3-integ): expand
the exact twice-outgoing-differentiated lapse source using scalar jets
through order three. No joint C4 logarithmic-lapse hypothesis is added.
This supplies the integrand; the integrated third-lapse formula still
requires differentiation under the two-dimensional transport integral. -/
theorem strip2J_lapseSource {Λ uIn uEnd wEnd : ℝ}
    {Ω r φ : ℝ × ℝ → ℝ} (hu : uIn < uEnd) (hw : wEnd < 0)
    (hsol : IsDoubleNullSolution 3 Λ (strip2 uIn uEnd wEnd) Ω r φ)
    {p : ℝ × ℝ} (hp : p ∈ strip2 uIn uEnd wEnd) :
    let D := strip2 uIn uEnd wEnd
    let U := partialU D
    let V := partialV D
    let lΩ := fun q => Real.log (Ω q)
    V (V (U (V lΩ))) p =
      -(U (V (V φ)) p * V φ p) - 2*U (V φ) p*V (V φ) p-
      U φ p*V (V (V φ)) p+(Λ/2)*Ω p*(V (V lΩ) p+(V lΩ p)^2) := by
  let D := strip2 uIn uEnd wEnd
  let U := partialU D
  let V := partialV D
  let lΩ := fun q => Real.log (Ω q)
  have hD := hsol.2.1
  obtain ⟨hf, _, _⟩ := strip2G_regularity hsol
  have hfU : ContDiffOn ℝ 2 (U φ) D := contDiffOn_partialU (n := 2) hf hD
  have hfV : ContDiffOn ℝ 2 (V φ) D := contDiffOn_partialV (n := 2) hf hD
  have hf2 : ContDiffOn ℝ 2 φ D := hf.of_le (by norm_num)
  have hO2 : ContDiffOn ℝ 2 Ω D := hsol.2.2.1.of_le (by norm_num)
  have E : EqOn (U (V lΩ)) (fun q => (-1)*(U φ q*V φ q)+(Λ/2)*Ω q) D := by
    intro q hq
    simpa only [neg_mul, one_mul] using strip2G_lapseTransport hsol hq
  have E' := partialV_congr (fun q hq => partialV_congr E hq) hp
  change V (V (U (V lΩ))) p = V (V (fun q => (-1)*(U φ q*V φ q)+(Λ/2)*Ω q)) p at E'
  dsimp only [V, U, lΩ, D] at E'
  rw [strip2_secondVLinear hD (hfU.mul hfV) hO2 hp (-1) (Λ/2),
    strip2_secondVProduct hD hfU hfV hp,
    strip2J_lapseSecondExponential hsol hp] at E'
  have hclosed : D ⊆ closure (interior D) := by
    rw [strip2_closureInterior hu hw]
  have H1 : V (U φ) p = U (V φ) p :=
    (partialU_partialV_comm hf2 hD hp (hclosed hp)).symm
  have H2 : V (V (U φ)) p = U (V (V φ)) p := by
    have E'' := partialV_congr
      (fun q hq => (partialU_partialV_comm hf2 hD hq (hclosed hq)).symm) hp
    exact E''.trans (partialU_partialV_comm hfV hD hp (hclosed hp)).symm
  change V (V (U (V lΩ))) p =
    -(U (V (V φ)) p * V φ p) - 2*U (V φ) p*V (V φ) p-
      U φ p*V (V (V φ)) p+(Λ/2)*Ω p*(V (V lΩ) p+(V lΩ p)^2)
  dsimp only [V, U, lΩ, D] at H1 H2 ⊢
  rw [H1, H2] at E'
  linear_combination E'

end CriticalCollapse.RrChainD
