module

public import CriticalCollapse.Proofs.BnChainB.IntegralJets
public import CriticalCollapse.Proofs.RiiOwnerC.LapseSourceIdentities
public import CriticalCollapse.Proofs.RiiOwnerC.ScalarThirdWeighted

@[expose] public section

namespace CriticalCollapse.EpsChainB

open Set BnChainB RiiOwnerB RiiOwnerC

/-- RR-64-B2-SIDES, RR-64-B-C23 §5.2–5.3. Differentiate the integrated
incoming equation on a contained rectangle. At the closed outgoing edges
the derivatives are still those of the ambient solution domain. -/
theorem firstStrip_horizontalTransportTwice {D : Set (ℝ × ℝ)}
    (hD : UniqueDiffOn ℝ D) {a b c d W : ℝ}
    (hab : a ≤ b) (hcd : c < d) (hW : W ∈ Icc c d)
    (hrect : Icc a b ×ˢ Icc c d ⊆ D) {F G : ℝ × ℝ → ℝ}
    (hF : ContDiffOn ℝ 2 F D) (hG : ContDiffOn ℝ 2 G D)
    (hEq : EqOn (partialU D F) G D) :
    partialV D (partialV D F) (a,W) = partialV D (partialV D F) (b,W) -
      ∫ t in a..b, partialV D (partialV D G) (t,W) := by
  have ha (y) (hy : y ∈ Icc c d) : (a,y) ∈ D := hrect ⟨⟨le_rfl,hab⟩,hy⟩
  have hb (y) (hy : y ∈ Icc c d) : (b,y) ∈ D := hrect ⟨⟨hab,le_rfl⟩,hy⟩
  have hFa : ContDiffOn ℝ 2 (fun y => F (a,y)) (Icc c d) :=
    hF.comp (contDiffOn_const.prodMk contDiffOn_id) ha
  have hFb : ContDiffOn ℝ 2 (fun y => F (b,y)) (Icc c d) :=
    hF.comp (contDiffOn_const.prodMk contDiffOn_id) hb
  have hInt (y) (hy : y ∈ Icc c d) : (∫ t in a..b, G (t,y)) = F (b,y)-F (a,y) := by
    have hseg : ∀ t ∈ uIcc a b, (t,y) ∈ D := by
      rw [uIcc_of_le hab]
      exact fun t ht => hrect ⟨ht,hy⟩
    have H := Energy2.integral_partialU_segment hD (hF.of_le (by norm_num)) hseg
    have E : (∫ t in a..b, partialU D F (t,y)) = ∫ t in a..b, G (t,y) :=
      intervalIntegral.integral_congr fun t ht => hEq (hseg t ht)
    rwa [E] at H
  have hI : ContDiffOn ℝ 2 (fun y => ∫ t in a..b, G (t,y)) (Icc c d) :=
    (hFb.sub hFa).congr hInt
  have hvalues : EqOn (fun y => F (a,y))
      ((fun y => F (b,y)) - (fun y => ∫ t in a..b, G (t,y))) (Icc c d) := by
    intro y hy
    change F (a,y) = F (b,y) - (∫ t in a..b, G (t,y))
    linarith only [hInt y hy]
  have H := iteratedDerivWithin_congr hvalues (n := 2) hW
  rw [iteratedDerivWithin_sub hW (uniqueDiffOn_Icc hcd) (hFb W hW) (hI W hW),
    bncdTU_slice_jet hD (uniqueDiffOn_Icc hcd) a ha 2 hF W hW,
    bncdTU_slice_jet hD (uniqueDiffOn_Icc hcd) b hb 2 hF W hW,
    bncdTU_integral_jet hD hab hcd hrect 2 hG W hW] at H
  simpa only [Function.iterate_succ_apply, Function.iterate_zero_apply] using H

/-- RR-64-B2-SIDES, RR-64-B-C23 §3.4. Truncate the incoming segment
strictly before the continuous matching curve to obtain a nondegenerate
outgoing interval on the same closed side, including at the outgoing cap. -/
theorem firstStrip_curveSideRectangles {D : Set (ℝ × ℝ)} {B : ℝ → ℝ}
    {c d a W : ℝ} (hcd : c < d) (hW : W ∈ Icc c d)
    (hB : ContinuousWithinAt B (Icc c d) W)
    (hD : ∀ u w, w ∈ Icc c d → a ≤ u → u ≤ B w → (u,w) ∈ D) :
    (∀ t ∈ Icc a (B W), (t,W) ∈ D) ∧
    (∀ t ∈ Ico a (B W), ∃ l r : ℝ,
      l < r ∧ W ∈ Icc l r ∧ Icc a t ×ˢ Icc l r ⊆ D) := by
  refine ⟨fun t ht => hD t W hW ht.1 ht.2,?_⟩
  intro t ht
  obtain ⟨δ,hδ,hclose⟩ := Metric.continuousWithinAt_iff.mp hB (B W-t) (sub_pos.mpr ht.2)
  let l := max c (W-δ/2)
  let r := min d (W+δ/2)
  have hl : l < r := lt_min (max_lt hcd (by linarith only [hW.2,hδ]))
    (max_lt (by linarith only [hW.1,hδ]) (by linarith only [hδ]))
  refine ⟨l,r,hl,⟨max_le hW.1 (by linarith only [hδ]),
    le_min hW.2 (by linarith only [hδ])⟩,?_⟩
  intro q hq
  have hv : q.2 ∈ Icc c d :=
    ⟨(le_max_left c _).trans hq.2.1,hq.2.2.trans (min_le_left d _)⟩
  have hdist : dist q.2 W < δ := by
    rw [Real.dist_eq,abs_lt]
    have hL := (le_max_right c (W-δ/2)).trans hq.2.1
    have hR := hq.2.2.trans (min_le_right d (W+δ/2))
    exact ⟨by linarith only [hL,hδ],by linarith only [hR,hδ]⟩
  have hBw := hclose hv hdist
  rw [Real.dist_eq,abs_lt] at hBw
  exact hD q.1 q.2 hv hq.1.1 (hq.1.2.trans (by linarith only [hBw.1]))

/-- RR-64-B2-SIDES, RR-64-B-C23 §5.2–5.3. Recover the endpoint
of the horizontal transport by continuity when its truncated segments
fit in nondegenerate outgoing rectangles. The rectangle may shrink
as the endpoint approaches the matching curve. -/
theorem firstStrip_horizontalTransportTwice_toCurve {D : Set (ℝ × ℝ)}
    (hD : UniqueDiffOn ℝ D) {a b W : ℝ} (hab : a ≤ b)
    (hseg : ∀ t ∈ Icc a b, (t,W) ∈ D)
    (hrect : ∀ t ∈ Ico a b, ∃ c d : ℝ,
      c < d ∧ W ∈ Icc c d ∧ Icc a t ×ˢ Icc c d ⊆ D)
    {F G : ℝ × ℝ → ℝ} (hF : ContDiffOn ℝ 2 F D) (hG : ContDiffOn ℝ 2 G D)
    (hEq : EqOn (partialU D F) G D) :
    partialV D (partialV D F) (a,W) = partialV D (partialV D F) (b,W) -
      ∫ t in a..b, partialV D (partialV D G) (t,W) := by
  rcases hab.eq_or_lt with rfl | hab'
  · simp
  let F₂ := partialV D (partialV D F)
  let G₂ := partialV D (partialV D G)
  have hline : ContinuousOn (fun t : ℝ => (t,W)) (Icc a b) := by fun_prop
  have hFc : ContinuousOn (fun t => F₂ (t,W)) (Icc a b) :=
    ((Calc.contDiffOn_partialV hD (Calc.contDiffOn_partialV hD hF)).continuousOn).comp
      hline hseg
  have hGc : ContinuousOn (fun t => G₂ (t,W)) (Icc a b) :=
    ((Calc.contDiffOn_partialV hD (Calc.contDiffOn_partialV hD hG)).continuousOn).comp
      hline hseg
  have hInt : ContinuousOn (fun t => ∫ s in a..t, G₂ (s,W)) (Icc a b) :=
    intervalIntegral.continuousOn_primitive_interval'
      (hGc.intervalIntegrable_of_Icc hab) (uIcc_of_le hab ▸ left_mem_Icc.mpr hab) |> fun h =>
        uIcc_of_le hab ▸ h
  have h : EqOn (fun _ : ℝ => F₂ (a,W))
      (fun t => F₂ (t,W) - ∫ s in a..t, G₂ (s,W)) (Ico a b) := by
    intro t ht
    obtain ⟨c,d,hcd,hW,hr⟩ := hrect t ht
    exact firstStrip_horizontalTransportTwice hD ht.1 hcd hW hr hF hG hEq
  exact h.of_subset_closure continuousOn_const (hFc.sub hInt) Ico_subset_Icc_self
    (by rw [closure_Ico hab'.ne]) (right_mem_Icc.mpr hab)

/-- RR-64-B2-SIDES, RR-64-B-C23 §5.2 (source L.1771–1783). The third
weighted scalar transport uses only the frozen C3 solution on the
corrected side and positive radius on that domain. -/
theorem firstStrip_thirdWeightedScalarTransport {D : Set (ℝ × ℝ)} {Λ a b W : ℝ}
    {Ω r φ : ℝ × ℝ → ℝ} (hSol : IsDoubleNullSolution 3 Λ D Ω r φ)
    (hr : ∀ p ∈ D, 0 < r p) (hab : a ≤ b)
    (hseg : ∀ t ∈ Icc a b, (t,W) ∈ D)
    (hrect : ∀ t ∈ Ico a b, ∃ c d : ℝ,
      c < d ∧ W ∈ Icc c d ∧ Icc a t ×ˢ Icc c d ⊆ D) :
    let U := partialU D
    let V := partialV D
    let F := fun p => Real.sqrt (r p)*V φ p
    let G := fun p => -(V r p*U φ p/(2*Real.sqrt (r p)))
    V (V F) (a,W) = V (V F) (b,W) - ∫ t in a..b, V (V G) (t,W) := by
  intro U V F G
  have hD := hSol.2.1
  have hφ := hSol.2.2.2.2.1
  have hSr : ContDiffOn ℝ 2 (fun p => Real.sqrt (r p)) D :=
    (hSol.2.2.2.1.of_le (by norm_num)).sqrt (fun p hp => (hr p hp).ne')
  have hVr : ContDiffOn ℝ 2 (V r) D :=
    Calc.contDiffOn_partialV hD (hSol.2.2.2.1.of_le (by norm_num))
  have hUφ : ContDiffOn ℝ 2 (U φ) D := Calc.contDiffOn_partialU hD hφ
  have hVφ : ContDiffOn ℝ 2 (V φ) D := Calc.contDiffOn_partialV hD hφ
  have hF : ContDiffOn ℝ 2 F D := hSr.mul hVφ
  have hG : ContDiffOn ℝ 2 G D :=
    ((hVr.mul hUφ).div (contDiffOn_const.mul hSr)
      (fun p hp => mul_ne_zero (by norm_num) (Real.sqrt_pos.2 (hr p hp)).ne')).neg
  have hs : IsDoubleNullSolution 2 Λ D Ω r φ :=
    ⟨by norm_num,hD,hSol.2.2.1.of_le (by norm_num),
      hSol.2.2.2.1.of_le (by norm_num),hφ.of_le (by norm_num),hSol.2.2.2.2.2⟩
  refine firstStrip_horizontalTransportTwice_toCurve hD hab hseg hrect hF hG ?_
  intro p hp
  exact weightedWave_partialU hs hp (hr p hp)

/-- RR-64-B2-SIDES, RR-64-B-C23 §5.2 (source L.1781–1788).
Recover the weighted pure third scalar derivative from its matching
trace, the commuted bulk, and the lower-jet terms at both endpoints. -/
theorem firstStrip_thirdScalarFromTrace {D : Set (ℝ × ℝ)} {Λ a b W : ℝ}
    {Ω r φ : ℝ × ℝ → ℝ} (hSol : IsDoubleNullSolution 3 Λ D Ω r φ)
    (hr : ∀ p ∈ D, 0 < r p) (hab : a ≤ b)
    (hseg : ∀ t ∈ Icc a b, (t,W) ∈ D)
    (hrect : ∀ t ∈ Ico a b, ∃ c d : ℝ,
      c < d ∧ W ∈ Icc c d ∧ Icc a t ×ˢ Icc c d ⊆ D) :
    let U := partialU D
    let V := partialV D
    let G := fun p => -(V r p*U φ p/(2*Real.sqrt (r p)))
    let lower := fun p => (r p)^(-(1/2):ℝ)*V r p*V (V φ) p +
      ((1/2:ℝ)*(r p)^(-(1/2):ℝ)*V (V r) p -
        (1/4:ℝ)*(r p)^(-(3/2):ℝ)*(V r p)^2)*V φ p
    Real.sqrt (r (a,W))*V (V (V φ)) (a,W) =
      Real.sqrt (r (b,W))*V (V (V φ)) (b,W) +
        lower (b,W) - lower (a,W) - ∫ t in a..b, V (V G) (t,W) := by
  intro U V G lower
  have h := firstStrip_thirdWeightedScalarTransport hSol hr hab hseg hrect
  dsimp only at h
  rw [scalarThird_weighted_identity hSol hr (hseg a (left_mem_Icc.mpr hab)),
    scalarThird_weighted_identity hSol hr (hseg b (right_mem_Icc.mpr hab))] at h
  dsimp [V,U,G,lower]
  linarith only [h]

/-- RR-64-B2-SIDES, RR-64-B-C23 §5.3 (source L.1784–1794). The
third outgoing lapse transport follows from the frozen C3 solution.
All four differentiated terms use ambient within-domain derivatives. -/
theorem firstStrip_thirdLapseTransport {D : Set (ℝ × ℝ)} {Λ a b W : ℝ}
    {Ω r φ : ℝ × ℝ → ℝ} (hSol : IsDoubleNullSolution 3 Λ D Ω r φ)
    (hcl : D ⊆ closure (interior D))
    (hab : a ≤ b) (hseg : ∀ t ∈ Icc a b, (t,W) ∈ D)
    (hrect : ∀ t ∈ Ico a b, ∃ c d : ℝ,
      c < d ∧ W ∈ Icc c d ∧ Icc a t ×ˢ Icc c d ⊆ D) :
    let U := partialU D
    let V := partialV D
    let L := fun p => Real.log (Ω p)
    V (V (V L)) (a,W) = V (V (V L)) (b,W) -
      ∫ t in a..b, (Λ/2)*V (V Ω) (t,W) -
        U (V (V φ)) (t,W)*V φ (t,W) -
        2*U (V φ) (t,W)*V (V φ) (t,W) -
        U φ (t,W)*V (V (V φ)) (t,W) := by
  intro U V L
  let G := fun p => (Λ/2)*Ω p-U φ p*V φ p
  have hD := hSol.2.1
  have hφ := hSol.2.2.2.2.1
  have hL : ContDiffOn ℝ 3 L D :=
    hSol.2.2.1.log (fun p hp => (hSol.2.2.2.2.2.1 p hp).ne')
  have hF : ContDiffOn ℝ 2 (V L) D := Calc.contDiffOn_partialV hD hL
  have hUφ : ContDiffOn ℝ 2 (U φ) D := Calc.contDiffOn_partialU hD hφ
  have hVφ : ContDiffOn ℝ 2 (V φ) D := Calc.contDiffOn_partialV hD hφ
  have hG : ContDiffOn ℝ 2 G D :=
    (contDiffOn_const.mul (hSol.2.2.1.of_le (by norm_num))).sub (hUφ.mul hVφ)
  have hEq : EqOn (U (V L)) G D := by
    intro p hp
    have h := (hSol.2.2.2.2.2.2 p hp).2.2.1
    dsimp [U,V,L,G]
    linarith only [h]
  have H := firstStrip_horizontalTransportTwice_toCurve hD hab hseg hrect hF hG hEq
  change V (V (V L)) (a,W) = V (V (V L)) (b,W) -
    ∫ t in a..b, V (V G) (t,W) at H
  rw [H]
  congr 1
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le hab] at ht
  exact lapseThird_source hSol hcl (hseg t ht)

end CriticalCollapse.EpsChainB
