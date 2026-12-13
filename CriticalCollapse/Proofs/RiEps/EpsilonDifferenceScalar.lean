module

public import CriticalCollapse.Proofs.RiEps.DifferenceScalarActual
public import CriticalCollapse.Proofs.RiEps.GeometricScales
public import CriticalCollapse.Proofs.RiEps.EpsilonOrder

@[expose] public section
namespace CriticalCollapse.RiEps
open Set DoubleNull

/-- Graph node RIE-DU (RIEOPEN-CLOSE §4.2): the D-uu estimate on
the actual epsilon region follows from pointwise lower source rows.
The closed outgoing segment, its scale monotonicity, radius gain,
centre radius, both wave equations and commuted forcing are derived
internally. The intrinsic cone threshold and coefficient precede c,
cone, epsilon, theta and fields. Full supplier instantiation remains. -/
theorem scalarDifference_secondU_onEpsilonRegion {n : ℕ} {Lambda : ℝ}
    (hn : 4 ≤ n) (hLambda : Lambda < 0) (B : ℝ) (hB : 0 ≤ B) :
    ∃ uD ∈ Ioc (0:ℝ) (1/2), ∃ C > 0,
      ∀ c : ℝ, c^2 = (2*(n:ℝ)-1)/(2*(n:ℝ)) →
      ∀ uIn ∈ Ico (-uD) (0:ℝ), ∀ eps ∈ Ioo (0:ℝ) (min (1/16) (Elem.eps1 uIn)),
      let D := NCData.regionIEps uIn (Elem.uEps eps) c Lambda eps
      ∀ O r phi OE rE phiE : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 3 Lambda D O r phi →
      IsDoubleNullSolution 3 Lambda D OE rE phiE →
      HasCenterData D (phiCenterLog (NCData.cEps c eps)) OE rE phiE →
      ∀ theta : ℝ, 0 < theta → theta ≤ 1 →
      let dr := radiusDifference r rE
      let ps := fun q => (1-eps)*phi q
      let dp := scalarDifference phi phiE eps
      (∀ q ∈ D,
        let U := |q.1|
        let X := |q.1/q.2|
        let A := X^(c^2)
        1/4 ≤ partialV D rE q ∧ 0 ≤ r q ∧ r q ≤ U ∧
        |dr q| ≤ B*eps*(r q)^2*U ∧
        |partialU D dr q| ≤ B*eps*r q*U ∧
        |partialV D dr q| ≤ B*eps*(r q)^2*A*X^theta ∧
        |partialU D (partialU D dr) q| ≤ B*(eps/theta)*U ∧
        |partialU D (partialV D dr) q| ≤ B*(eps/theta)*r q*A*X^theta ∧
        |partialU D rE q| ≤ B ∧
        |partialU D (partialU D rE) q| ≤ B*U ∧
        |partialU D (partialV D rE) q| ≤ B*r q*A ∧
        |partialU D ps q| ≤ B/U ∧
        |partialV D ps q| ≤ B/U*X^(1/2:ℝ) ∧
        |partialU D (partialV D ps) q| ≤ B/U^2*X^(1/2:ℝ) ∧
        |partialU D (partialU D ps) q| ≤ B/U^2*X^(1/2:ℝ) ∧
        r q*|partialU D (partialU D (partialV D ps)) q| ≤ B/U^2*X^(1/2:ℝ) ∧
        |partialU D dp q| ≤ B*eps ∧
        |partialV D dp q| ≤ B*(eps/theta)*(r q)^2/U*A*X^(1/2:ℝ)*X^theta ∧
        |partialU D (partialV D dp) q| ≤
          B*(eps/theta)*r q/U*A*X^(1/2:ℝ)*X^theta) →
      ∀ p ∈ D,
        |partialU D (partialU D dp) p| ≤
          C*eps*theta⁻¹/|p.1|^2*|p.1/p.2|^((1/2:ℝ)+theta) := by
  obtain ⟨uD,huD,Horder⟩ := epsilonRegion_uniform_order hn hLambda
  obtain ⟨Bg,hBg,Hgeo⟩ := epsilonRegion_uniform_productScales hn hLambda
  let K := 1+B+Bg
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hBK : B ≤ K := by dsimp [K]; linarith only [hBg]
  have hBgK : Bg ≤ K := by dsimp [K]; linarith only [hB]
  obtain ⟨C,hC,H⟩ := scalarDifference_secondU_weighted K hK
  refine ⟨uD,huD,C,hC,?_⟩
  intro c hc uIn huIn eps heps D O r phi OE rE phiE hs hsE hdata theta ht ht1 dr ps dp hrows p hp
  have he0 : 0 ≤ eps := heps.1.le
  have ht0 : 0 ≤ theta := ht.le
  have hediv : 0 ≤ eps/theta := div_nonneg he0 ht0
  have hclosure : D ⊆ closure (interior D) := (Horder c hc uIn huIn eps heps).2.2
  have huIn1 : -1 ≤ uIn := by linarith only [huIn.1,huD.2]
  have he16 : eps ≤ 1/16 := (heps.2.trans_le (min_le_left _ _)).le
  have hu : p.1 < 0 := hp.2.1.trans_lt (Elem.uEps_neg heps.1)
  have hU : 0 < |p.1| := abs_pos.mpr hu.ne
  have hU1 : |p.1| ≤ 1 := by rw [abs_of_neg hu]; linarith only [hp.1,huIn1]
  have hLam : 0 < |Lambda| := abs_pos.mpr hLambda.ne
  have hv : p.2 < 0 := hp.2.2.2.trans_lt (by
    have hcurve : NCData.vCurveEps c Lambda eps p.1 =
        -(NCData.curveCoeffEps c Lambda eps*
          |p.1|^(1+NCData.alphaEps c eps/(NCData.cEps c eps)^2)) := by
      unfold NCData.vCurveEps NCData.curveCoeffEps
      ring
    have hcoef : 0 < NCData.curveCoeffEps c Lambda eps := by
      unfold NCData.curveCoeffEps
      exact mul_pos (Real.rpow_pos_of_pos (by norm_num : (0:ℝ) < 4) _)
        (Real.rpow_pos_of_pos hLam _)
    rw [hcurve]
    exact neg_neg_of_pos (by positivity))
  have hV : 0 < |p.2| := abs_pos.mpr hv.ne
  have hX : 1 ≤ |p.1/p.2| := by
    rw [abs_div]
    apply (one_le_div hV).2
    rw [abs_of_neg hu,abs_of_neg hv]
    exact neg_le_neg hp.2.2.1
  have hsegment (t : ℝ) (htm : t ∈ Icc p.1 p.2) : (p.1,t) ∈ D :=
    ⟨hp.1,hp.2.1,htm.1,htm.2.trans hp.2.2.2⟩
  have hrE0 : rE (p.1,p.1) = 0 :=
    (hdata.1 (p.1,p.1) (hsegment p.1 (left_mem_Icc.mpr hp.2.2.1))).2.mpr rfl
  apply H hs.2.1 hclosure (hs.2.2.2.1.of_le (by norm_num))
    (hsE.2.2.2.1.of_le (by norm_num)) hs.2.2.2.2.1 hsE.2.2.2.2.1
    (by intro q hq; have Hw := (hs.2.2.2.2.2.2 q hq).1; linarith only [Hw])
    (by intro q hq; have Hw := (hsE.2.2.2.2.2.2 q hq).1; linarith only [Hw])
    hp.2.2.1 hU hU1 hX heps.1 ht ht1 hsegment hrE0
  intro t htm
  have hqt := hsegment t htm
  have ht0 : t < 0 := htm.2.trans_lt hv
  have htpos : 0 < |t| := abs_pos.mpr ht0.ne
  have htv : |p.2| ≤ |t| := by
    rw [abs_of_neg hv,abs_of_neg ht0]
    exact neg_le_neg htm.2
  have hXt : |p.1/t| ≤ |p.1/p.2| := by
    rw [abs_div,abs_div]
    exact div_le_div_of_nonneg_left (abs_nonneg _) hV htv
  have hhalf : |p.1/t|^(1/2:ℝ) ≤ |p.1/p.2|^(1/2:ℝ) :=
    Real.rpow_le_rpow (abs_nonneg _) hXt (by norm_num)
  have htheta : |p.1/t|^theta ≤ |p.1/p.2|^theta :=
    Real.rpow_le_rpow (abs_nonneg _) hXt ht.le
  obtain ⟨hP,hr0,hrU,hdr,hdru,hdrv,hdruu,hdruv,hq,hruu,hruv,
    hpu,hpv,hpuv,hpuu,hpuuv,hdu,hdv,hduv⟩ := hrows (p.1,t) hqt
  have Hg := Hgeo c hc uIn huIn1 eps ⟨heps.1,he16⟩ (p.1,t) hqt (r (p.1,t)) hr0 hrU
  refine ⟨hP,hr0,hrU,|p.1/t|^(c^2),by positivity,Hg.2.2.2.1.trans hBgK,
    ?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact hdr.trans (by gcongr)
  · exact hdru.trans (by gcongr)
  · exact hdrv.trans (by gcongr)
  · exact hdruu.trans (by gcongr)
  · exact hdruv.trans (by gcongr)
  · exact hq.trans hBK
  · exact hruu.trans (by gcongr)
  · exact hruv.trans (by gcongr)
  · exact hpu.trans (by gcongr)
  · exact hpv.trans (by gcongr)
  · exact hpuv.trans (by gcongr)
  · exact hpuu.trans (by gcongr)
  · exact hpuuv.trans (by gcongr)
  · exact hdu.trans (by gcongr)
  · exact hdv.trans (by gcongr)
  · exact hduv.trans (by gcongr)

end CriticalCollapse.RiEps
