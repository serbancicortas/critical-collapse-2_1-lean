module

public import CriticalCollapse.Proofs.BnChainB.SourceRadius
public import CriticalCollapse.Proofs.BnChainA.CommonCoordinate
public import CriticalCollapse.Proofs.BnChainA.ChartContinuity
public import CriticalCollapse.Proofs.BnChainA.ChartDiffeomorphism
public import CriticalCollapse.Proofs.Prio9.BackgroundChart
public import CriticalCollapse.Proofs.CovRootA.Jets
public import CriticalCollapse.Proofs.B0ChainC.BackgroundSource

@[expose] public section
namespace CriticalCollapse.BnChainB

open Set Geom B0 Elem BnChainA DoubleNull

/-- Graph node BNCD-R (BNCD-CLOSE §3.2): use the common BNC-01
coordinate on its full closed range, including V=0 and the exterior.
The continuous physical cutoff gives continuous rescaled cone
coordinates and radius slopes on compact parameter sets. The complete
BN-05 premise and identifications of its outgoing data are retained. -/
theorem bncdR_common_chart_of_inputs
    {n : ℕ} (hn : 4 ≤ n)
    {E : Set ℝ} {Λ uIn V₀ vStar εstar κ₁ : ℝ}
    {Vcut a₀ : ℝ → ℝ} {I J : ℝ → Set ℝ} {χ : ℝ → ℝ → ℝ}
    {Dmax cone initialXi initialV : ℝ → Set (ℝ × ℝ)}
    {Ω r φ Ωd rd φd : ℝ → ℝ × ℝ → ℝ}
    {Ωbg rbg φbg : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (hE : IsCompact E) (huIn : uIn ∈ Ioo (-1 : ℝ) 0)
    (hV₀ : 0 < V₀) (hvStar : vStar < 0)
    (hRange : E ⊆ Ioo (0 : ℝ) (min εstar (eps1 uIn)))
    (hEarly : ∀ ε ∈ E, uEps ε ≤ vStar)
    (hCut : MapsTo Vcut E (Icc 0 V₀)) (hCutC : ContinuousOn Vcut E)
    (hSol : IsDoubleNullSolution 3 Λ (b0P n uIn V₀) Ωbg rbg φbg)
    (hMono : ∀ p ∈ b0D uIn,
      1/2 ≤ partialV (b0D uIn) (fun q => rbg (toUV n q)) p)
    (hExt : ∀ p ∈ regionExt uIn V₀, 0 < partialV (regionExt uIn V₀) rbg p) :
    let H := bnc01CommonCoordinate n vStar
    let X := H ∘ Vcut
    let K := Icc (b0VGamma n uIn) V₀
    let x := Function.invFunOn H K
    (∃ c₀ > 0, ∀ ε ∈ Ioo (0 : ℝ) εstar,
      kM uIn (Elem.uEps ε) (X ε) ⊆ Dmax ε ∧
      IsDoubleNullSolution 3 Λ (kM uIn (Elem.uEps ε) (X ε)) (Ω ε) (r ε) (φ ε) ∧
      IsDoubleNullSolution 3 Λ
        (paperChartDomain (I ε) (J ε) (χ ε) (kM uIn (Elem.uEps ε) (X ε)))
        (paperChartLapse (J ε) (χ ε) (Ω ε))
        (paperChartField (χ ε) (r ε)) (paperChartField (χ ε) (φ ε)) ∧
      (∀ p ∈ cone ε, Ω ε p = Ωd ε p ∧ r ε p = rd ε p ∧ φ ε p = φd ε p) ∧
      (∀ p ∈ kM uIn (Elem.uEps ε) (X ε) ∩ centerLine,
        r ε p = 0 ∧ Ω ε p = 1 ∧
        partialV (kM uIn (Elem.uEps ε) (X ε)) (r ε) p = 1/2 ∧
        hawkingMass Λ (kM uIn (Elem.uEps ε) (X ε)) (Ω ε) (r ε) p = 0 ∧
        φ ε p = (1-ε)*a₀ p.1) ∧
      (∀ p ∈ kM uIn (Elem.uEps ε) (X ε),
        0 < partialV (kM uIn (Elem.uEps ε) (X ε)) (r ε) p) ∧
      (∀ p ∈ kM uIn (Elem.uEps ε) (X ε), p ∉ centerLine → 0 < r ε p) ∧
      (∀ p ∈ initialXi ε, c₀ ≤ partialV (kM uIn (Elem.uEps ε) (X ε)) (r ε) p) ∧
      (∀ p ∈ initialV ε, c₀*κ₁ ≤ partialV
        (paperChartDomain (I ε) (J ε) (χ ε) (kM uIn (Elem.uEps ε) (X ε)))
        (paperChartField (χ ε) (r ε)) p)) →
    (hCone : ∀ ε ∈ E, ∀ ξ ∈ Icc (uEps ε) (X ε), (uEps ε,ξ) ∈ cone ε) →
    (hRadiusData : ∀ ε ∈ E, ∀ ξ ∈ Icc (uEps ε) (X ε),
      rd ε (uEps ε,ξ) = rbg (uEps ε,x ξ)) →
    ∃ m > 0, ∀ ε ∈ E, ∀ p ∈ kM uIn (uEps ε) (X ε),
      m ≤ partialV (kM uIn (uEps ε) (X ε)) (r ε) p ∧
      m*(p.2-p.1) ≤ r ε p ∧ ∀ δ > 0, δ ≤ p.2-p.1 → m*δ ≤ r ε p := by
  intro H X K x hBn05 hCone hRadiusData
  have hn₁ : 1 ≤ n := by omega
  have hAB : b0VGamma n uIn < V₀ := (b0Vchart_neg huIn.2).trans hV₀
  have chart : IsIncrDiffeoOn 4 H x K (Icc (H (b0VGamma n uIn)) (H V₀)) :=
    (bnc01_common_compact_charts hn₁ hvStar hAB).1
  let K' := Icc (H (b0VGamma n uIn)) (H V₀)
  have huε (ε : ℝ) (hε : ε ∈ E) : uEps ε ∈ Ico uIn 0 :=
    ⟨((bn01_between_iff huIn.2 huIn.1 (hRange hε).1).mpr
      ((hRange hε).2.trans_le (min_le_right _ _))).1.le,uEps_neg (hRange hε).1⟩
  have hVcut (ε : ℝ) (hε : ε ∈ E) : Vcut ε ∈ K :=
    ⟨(b0Vchart_neg huIn.2).le.trans (hCut hε).1,(hCut hε).2⟩
  have hChartMono : StrictMonoOn (b0Vchart n) (Iio 0) :=
    strictMonoOn_of_deriv_pos (convex_Iio _) (bnc01_power_chart hn₁).1.continuousOn
      (fun v hv => (bnc01_power_chart hn₁).2 v (show v ∈ Iio (0:ℝ) from interior_subset hv))
  have hCentre (ε : ℝ) (hε : ε ∈ E) : b0VGamma n (uEps ε) ∈ K := by
    exact ⟨hChartMono.monotoneOn huIn.2 (huε ε hε).2 (huε ε hε).1,
      (b0Vchart_neg (huε ε hε).2).le.trans hV₀.le⟩
  have hHcentre (ε : ℝ) (hε : ε ∈ E) : H (b0VGamma n (uEps ε)) = uEps ε :=
    bnc01_common_centre hn₁ hvStar (hEarly ε hε)
  have hX (ε : ℝ) (hε : ε ∈ E) : uEps ε < X ε := by
    rw [← hHcentre ε hε]
    exact chart.strictMonoOn (hCentre ε hε) (hVcut ε hε)
      ((b0Vchart_neg (huε ε hε).2).trans_le (hCut hε).1)
  have hSeg (ε : ℝ) (hε : ε ∈ E) : Icc (uEps ε) (X ε) ⊆ K' := by
    apply (ordConnected_Icc : K'.OrdConnected).out
    · rw [← hHcentre ε hε]
      exact chart.mapsTo (hCentre ε hε)
    · exact chart.mapsTo (hVcut ε hε)
  have hd4 : ContDiffOn ℝ 4 x K' := chart.contDiffOn_inv
  have hd1 : ContDiffOn ℝ 1 x K' := hd4.of_le (by norm_num)
  have hdEq (ε ξ : ℝ) (hε : ε ∈ E) (hξ : ξ ∈ Icc (uEps ε) (X ε)) :
      derivWithin x (Icc (uEps ε) (X ε)) ξ = derivWithin x K' ξ :=
    derivWithin_subset (hSeg ε hε) (uniqueDiffOn_Icc (hX ε hε) ξ hξ)
      (hd1.differentiableOn (by norm_num) ξ (hSeg ε hε hξ))
  have hUC := bn01_continuousOn.mono (fun ε hε => (hRange hε).1)
  have hXC : ContinuousOn X E := chart.contDiffOn.continuousOn.comp hCutC hVcut
  let blend := fun p : ℝ × ℝ => (1-p.2)*uEps p.1+p.2*X p.1
  have hBlend : ContinuousOn blend (E ×ˢ Icc (0:ℝ) 1) :=
    ((continuousOn_const.sub continuousOn_snd).mul
      (hUC.comp continuousOn_fst (fun _ hp => hp.1))).add
      (continuousOn_snd.mul (hXC.comp continuousOn_fst (fun _ hp => hp.1)))
  have hBlendMem (p : ℝ × ℝ) (hp : p ∈ E ×ˢ Icc (0:ℝ) 1) :
      blend p ∈ Icc (uEps p.1) (X p.1) := by
    change (1-p.2)*uEps p.1+p.2*X p.1 ∈ Icc (uEps p.1) (X p.1)
    constructor <;> nlinarith [hp.2.1,hp.2.2,hX p.1 hp.1]
  have hBlendMap : MapsTo blend (E ×ˢ Icc (0:ℝ) 1) K' :=
    fun p hp => hSeg p.1 hp.1 (hBlendMem p hp)
  have hSlope : ∀ p ∈ b0P n uIn V₀, 0 < partialV (b0P n uIn V₀) rbg p := by
    obtain ⟨_, hPaper, _⟩ := Prio9.bn06_backgroundChart hn huIn.2 hV₀ hSol
    intro p hp
    by_cases hpneg : p.2 < 0
    · have hi : p ∈ toUV n '' b0D uIn := by
        rw [toUV_image_b0D hn₁]
        exact ⟨hp.1,hp.2.1,hp.2.2.1,hpneg⟩
      obtain ⟨q,hq,rfl⟩ := hi
      have hJac := (CovRootA.centreChartJacobian hn hq.2.2).1
      have hpos := (by norm_num : (0:ℝ) < 1/2).trans_le (hMono q hq)
      rw [hPaper q hq] at hpos
      exact (div_pos_iff_of_pos_right hJac).mp hpos
    · have he : p ∈ regionExt uIn V₀ := ⟨hp.1,hp.2.1,le_of_not_gt hpneg,hp.2.2.2⟩
      have hsub : regionExt uIn V₀ ⊆ b0P n uIn V₀ := fun q hq =>
        ⟨hq.1,hq.2.1,(b0Vchart_neg (n := n) hq.2.1).le.trans hq.2.2.1,hq.2.2.2⟩
      rw [← Model2.partialV_subset hsub (CovRootA.uniqueDiffOn_regionExt hV₀) he
        (hSol.2.2.2.1.differentiableOn (by norm_num) p hp)]
      exact hExt p he
  apply bncdR_source_family (x := fun _ ξ => x ξ) hE huIn hRange hX hBn05 hΛ hSol hSlope
  · exact fun ε hε => hd1.mono (hSeg ε hε)
  · intro ε hε ξ hξ
    rw [hdEq ε ξ hε hξ]
    exact chart.symm.derivWithin_pos (by norm_num) (hSeg ε hε hξ)
  · intro ε hε ξ hξ
    have hi := hSeg ε hε hξ
    have hγ := chart.leftInvOn (hCentre ε hε)
    rw [hHcentre ε hε] at hγ
    have hlow := chart.symm.strictMonoOn.monotoneOn
      (hSeg ε hε ⟨le_rfl,(hX ε hε).le⟩) hi hξ.1
    rw [hγ] at hlow
    exact ⟨(huε ε hε).1,(huε ε hε).2,hlow,(chart.mapsTo_inv hi).2⟩
  · exact hd1.continuousOn.comp hBlend hBlendMap
  · exact (hd1.continuousOn_derivWithin chart.uniqueDiffOn' (by norm_num)).comp
      hBlend hBlendMap |>.congr (fun p hp => hdEq p.1 (blend p) hp.1 (hBlendMem p hp))
  · exact hCone
  · exact hRadiusData

/-- Graph node BNCD-R (BNCD-CLOSE §3.2): the physical V cutoff used
in the common-chart proof is the inverse of the actual integral
coordinate at the fixed retained width. Its range and continuity
follow from the landed chart construction on the given background. -/
theorem bncdR_actual_cutoff_continuous
    {n : ℕ} {Λ uIn V₀ εa εb W : ℝ} {Ω r φ : ℝ × ℝ → ℝ}
    (hab : εa ≤ εb) (ha : 0 < εa) (hV₀ : 0 < V₀) (hW : 0 ≤ W)
    (hu : ∀ ε ∈ Icc εa εb, uEps ε ∈ Ico uIn 0)
    (hs : IsDoubleNullSolution 3 Λ (b0P n uIn V₀) Ω r φ)
    (hrpos : ∀ p ∈ regionExt uIn V₀, 0 < partialV (regionExt uIn V₀) r p)
    (hWidth : ∀ ε ∈ Icc εa εb, W ≤ bnTildeV n uIn V₀ Ω r ε V₀) :
    let Vcut := fun ε => Function.invFunOn (bnTildeV n uIn V₀ Ω r ε) (Icc 0 V₀) W
    MapsTo Vcut (Icc εa εb) (Icc 0 V₀) ∧ ContinuousOn Vcut (Icc εa εb) := by
  intro Vcut
  have hsub : regionExt uIn V₀ ⊆ b0P n uIn V₀ := fun _ hp =>
    ⟨hp.1,hp.2.1,(b0Vchart_neg (n := n) hp.2.1).le.trans hp.2.2.1,hp.2.2.2⟩
  have hΩ := hs.2.2.1.mono hsub
  have hr := hs.2.2.2.1.mono hsub
  have hto : MapsTo (fun p : ℝ × ℝ => (uEps p.1,p.2))
      (Icc εa εb ×ˢ Icc 0 V₀) (regionExt uIn V₀) :=
    fun p hp => ⟨(hu p.1 hp.1).1,(hu p.1 hp.1).2,hp.2⟩
  have hc := (bn01_continuousOn.comp continuousOn_fst
      (fun (p : ℝ × ℝ) (hp : p ∈ Icc εa εb ×ˢ Icc 0 V₀) => ha.trans_le hp.1.1)).prodMk
    (continuousOn_snd : ContinuousOn Prod.snd (Icc εa εb ×ˢ Icc 0 V₀))
  have hbase := hΩ.continuousOn.div
    (Calc.contDiffOn_partialV (CovRootA.uniqueDiffOn_regionExt hV₀) hr).continuousOn
    (fun p hp => (hrpos p hp).ne')
  have hF := bnc02_tildeV_joint_continuous (n := n) hab ha hV₀.le (hbase.comp hc hto)
    (fun p hp => div_pos (hs.2.2.2.2.2.1 _ (hsub (hto hp))) (hrpos _ (hto hp)))
  have hOnCone (ε : ℝ) (hε : ε ∈ Icc εa εb) (V : ℝ) (hV : V ∈ Icc 0 V₀) :
      (uEps ε,V) ∈ regionExt uIn V₀ := ⟨(hu ε hε).1,(hu ε hε).2,hV⟩
  have hDiff (ε : ℝ) (hε : ε ∈ Icc εa εb) :=
    (bnc02_tildeV_C4_diffeomorphism (n := n) hV₀ (ha.trans_le hε.1)
      (hu ε hε) hΩ hr
      (fun V hV => hs.2.2.2.2.2.1 _ (hsub (hOnCone ε hε V hV)))
      (fun V hV => hrpos _ (hOnCone ε hε V hV))).2
  have hImage (ε : ℝ) (hε : ε ∈ Icc εa εb) : W ∈ bnTildeV n uIn V₀ Ω r ε '' Icc 0 V₀ :=
    ⟨Vcut ε,(hDiff ε hε).mapsTo_inv ⟨hW,hWidth ε hε⟩,
      (hDiff ε hε).rightInvOn ⟨hW,hWidth ε hε⟩⟩
  exact ⟨fun ε hε => Function.invFunOn_mem (hImage ε hε),
    bnc02_inverse_parameter_continuous isCompact_Icc isCompact_Icc hF
      (fun ε hε => (hDiff ε hε).strictMonoOn.injOn) continuousOn_const hImage⟩

/-- Graph node BNCD-R (BNCD-CLOSE §3.2): compact-parameter radius
positivity on the entire retained polygon for the source's fixed
width. Both coordinate maps and the continuity needed for the
positive compact minimum are derived on the same fixed background.
The remaining inputs identify the BN-05 fields and cone data. -/
theorem bncdR_actual_common_chart_of_inputs
    {n : ℕ} (hn : 4 ≤ n) {Λ uIn V₀ vStar εstar κ₁ εa εb W : ℝ}
    {a₀ : ℝ → ℝ} {I J : ℝ → Set ℝ} {χ : ℝ → ℝ → ℝ}
    {Dmax cone initialXi initialV : ℝ → Set (ℝ × ℝ)}
    {Ω r φ Ωd rd φd : ℝ → ℝ × ℝ → ℝ} {Ωbg rbg φbg : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (huIn : uIn ∈ Ioo (-1 : ℝ) 0)
    (hV₀ : 0 < V₀) (hvStar : vStar < 0) (hab : εa ≤ εb) (hW : 0 ≤ W)
    (hRange : Icc εa εb ⊆ Ioo (0 : ℝ) (min εstar (eps1 uIn)))
    (hEarly : ∀ ε ∈ Icc εa εb, uEps ε ≤ vStar)
    (hSol : IsDoubleNullSolution 3 Λ (b0P n uIn V₀) Ωbg rbg φbg)
    (hMono : ∀ p ∈ b0D uIn,
      1/2 ≤ partialV (b0D uIn) (fun q => rbg (toUV n q)) p)
    (hExt : ∀ p ∈ regionExt uIn V₀, 0 < partialV (regionExt uIn V₀) rbg p)
    (hWidth : ∀ ε ∈ Icc εa εb, W ≤ bnTildeV n uIn V₀ Ωbg rbg ε V₀) :
    let Vcut := fun ε => Function.invFunOn (bnTildeV n uIn V₀ Ωbg rbg ε) (Icc 0 V₀) W
    let H := bnc01CommonCoordinate n vStar
    let X := H ∘ Vcut
    let K := Icc (b0VGamma n uIn) V₀
    let x := Function.invFunOn H K
    (∃ c₀ > 0, ∀ ε ∈ Ioo (0 : ℝ) εstar,
      kM uIn (Elem.uEps ε) (X ε) ⊆ Dmax ε ∧
      IsDoubleNullSolution 3 Λ (kM uIn (Elem.uEps ε) (X ε)) (Ω ε) (r ε) (φ ε) ∧
      IsDoubleNullSolution 3 Λ
        (paperChartDomain (I ε) (J ε) (χ ε) (kM uIn (Elem.uEps ε) (X ε)))
        (paperChartLapse (J ε) (χ ε) (Ω ε))
        (paperChartField (χ ε) (r ε)) (paperChartField (χ ε) (φ ε)) ∧
      (∀ p ∈ cone ε, Ω ε p = Ωd ε p ∧ r ε p = rd ε p ∧ φ ε p = φd ε p) ∧
      (∀ p ∈ kM uIn (Elem.uEps ε) (X ε) ∩ centerLine,
        r ε p = 0 ∧ Ω ε p = 1 ∧
        partialV (kM uIn (Elem.uEps ε) (X ε)) (r ε) p = 1/2 ∧
        hawkingMass Λ (kM uIn (Elem.uEps ε) (X ε)) (Ω ε) (r ε) p = 0 ∧
        φ ε p = (1-ε)*a₀ p.1) ∧
      (∀ p ∈ kM uIn (Elem.uEps ε) (X ε),
        0 < partialV (kM uIn (Elem.uEps ε) (X ε)) (r ε) p) ∧
      (∀ p ∈ kM uIn (Elem.uEps ε) (X ε), p ∉ centerLine → 0 < r ε p) ∧
      (∀ p ∈ initialXi ε, c₀ ≤ partialV (kM uIn (Elem.uEps ε) (X ε)) (r ε) p) ∧
      (∀ p ∈ initialV ε, c₀*κ₁ ≤ partialV
        (paperChartDomain (I ε) (J ε) (χ ε) (kM uIn (Elem.uEps ε) (X ε)))
        (paperChartField (χ ε) (r ε)) p)) →
    (hCone : ∀ ε ∈ Icc εa εb, ∀ ξ ∈ Icc (uEps ε) (X ε), (uEps ε,ξ) ∈ cone ε) →
    (hRadiusData : ∀ ε ∈ Icc εa εb, ∀ ξ ∈ Icc (uEps ε) (X ε),
      rd ε (uEps ε,ξ) = rbg (uEps ε,x ξ)) →
    ∃ m > 0, ∀ ε ∈ Icc εa εb, ∀ p ∈ kM uIn (uEps ε) (X ε),
      m ≤ partialV (kM uIn (uEps ε) (X ε)) (r ε) p ∧
      m*(p.2-p.1) ≤ r ε p ∧ ∀ δ > 0, δ ≤ p.2-p.1 → m*δ ≤ r ε p := by
  intro Vcut H X K x hBn05 hCone hRadiusData
  have hu (ε : ℝ) (hε : ε ∈ Icc εa εb) : uEps ε ∈ Ico uIn 0 :=
    ⟨((bn01_between_iff huIn.2 huIn.1 (hRange hε).1).mpr
      ((hRange hε).2.trans_le (min_le_right _ _))).1.le,uEps_neg (hRange hε).1⟩
  have ha : 0 < εa := (hRange ⟨le_rfl,hab⟩).1
  obtain ⟨hCut,hCutC⟩ := bncdR_actual_cutoff_continuous hab ha hV₀ hW hu hSol hExt hWidth
  exact bncdR_common_chart_of_inputs hn hΛ isCompact_Icc huIn hV₀ hvStar hRange hEarly
    hCut hCutC hSol hMono hExt hBn05 hCone hRadiusData

open Filter Topology B0x287 B0ChainB

/-- Graph node BNCD-R (BNCD-CLOSE §3.2): select the actual B0-BG
background and use its solution, monotonicity and exterior positivity
in the fixed-width common-chart radius bound. The same background
supplies the entire outgoing radius trace, across the old V=0
interface. The full BN-05 hypothesis remains to be instantiated. -/
theorem bncdR_from_landed_background_of_bn05
    (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0) :
    ∃ U Vstar κ C C_I : ℝ,
      0 < U ∧ 0 < Vstar ∧ 0 < κ ∧ 0 < C ∧ 0 < C_I ∧
      ∀ uIn V0 : ℝ, |uIn| ≤ U → uIn < 0 → 0 < V0 → V0 ≤ Vstar →
      ∃ Ω2 rbg φbg : ℝ × ℝ → ℝ,
    ((IsDoubleNullSolution 3 Λ (b0P n uIn V0) Ω2 rbg φbg ∧
      (∀ k : ℕ,
        ContDiffOn ℝ k (paperLapse n Ω2) (b0D uIn) ∧
        ContDiffOn ℝ k (fun p => rbg (toUV n p)) (b0D uIn) ∧
        ContDiffOn ℝ k (fun p => φbg (toUV n p)) (b0D uIn)) ∧
      ∀ u ∈ Ico uIn 0,
        rbg (u, b0VGamma n u) = 0 ∧
        hawkingMass Λ (b0P n uIn V0) Ω2 rbg (u, b0VGamma n u) = 0 ∧
        φbg (u, b0VGamma n u) = -b0c n * Real.log (-u) ∧
        partialV (b0P n uIn V0) rbg (u, b0VGamma n u) /
          (2 * (n : ℝ) * |b0VGamma n u| ^ (2 * (n : ℝ) - 1)) = 1 / 2) ∧
    (∀ p ∈ b0D uIn,
      partialV (b0D uIn) (fun q => rbg (toUV n q)) p = 1 / 2 + (|Λ| / 2) *
        ∫ u' in p.1..p.2, paperLapse n Ω2 (u',p.2) * rbg (toUV n (u',p.2)) ∧
      1 / 2 ≤ partialV (b0D uIn) (fun q => rbg (toUV n q)) p ∧
      (p.2 - p.1) / 2 ≤ rbg (toUV n p)) ∧
    (∀ p ∈ regionExt uIn V0,
      κ / 4 * |p.1| ^ (b0c n ^ (2 : ℕ) + 2) ≤ partialV (regionExt uIn V0) rbg p ∧
      0 < κ / 4 * |p.1| ^ (b0c n ^ (2 : ℕ) + 2)) ∧
    ((∀ p ∈ b0P n uIn V0 \ B0x287.gammaP n uIn, 0 < rbg p) ∧
      ∀ p ∈ regionExt uIn V0,
        rbg (p.1,0) ≤ rbg p ∧ |p.1| / 2 ≤ rbg (p.1,0) ∧ 0 < |p.1| / 2) ∧
    (∀ Vflat ∈ Ioc 0 V0,
      let rIn := gaugeF uIn rbg Vflat / 2
      let rBg := gaugeF uIn rbg V0 / 2
      (∀ ρ ∈ Icc 0 rIn, initialScalar n uIn V0 rbg φbg ρ =
        φbg (uIn,Function.invFunOn (gaugeF uIn rbg) (Icc (b0VGamma n uIn) V0) (2 * ρ))) ∧
      ContDiffOn ℝ 3 (initialScalar n uIn V0 rbg φbg) (Icc 0 rIn) ∧
      ContDiffOn ℝ 3 (initialScalar n uIn V0 rbg φbg) (Icc 0 rBg) ∧
      (Vflat < V0 → rIn < rBg) ∧
      derivWithin (initialScalar n uIn V0 rbg φbg) (Icc 0 rIn) 0 = b0c n / |uIn|) ∧
    (0 < C_I ∧ 0 < C ∧ (let D := toUV n '' B0.regionII n Λ uIn
      let uC := fun V => uCurve (b0c n) Λ (b0vOfV n V)
      let dVa := fun p : ℝ × ℝ =>
        (n : ℝ) * |p.2| ^ (2 * n - 1) + (n : ℝ) * (4 : ℝ) ^ (-2 * b0c n ^ (2 : ℕ) - 1 / 2) *
          (|Λ| / (b0c n ^ (2 : ℕ) + 2)) * |p.2| ^ (2 * (n : ℝ) - 1 - 2 * (n : ℝ) * b0c n ^ (2 : ℕ)) *
            |p.1| ^ (b0c n ^ (2 : ℕ) + 2)
      let dU := partialU D
      let dV := partialV D
      let gammaQ := fun p => Ω2 p / dV rbg p
      let logQ := fun p => Real.log (Ω2 p)
      (∀ p ∈ D,
        -- `C0 estimates II`
        C_I⁻¹ * |p.1| ≤ rbg p ∧ rbg p ≤ C_I * |p.1| ∧
        C_I⁻¹ * (|p.1| ^ 2 + |p.2| ^ (2 * (n : ℝ) - 1) * |p.1| ^ (-(b0c n) ^ (2 : ℕ)))⁻¹ ≤ gammaQ p ∧
        gammaQ p ≤ C_I * (|p.1| ^ 2 + |p.2| ^ (2 * (n : ℝ) - 1) * |p.1| ^ (-(b0c n) ^ (2 : ℕ)))⁻¹ ∧
        C_I⁻¹ * (|p.1| ^ ((b0c n) ^ (2 : ℕ) + 2) + |p.2| ^ (2 * (n : ℝ) - 1)) ≤ dV rbg p ∧
        dV rbg p ≤ C_I * (|p.1| ^ ((b0c n) ^ (2 : ℕ) + 2) + |p.2| ^ (2 * (n : ℝ) - 1)) ∧
        C_I⁻¹ * |p.1| ^ ((b0c n) ^ (2 : ℕ)) ≤ Ω2 p ∧ Ω2 p ≤ C_I * |p.1| ^ ((b0c n) ^ (2 : ℕ)) ∧
        -- `du φbg leading asymptotic`
        |dU φbg p - (b0c n / |p.1|)| ≤ C_I * |p.1| ^ (1 - b0alpha n) ∧
        -- `bound for dV φbg II`
        |dV φbg p| ≤ C_I * (|p.2| ^ ((n : ℝ) - 1) * |p.1| ^ (-(1 / 2) : ℝ) + |p.1| ^ ((b0c n) ^ (2 : ℕ) + 1)) ∧
        |dU (dV φbg) p| ≤ C_I * (|p.2| ^ ((n : ℝ) - 1) * |p.1| ^ (-(3 / 2) : ℝ) + |p.1| ^ ((b0c n) ^ (2 : ℕ))) ∧
        -- `bound for du Omega II`
        |dU logQ p| ≤ C_I * |p.1| ^ (-1 : ℝ) ∧
        -- `bound for dV Omega II`
        |dV logQ p| + |dV logQ (uC p.2, p.2)| ≤
          C_I * (|p.1| ^ ((b0c n) ^ (2 : ℕ) + 1) + |p.2| ^ ((n : ℝ) - 1) * |uC p.2| ^ (-(1 / 2) : ℝ)) ∧
        -- `bound for dV2 rbg II`
        |dV (dV rbg) p| ≤ C_I * (|p.1| ^ (2 * (b0c n) ^ (2 : ℕ) + 3) +
          |p.1| ^ ((b0c n) ^ (2 : ℕ) + 2) * |p.2| ^ ((n : ℝ) - 1) * |uC p.2| ^ (-(1 / 2) : ℝ) +
          |p.2| ^ (2 * (n : ℝ) - 2)) ∧
        -- L.1732
        |dU (dU rbg) p| ≤ C_I * |p.1| ∧
        -- `bound for dV2 φbg II`
        |Real.sqrt (rbg p) * dV (dV φbg) p| ≤ C_I * (|p.2| ^ ((n : ℝ) - 2) + |p.1| ^ (2 * (b0c n) ^ (2 : ℕ) + 5 / 2)) ∧
        |dU (dV (dV φbg)) p| ≤
          C_I * (|p.1| ^ (-(3 / 2) : ℝ) * |p.2| ^ ((n : ℝ) - 2) + |p.1| ^ (2 * (b0c n) ^ (2 : ℕ) + 1)) ∧
        -- `bound for dudV Omega II`
        |dU (dV logQ) p| ≤ C_I * (|p.1| ^ ((b0c n) ^ (2 : ℕ)) + |p.2| ^ ((n : ℝ) - 1) * |p.1| ^ (-(3 / 2) : ℝ)) ∧
        -- `bound for dV2 Omega II`
        |dV (dV logQ) p| ≤
          C_I * (|p.1| ^ (2 * (b0c n) ^ (2 : ℕ) + 2) + |p.2| ^ ((n : ℝ) - 2) * |uC p.2| ^ (-(1 / 2) : ℝ)) ∧
        -- `bound for 3 der of rbg II`
        |dU (dU (dV rbg)) p| ≤ C_I * |p.1| ^ ((b0c n) ^ (2 : ℕ)) ∧
        |dU (dV (dV rbg)) p| ≤ C_I * (|p.1| ^ (2 * (b0c n) ^ (2 : ℕ) + 2) +
          |p.2| ^ ((n : ℝ) - 1) * |uC p.2| ^ (-(1 / 2) : ℝ) * |p.1| ^ ((b0c n) ^ (2 : ℕ) + 1)) ∧
        -- `bound for dV3 rbg II`
        |dV (dV (dV rbg)) p| ≤ C_I * (|p.1| ^ (3 * (b0c n) ^ (2 : ℕ) + 4) +
          |p.1| ^ ((b0c n) ^ (2 : ℕ) + 2) * |p.2| ^ ((n : ℝ) - 2) * |uC p.2| ^ (-(1 / 2) : ℝ) +
          |p.2| ^ (2 * (n : ℝ) - 3)) ∧
        -- `bound for dV3 φbg II`
        |Real.sqrt (rbg p) * dV (dV (dV φbg)) p| ≤
          C_I * (|p.1| ^ (3 * (b0c n) ^ (2 : ℕ) + 7 / 2) + |p.2| ^ ((n : ℝ) - 3) +
          |p.2| ^ ((n : ℝ) - 2) * |uC p.2| ^ (-(1 / 2) : ℝ) * |p.1| ^ ((b0c n) ^ (2 : ℕ) + 3 / 2)) ∧
        -- `bound for dV3 Omega II`
        |dV (dV (dV logQ)) p| ≤ C_I * (|p.1| ^ (3 * (b0c n) ^ (2 : ℕ) + 3) +
          |p.2| ^ ((n : ℝ) - 2) * |uC p.2| ^ (-(1 / 2) : ℝ) + |p.2| ^ ((n : ℝ) - 3) * |p.1| ^ (-(1 / 2) : ℝ)) ∧
        -- `bound for dV4 rbg II`
        |dV (dV (dV (dV rbg))) p| ≤ C_I * (|p.1| ^ (4 * (b0c n) ^ (2 : ℕ) + 5) +
          |p.1| ^ ((b0c n) ^ (2 : ℕ) + 2) * |p.2| ^ ((n : ℝ) - 2) * |uC p.2| ^ (-(1 / 2) : ℝ) + |p.2| ^ ((n : ℝ) - 3))) ∧
      (∀ p ∈ D,
        |rbg p+p.1/2| ≤ C_I*|p.1|^((b0c n)^(2 : ℕ)+2) ∧
        |dU rbg p+1/2| ≤ C_I*|p.1|^(2 : ℕ) ∧
        |dV rbg p-dVa p| ≤ C_I*|dVa p| *|p.1|^(2-b0alpha n)) ∧
      (let RI := B0.regionI n Λ uIn
       let thetaC := fun v =>
         let p := (uCurve (b0c n) Λ v,v)
         Real.sqrt (rbg (toUV n p))*partialV RI (φbg ∘ toUV n) p /
           partialV RI (rbg ∘ toUV n) p
       let phiC := fun u => φbg (u,b0VC n Λ u)
       let approx := phiA (b0c n) Λ thetaC phiC
       let psi := fun p : ℝ × ℝ => φbg p-approx (p.1,b0vOfV n p.2)
       (∀ p ∈ D,
         |approx (p.1,b0vOfV n p.2)+b0c n*Real.log (-p.1)-2*b0c n*Real.log 2| ≤
           C_I*|p.1|^(2-b0alpha n) ∧
         let E := regionIIRect n (b0c n) Λ uIn p.1 p.2
         (∫ W in b0VC n Λ p.1..p.2, (partialV E psi (p.1,W))^2)+
           (∫ u' in p.1..uC p.2, ∫ W in b0VC n Λ u'..p.2,
             |u'|⁻¹*(partialV E psi (u',W))^2) ≤
               |p.1|^(2+(4*(n : ℝ)-1)/(8*(n : ℝ)^2))) ∧
       ∀ u ∈ Ico uIn 0, approx (u,Elem.b0vC n Λ u) = phiC u)) ∧
    (∀ p ∈ regionExt uIn V0,
        C⁻¹ * |Real.log (-p.1)| ≤ |φbg p| ∧ |φbg p| ≤ C * |Real.log (-p.1)| ∧
        C⁻¹ * |p.1|⁻¹ ≤ |partialU (regionExt uIn V0) φbg p| ∧
        |partialU (regionExt uIn V0) φbg p| ≤ C * |p.1|⁻¹ ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
          |((partialV (regionExt uIn V0))^[j] φbg) p| ≤
            C * |p.1| ^ ((j : ℝ) * (b0c n ^ (2 : ℕ) + 1))) ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
          |((partialV (regionExt uIn V0))^[j - 1]
            (partialU (regionExt uIn V0) (partialV (regionExt uIn V0) φbg))) p| ≤
              C * |p.1| ^ ((j : ℝ) * (b0c n ^ (2 : ℕ) + 1) - 1)) ∧
        |rbg p + p.1 / 2| ≤ C * |p.1| ^ (b0c n ^ (2 : ℕ) + 2) ∧
        |partialU (regionExt uIn V0) rbg p + 1 / 2| ≤
          C * |p.1| ^ (b0c n ^ (2 : ℕ) + 1) ∧
        |partialV (regionExt uIn V0) rbg p - κ / 2 * |p.1| ^ (b0c n ^ (2 : ℕ) + 2)| ≤
          C * (|κ / 2 * |p.1| ^ (b0c n ^ (2 : ℕ) + 2)| * |p.1| ^ (2 - b0alpha n)) ∧
        (∀ i : ℕ, i ≤ 4 → |((partialV (regionExt uIn V0))^[i] rbg) p| ≤
          C * |p.1| ^ ((i : ℝ) * (b0c n ^ (2 : ℕ) + 1) + 1)) ∧
        |partialU (regionExt uIn V0) rbg p| ≤ C ∧
        (∀ i : ℕ, 1 ≤ i → i ≤ 4 →
          |((partialV (regionExt uIn V0))^[i - 1]
            (partialU (regionExt uIn V0) (partialV (regionExt uIn V0) rbg))) p| ≤
              C * |p.1| ^ ((i : ℝ) * (b0c n ^ (2 : ℕ) + 1))) ∧
        C⁻¹ * |p.1| ^ (b0c n ^ (2 : ℕ)) ≤ Ω2 p ∧ Ω2 p ≤ C * |p.1| ^ (b0c n ^ (2 : ℕ)) ∧
        |partialU (regionExt uIn V0) Ω2 p| ≤ C * |p.1| ^ (b0c n ^ (2 : ℕ) - 1) ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
          |((partialV (regionExt uIn V0))^[j] (fun q => Real.log (Ω2 q))) p| ≤
            C * |p.1| ^ ((j : ℝ) * (b0c n ^ (2 : ℕ) + 1))) ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
          |((partialV (regionExt uIn V0))^[j - 1]
            (partialU (regionExt uIn V0)
              (partialV (regionExt uIn V0) (fun q => Real.log (Ω2 q))))) p| ≤
            C * |p.1| ^ ((j : ℝ) * (b0c n ^ (2 : ℕ) + 1) - 1))))) ∧
    ∀ {vStar εstar κ₁ εa εb W : ℝ}
    {a₀ : ℝ → ℝ} {I J : ℝ → Set ℝ} {χ : ℝ → ℝ → ℝ}
    {Dmax initialXi initialV : ℝ → Set (ℝ × ℝ)}
    {Ω r φ Ωd φd : ℝ → ℝ × ℝ → ℝ},
    vStar ∈ Ioo (uEps εa) 0 → εa ≤ εb → 0 ≤ W →
    Icc εa εb ⊆ Ioo (0 : ℝ) (min εstar (eps1 uIn)) →
    (∀ ε ∈ Icc εa εb, W ≤ bnTildeV n uIn V0 Ω2 rbg ε V0) →
    let Vcut := fun ε => Function.invFunOn (bnTildeV n uIn V0 Ω2 rbg ε) (Icc 0 V0) W
    let H := bnc01CommonCoordinate n vStar
    let X := H ∘ Vcut
    let K := Icc (b0VGamma n uIn) V0
    let x := Function.invFunOn H K
    let cone := fun ε => {p : ℝ × ℝ | p.1 = uEps ε ∧ p.2 ∈ Icc (uEps ε) (X ε)}
    let rd := fun (_ : ℝ) (p : ℝ × ℝ) => rbg (p.1,x p.2)
    (∃ c₀ > 0, ∀ ε ∈ Ioo (0 : ℝ) εstar,
      kM uIn (Elem.uEps ε) (X ε) ⊆ Dmax ε ∧
      IsDoubleNullSolution 3 Λ (kM uIn (Elem.uEps ε) (X ε)) (Ω ε) (r ε) (φ ε) ∧
      IsDoubleNullSolution 3 Λ
        (paperChartDomain (I ε) (J ε) (χ ε) (kM uIn (Elem.uEps ε) (X ε)))
        (paperChartLapse (J ε) (χ ε) (Ω ε))
        (paperChartField (χ ε) (r ε)) (paperChartField (χ ε) (φ ε)) ∧
      (∀ p ∈ cone ε, Ω ε p = Ωd ε p ∧ r ε p = rd ε p ∧ φ ε p = φd ε p) ∧
      (∀ p ∈ kM uIn (Elem.uEps ε) (X ε) ∩ centerLine,
        r ε p = 0 ∧ Ω ε p = 1 ∧
        partialV (kM uIn (Elem.uEps ε) (X ε)) (r ε) p = 1/2 ∧
        hawkingMass Λ (kM uIn (Elem.uEps ε) (X ε)) (Ω ε) (r ε) p = 0 ∧
        φ ε p = (1-ε)*a₀ p.1) ∧
      (∀ p ∈ kM uIn (Elem.uEps ε) (X ε),
        0 < partialV (kM uIn (Elem.uEps ε) (X ε)) (r ε) p) ∧
      (∀ p ∈ kM uIn (Elem.uEps ε) (X ε), p ∉ centerLine → 0 < r ε p) ∧
      (∀ p ∈ initialXi ε, c₀ ≤ partialV (kM uIn (Elem.uEps ε) (X ε)) (r ε) p) ∧
      (∀ p ∈ initialV ε, c₀*κ₁ ≤ partialV
        (paperChartDomain (I ε) (J ε) (χ ε) (kM uIn (Elem.uEps ε) (X ε)))
        (paperChartField (χ ε) (r ε)) p)) →
    ∃ m > 0, ∀ ε ∈ Icc εa εb, ∀ p ∈ kM uIn (uEps ε) (X ε),
      m ≤ partialV (kM uIn (uEps ε) (X ε)) (r ε) p ∧
      m*(p.2-p.1) ≤ r ε p ∧ ∀ δ > 0, δ ≤ p.2-p.1 → m*δ ≤ r ε p := by
  obtain ⟨U₀,Vstar,κ,C,C_I,hU₀,hVstar,hκ,hC,hCI,provide⟩ :=
    B0ChainC.b0Bg_source n hn Λ hΛ
  refine ⟨min U₀ (1/2),Vstar,κ,C,C_I,
    lt_min hU₀ (by norm_num),hVstar,hκ,hC,hCI,?_⟩
  intro uIn V0 huBound huIn hV0 hVstarBound
  obtain ⟨Ω2,rbg,φbg,hBG⟩ := provide uIn V0
    (huBound.trans (min_le_left _ _)) huIn hV0 hVstarBound
  refine ⟨Ω2,rbg,φbg,hBG,?_⟩
  intro vStar εstar κ₁ εa εb W a₀ I J χ Dmax initialXi initialV Ω r φ Ωd φd
    hvStar hab hW hRange hWidth Vcut H X K x cone rd hBn05
  have hu : uIn ∈ Ioo (-1 : ℝ) 0 := by
    have hh := huBound.trans (min_le_right U₀ (1/2))
    rw [abs_of_neg huIn] at hh
    exact ⟨by linarith,huIn⟩
  have hEarly (ε : ℝ) (hε : ε ∈ Icc εa εb) : uEps ε ≤ vStar :=
    (bn01_strictAntiOn.antitoneOn (hRange ⟨le_rfl,hab⟩).1 (hRange hε).1 hε.1).trans
      hvStar.1.le
  exact bncdR_actual_common_chart_of_inputs hn hΛ hu hV0 hvStar.2 hab hW hRange hEarly
    hBG.1.1 (fun p hp => (hBG.2.1 p hp).2.1)
    (fun p hp => (hBG.2.2.1 p hp).2.trans_le (hBG.2.2.1 p hp).1) hWidth
    hBn05 (fun _ _ _ hξ => ⟨rfl,hξ⟩) (fun _ _ _ _ => rfl)

end CriticalCollapse.BnChainB
