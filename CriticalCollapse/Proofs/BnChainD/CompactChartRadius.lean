module

public import CriticalCollapse.Proofs.BnChainB.CommonChartRadius

@[expose] public section
set_option autoImplicit false

namespace CriticalCollapse.BnChainD

open Set B0 B0x287 Elem BnChainA BnChainB Bnc181 DoubleNull Geom

/-- BNC09-07. Propagate the compact positive
minimum of the prescribed outgoing derivative over the polygon. -/
private theorem compact_radius_from_trace
    {E : Set ℝ} {Λ uIn εstar : ℝ} {X a₀ : ℝ → ℝ}
    {Ω r φ : ℝ → ℝ × ℝ → ℝ}
    (hE : IsCompact E) (huIn : uIn ∈ Ioo (-1 : ℝ) 0)
    (hRange : E ⊆ Ioo (0 : ℝ) (min εstar (Elem.eps1 uIn)))
    (hX : ∀ ε ∈ E, Elem.uEps ε < X ε)
    (hSolutionData : ∀ ε ∈ E,
      IsDoubleNullSolution 3 Λ (kM uIn (uEps ε) (X ε)) (Ω ε) (r ε) (φ ε) ∧
      ∀ p ∈ kM uIn (uEps ε) (X ε) ∩ centerLine,
        r ε p = 0 ∧ partialV (kM uIn (uEps ε) (X ε)) (r ε) p = 1/2 ∧
        Ω ε p = 1 ∧ φ ε p = (1-ε)*a₀ p.1)
    {Dbg : Set (ℝ × ℝ)} {Ωbg rbg φbg : ℝ × ℝ → ℝ} {x : ℝ → ℝ → ℝ}
    (hΛ : Λ < 0) (hbackground : IsDoubleNullSolution 3 Λ Dbg Ωbg rbg φbg)
    (hBgSlope : ∀ p ∈ Dbg, 0 < partialV Dbg rbg p)
    (hx : ∀ ε ∈ E, ContDiffOn ℝ 1 (x ε) (Icc (Elem.uEps ε) (X ε)))
    (hxpos : ∀ ε ∈ E, ∀ ξ ∈ Icc (Elem.uEps ε) (X ε),
      0 < derivWithin (x ε) (Icc (Elem.uEps ε) (X ε)) ξ)
    (hmap : ∀ ε ∈ E, ∀ ξ ∈ Icc (Elem.uEps ε) (X ε), (Elem.uEps ε,x ε ξ) ∈ Dbg)
    (hChartC0 : ContinuousOn (fun p : ℝ × ℝ =>
      x p.1 ((1-p.2)*Elem.uEps p.1+p.2*X p.1)) (E ×ˢ Icc (0 : ℝ) 1))
    (hChartC1 : ContinuousOn (fun p : ℝ × ℝ =>
      derivWithin (x p.1) (Icc (Elem.uEps p.1) (X p.1))
        ((1-p.2)*Elem.uEps p.1+p.2*X p.1)) (E ×ˢ Icc (0 : ℝ) 1))
    (hRadiusData : ∀ ε ∈ E, ∀ ξ ∈ Icc (uEps ε) (X ε),
      r ε (uEps ε,ξ) = rbg (uEps ε,x ε ξ)) :
    ∃ m > 0, ∀ ε ∈ E, ∀ p ∈ kM uIn (Elem.uEps ε) (X ε),
      m ≤ partialV (kM uIn (Elem.uEps ε) (X ε)) (r ε) p ∧
      m*(p.2-p.1) ≤ r ε p ∧ ∀ δ > 0, δ ≤ p.2-p.1 → m*δ ≤ r ε p := by
  have hu : ∀ ε ∈ E, uIn < Elem.uEps ε := by
    intro ε hε
    exact ((Elem.bn01_between_iff huIn.2 huIn.1 (hRange hε).1).mpr
      ((hRange hε).2.trans_le (min_le_right _ _))).1
  let g := fun ε ξ => partialV Dbg rbg (Elem.uEps ε,x ε ξ)*
    derivWithin (x ε) (Icc (Elem.uEps ε) (X ε)) ξ
  have hblend (ε z : ℝ) (hε : ε ∈ E) (hz : z ∈ Icc (0 : ℝ) 1) :
      (1-z)*Elem.uEps ε+z*X ε ∈ Icc (Elem.uEps ε) (X ε) := by
    constructor <;> nlinarith [hX ε hε,hz.1,hz.2]
  have huc : ContinuousOn (fun p : ℝ × ℝ => Elem.uEps p.1) (E ×ˢ Icc (0 : ℝ) 1) :=
    (Elem.bn01_continuousOn.mono (fun ε hε => (hRange hε).1)).comp
      continuousOn_fst (fun _ hp => hp.1)
  have hparam := huc.prodMk hChartC0
  have hparamMap : MapsTo (fun p : ℝ × ℝ =>
      (Elem.uEps p.1,x p.1 ((1-p.2)*Elem.uEps p.1+p.2*X p.1)))
      (E ×ˢ Icc (0 : ℝ) 1) Dbg :=
    fun p hp => hmap p.1 hp.1 _ (hblend p.1 p.2 hp.1 hp.2)
  have hg : ContinuousOn (fun p : ℝ × ℝ =>
      g p.1 ((1-p.2)*Elem.uEps p.1+p.2*X p.1)) (E ×ˢ Icc (0 : ℝ) 1) :=
    (((Calc.contDiffOn_partialV hbackground.2.1 hbackground.2.2.2.1).continuousOn.comp
      hparam hparamMap).mul hChartC1)
  have hgpos : ∀ ε ∈ E, ∀ ξ ∈ Icc (Elem.uEps ε) (X ε), 0 < g ε ξ :=
    fun ε hε ξ hξ => mul_pos (hBgSlope _ (hmap ε hε ξ hξ)) (hxpos ε hε ξ hξ)
  apply bncdR_propagation (a := fun ε u => (1-ε)*a₀ u) hΛ hE hX hu hg hgpos
    (fun ε hε => (hSolutionData ε hε).1)
  · intro ε hε p hp heq
    exact (hSolutionData ε hε).2 p ⟨hp,heq⟩
  · intro ε hε ξ hξ
    let I := Icc (Elem.uEps ε) (X ε)
    have hI := uniqueDiffOn_Icc (hX ε hε)
    have heq := hRadiusData ε hε
    have hd := (hx ε hε).differentiableOn (by norm_num) ξ hξ
    have hpath := (hasDerivWithinAt_const ξ I (Elem.uEps ε)).prodMk hd.hasDerivWithinAt
    have hbg := (hbackground.2.2.2.1.differentiableOn (by norm_num)
      (Elem.uEps ε,x ε ξ) (hmap ε hε ξ hξ)).hasFDerivWithinAt.comp_hasDerivWithinAt
        ξ hpath (hmap ε hε)
    have hcoef : fderivWithin ℝ rbg Dbg (Elem.uEps ε,x ε ξ)
        (0,derivWithin (x ε) I ξ) = g ε ξ := by
      rw [show ((0 : ℝ),derivWithin (x ε) I ξ) =
        derivWithin (x ε) I ξ • ((0 : ℝ),1) by simp,map_smul]
      simp only [smul_eq_mul,g,partialV,mul_comm,I]
    rw [hcoef] at hbg
    exact (hbg.congr (fun y hy => heq y hy) (heq ξ hξ)).derivWithin (hI ξ hξ)


/-- BNC09-07. The uniform radius estimate uses
the actual source fields on the compact common-chart window and the
derivative of the prescribed radius trace including its endpoints. -/
theorem bnc0907_compact_radius_of_prescribed_trace
    {n : ℕ} (hn : 4 ≤ n)
    {E : Set ℝ} {Λ uIn V₀ vStar εstar : ℝ}
    {Vcut a₀ : ℝ → ℝ} {Ω r φ : ℝ → ℝ × ℝ → ℝ}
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
    (hSolutionData : ∀ ε ∈ E,
      IsDoubleNullSolution 3 Λ (kM uIn (uEps ε) (X ε)) (Ω ε) (r ε) (φ ε) ∧
      ∀ p ∈ kM uIn (uEps ε) (X ε) ∩ centerLine,
        r ε p = 0 ∧ partialV (kM uIn (uEps ε) (X ε)) (r ε) p = 1/2 ∧
        Ω ε p = 1 ∧ φ ε p = (1-ε)*a₀ p.1) →
    (hRadiusData : ∀ ε ∈ E, ∀ ξ ∈ Icc (uEps ε) (X ε),
      r ε (uEps ε,ξ) = rbg (uEps ε,x ξ)) →
    ∃ m > 0, ∀ ε ∈ E, ∀ p ∈ kM uIn (uEps ε) (X ε),
      m ≤ partialV (kM uIn (uEps ε) (X ε)) (r ε) p ∧
      m*(p.2-p.1) ≤ r ε p ∧ ∀ δ > 0, δ ≤ p.2-p.1 → m*δ ≤ r ε p := by
  intro H X K x hSolutionData hRadiusData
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
  apply compact_radius_from_trace (x := fun _ ξ => x ξ) hE huIn hRange hX hSolutionData hΛ hSol hSlope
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
  · exact hRadiusData


end CriticalCollapse.BnChainD
