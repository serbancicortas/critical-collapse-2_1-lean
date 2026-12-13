module

public import CriticalCollapse.Proofs.BnChainA.MovingCentreChart
public import CriticalCollapse.Proofs.BnChainA.NativeConeBounds
public import CriticalCollapse.Proofs.BnChainA.SourceChartContinuation

@[expose] public section
namespace CriticalCollapse.BnChainA

open Set B0 BnChainB DoubleNull Geom LocRi191

/-- The negative cone bound and the exterior bound on an identified native
rectangle give the BNASM-C0 inequalities on every retained width. The
constant is chosen before either width, the smoothing point and the fields.
The two closed source slices give the same within-domain derivatives at
zero. -/
theorem bnasmC0_retained_cone_from_exterior {n : ℕ} (hn : 1 ≤ n)
    {Λ uIn cNeg cNative κ₁ : ℝ} (huIn : uIn < 0)
    (hNeg : 0 < cNeg) (hNative : 0 < cNative) (hκ : 0 < κ₁) :
    ∃ c₀ > 0,
    ∀ {a vStar V0 : ℝ}, uIn < a → a ≤ vStar → vStar < 0 → 0 < V0 →
    let H := bnc01CommonCoordinate n vStar
    let A := b0VGamma n uIn
    let K := fun B => kM uIn a (H B)
    let D := fun B => bndRetainedOldV n uIn a B
    ∀ {Ω r φ ΩE rE φE : ℝ × ℝ → ℝ} {W : ℝ → ℝ},
      IsDoubleNullSolution 3 Λ (K V0) Ω r φ →
      (∀ V ∈ Icc A 0, cNeg ≤ partialV (D 0) (paperChartField H r) (uIn,V)) →
      IsIncrDiffeoOn 4 W (Function.invFunOn W (Icc 0 V0))
        (Icc 0 V0) (Icc (W 0) (W V0)) →
      IsDoubleNullSolution 3 Λ (kR uIn a (W 0) (W V0)) ΩE rE φE →
      (∀ V ∈ Icc 0 V0, rE (uIn,W V) = r (uIn,H V)) →
      (∀ V ∈ Icc 0 V0, κ₁ ≤ derivWithin W (Icc 0 V0) V) →
      (∀ w ∈ Icc (W 0) (W V0), cNative ≤
        partialV (kR uIn a (W 0) (W V0)) rE (uIn,w)) →
    ∀ B ∈ Icc 0 V0,
      (∀ V ∈ Icc A B, c₀ ≤ partialV (D B) (paperChartField H r) (uIn,V)) ∧
      (∀ ξ ∈ Icc uIn (H B), c₀ ≤ partialV (K B) r (uIn,ξ)) := by
  let lower := min cNeg (κ₁*cNative)
  have hLower : 0 < lower := lt_min hNeg (mul_pos hκ hNative)
  obtain ⟨c₀,hc₀,_,transfer⟩ := bnasmC0_moving_chart_transfer hn (Λ := Λ) huIn hLower
  refine ⟨c₀,hc₀,?_⟩
  intro a vStar V0 ha hStar hStar0 hV0 H A K D Ω r φ ΩE rE φE W hs hneg hW hsE hrE hj hSlope B hB
  have hmono : StrictMono H := (bnc01_common_smooth hn hStar0).2.1
  have hA : A < 0 := b0Vchart_neg huIn
  have hAt : b0VGamma n a < 0 := b0Vchart_neg (hStar.trans_lt hStar0)
  have hH0 : a < H 0 := by
    rw [← bnc01_common_centre hn hStar0 hStar]
    exact hmono hAt
  have hDiff (b : ℝ) (hb : 0 ≤ b) : UniqueDiffOn ℝ (K b) :=
    gtContU_uniqueDiff_kM ha (hH0.trans_le (hmono.monotone hb))
  have hSub {b c : ℝ} (hbc : b ≤ c) : K b ⊆ K c :=
    fun _ hp => ⟨hp.1,hp.2.1,hp.2.2.1,hp.2.2.2.trans (hmono.monotone hbc)⟩
  have hCommon (b : ℝ) (hb : b ∈ Icc 0 V0) :
      IsDoubleNullSolution 3 Λ (K b) Ω r φ :=
    Model2.isDoubleNullSolution_mono hs (hSub hb.2) (hDiff b hb.1)
  have hOld (b : ℝ) (hb : b ∈ Icc 0 V0) :
      IsDoubleNullSolution 3 Λ (D b) (paperChartLapse (Icc A b) H Ω)
        (paperChartField H r) (paperChartField H φ) := by
    obtain ⟨he,hchart⟩ := bndO1_source_chart hn ha hStar hStar0 hb.1
    change IsDoubleNullSolution 3 Λ (bndRetainedOldV n uIn a b)
      (paperChartLapse (Icc A b) H Ω) (paperChartField H r) (paperChartField H φ)
    rw [← he] at hchart ⊢
    exact bn05_paper_representation hchart (hCommon b hb)
  have hCone {b V : ℝ} (hV : V ∈ Icc A b) : (uIn,V) ∈ D b :=
    ⟨le_rfl,ha.le,hV.1,hV.2⟩
  have hOldDiff {b V : ℝ} (hb : b ∈ Icc 0 V0) (hV : V ∈ Icc A b) :
      DifferentiableWithinAt ℝ (paperChartField H r) (D b) (uIn,V) :=
    (hOld b hb).2.2.2.1.differentiableOn (by norm_num) _ (hCone hV)
  have hEZ (V : ℝ) (hV : V ∈ Icc 0 V0) : (uIn,W V) ∈ kR uIn a (W 0) (W V0) :=
    ⟨⟨le_rfl,ha.le⟩, hW.mapsTo hV⟩
  have hExt := bnasmC0_closed_cone_covariance_within hV0
    (fun V hV => hCone ⟨hA.le.trans hV.1,hV.2⟩) hEZ
    (fun V hV => hOldDiff ⟨hV0.le,le_rfl⟩ ⟨hA.le.trans hV.1,hV.2⟩)
    (fun V hV => hsE.2.2.2.1.differentiableOn (by norm_num) _ (hEZ V hV))
    (fun V hV => (hW.contDiffOn.differentiableOn (by norm_num) V hV).hasDerivWithinAt)
    (fun V hV => (hrE V hV).symm)
  have hExterior (V : ℝ) (hV : V ∈ Icc 0 V0) :
      κ₁*cNative ≤ partialV (D V0) (paperChartField H r) (uIn,V) := by
    rw [hExt V hV]
    exact mul_le_mul (hj V hV) (hSlope _ (hW.mapsTo hV)) hNative.le (hκ.le.trans (hj V hV))
  have hNegTransfer := bnasmC0_closed_cone_covariance_within hA
    (fun V (hV : V ∈ Icc A 0) => hCone ⟨hV.1,hV.2.trans hB.1⟩)
    (fun V hV => hCone hV)
    (fun V hV => hOldDiff hB ⟨hV.1,hV.2.trans hB.1⟩)
    (fun V hV => hOldDiff ⟨le_rfl,hV0.le⟩ hV)
    (fun V _ => (hasDerivAt_id V).hasDerivWithinAt)
    (fun _ _ => rfl)
  have hTotal (V : ℝ) (hV : V ∈ Icc A B) :
      lower ≤ partialV (D B) (paperChartField H r) (uIn,V) := by
    by_cases hVn : V ≤ 0
    · rw [hNegTransfer V ⟨hV.1,hVn⟩,one_mul]
      exact (min_le_left _ _).trans (hneg V ⟨hV.1,hVn⟩)
    · have hBp : 0 < B := (lt_of_not_ge hVn).trans_le hV.2
      have hPosTransfer := bnasmC0_closed_cone_covariance_within hBp
        (fun x (hx : x ∈ Icc 0 B) => hCone ⟨hA.le.trans hx.1,hx.2⟩)
        (fun x hx => hCone ⟨hA.le.trans hx.1,hx.2.trans hB.2⟩)
        (fun x hx => hOldDiff hB ⟨hA.le.trans hx.1,hx.2⟩)
        (fun x hx => hOldDiff ⟨hV0.le,le_rfl⟩ ⟨hA.le.trans hx.1,hx.2.trans hB.2⟩)
        (fun x _ => (hasDerivAt_id x).hasDerivWithinAt)
        (fun _ _ => rfl)
      rw [hPosTransfer V ⟨(lt_of_not_ge hVn).le,hV.2⟩,one_mul]
      exact (min_le_right _ _).trans (hExterior V ⟨(lt_of_not_ge hVn).le,hV.2.trans hB.2⟩)
  obtain ⟨hLeft,hRight⟩ := transfer a vStar ha hStar hStar0 B hB.1
    _ _ _ (hOld B hB) hTotal
  refine ⟨hLeft,?_⟩
  intro ξ hξ
  have hξTop : uIn < H B := ha.trans (hH0.trans_le (hmono.monotone hB.1))
  have hF (x : ℝ) (hx : x ∈ Icc uIn (H B)) : (uIn,x) ∈ K B :=
    ⟨le_rfl,ha.le,hx.1,hx.2⟩
  have hCentre : H A = uIn := bnc01_common_centre hn hStar0 (ha.le.trans hStar)
  have hChart := (bnc01_common_compact_charts hn hStar0 (hA.trans_le hB.1)).1
  change IsIncrDiffeoOn 4 H (Function.invFunOn H (Icc A B)) (Icc A B) (Icc (H A) (H B)) at hChart
  rw [hCentre] at hChart
  have hTrace : EqOn (fun x => paperChartField H r
      (uIn,Function.invFunOn H (Icc A B) x)) (fun x => r (uIn,x)) (Icc uIn (H B)) :=
    fun x hx => congrArg (fun y => r (uIn,y)) (hChart.rightInvOn hx)
  have hDeriv := GammaCe.trace_hasDerivWithinAt hF
    ((hCommon B hB).2.2.2.1.differentiableOn (by norm_num) _ (hF ξ hξ))
  exact (hDeriv.congr_of_mem hTrace hξ).derivWithin (uniqueDiffOn_Icc hξTop ξ hξ) ▸ hRight ξ hξ

end CriticalCollapse.BnChainA
