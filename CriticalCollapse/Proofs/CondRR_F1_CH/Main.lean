module

public import CriticalCollapse.Proofs.Skel.RR_F1_CH
public import CriticalCollapse.Proofs.Skel.RR_64_B2
public import CriticalCollapse.Proofs.RrChainA.SignedRegionILapseSource
public import CriticalCollapse.Proofs.RrChainB.ChartInheritedRange
public import CriticalCollapse.Proofs.RrChainB.FirstStripConstructedContract
public import CriticalCollapse.Proofs.RrChainC.MatchingCurveClosed
public import CriticalCollapse.Proofs.Trans.H4Commuted
public import CriticalCollapse.Proofs.CondRR_F1_CH.PrescribedSideReads
public import CriticalCollapse.Proofs.CondRR_F1_CH.MatchingFirst
public import CriticalCollapse.Proofs.CondRR_F1_CH.MatchingLapseWeight
public import CriticalCollapse.Proofs.CondRR_F1_CH.MatchingFibre
public import CriticalCollapse.Proofs.CondRR_F1_CH.MatchingRebase
public import CriticalCollapse.Proofs.CondRR_F1_CH.MatchingSeam
public import CriticalCollapse.Proofs.B0ChainB.PaperChart

@[expose] public section

namespace CriticalCollapse.Cond
open Set Elem NCData RrChainA RrChainB RrChainC Rrx294 EpsChainB DoubleNull Prio12 GammaCe

/-- Transfer the B1 and C23 lapse estimates to the matching curve, using the
rebased T2 third-order remainder and continuity up to each side's seam. -/
private theorem matchingSideBounds {n : ℕ} {Λ uIn eps z δ M Wmin B C23 Cnear Cfar Cfinal : ℝ}
    (hn : 4 ≤ n) (hΛ : Λ < 0) (heps : 0 < eps) (hepsCap : eps ≤ 1/16)
    (hIn : -1 < uIn) (hut : uIn < uEps eps) (hB : 0 ≤ B) (hC23 : 0 < C23)
    (hFirstLe : B*M ≤ Cfinal) (hSecondLe : C23*M ≤ Cfinal)
    (hNearLe : Cnear ≤ Cfinal) (hFarLe : Cfar ≤ Cfinal)
    (source : NonCollapsingSolutionData (uEps eps) (epsilonSeam (b0c n) Λ eps) eps Λ)
    (hz : z < firstStripPowerV (b0c n) eps (uEps eps))
    {domain : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hDev : IsDoubleNullSolution 3 Λ domain Ω r φ)
    (hDomain : ∀ y ∈ domain, y.1 ≤ y.2)
    (hID : regionIEps uIn (uEps eps) (b0c n) Λ eps ⊆ domain)
    (hSD : firstStrip (b0c n) Λ uIn eps ⊆ domain)
    (hWeight : ∀ (j : ℝ), 1 ≤ j → j ≤ 2 → ∀ {c eps X W Wcorr : ℝ},
      c^2 = (2*(n:ℝ)-1)/(2*(n:ℝ)) → 0 ≤ eps → eps ≤ 1/16 →
      0 < X → X ≤ 1 →
      let a := (cEps c eps)^2
      let b := 1-a
      let m := 1/(2*b)
      let β := 2-alphaC (cEps c eps)
      W = (curveCoeffEps c Λ eps)^b*X^β →
      0 ≤ Wcorr → Wcorr ≤ 2*W →
      X^(j*(a+1))+Wcorr^(m-j)*X^(-(1/2):ℝ) ≤ M*W^(m-j)*X^(-(1/2):ℝ))
    (hLower : ∀ {c eps X : ℝ},
      c^2 = (2*(n:ℝ)-1)/(2*(n:ℝ)) → 0 ≤ eps → eps ≤ 1/16 →
      δ ≤ X → X ≤ 1 →
      Wmin ≤ (curveCoeffEps c Λ eps)^(1-(cEps c eps)^2)*X^(2-alphaC (cEps c eps)))
    (hFar : ∀ {a m X W Wcorr H L lead : ℝ},
      0 ≤ a → 2 ≤ m → m ≤ (n:ℝ) → 0 < X → X ≤ 1 → Wmin ≤ W →
      (1/2:ℝ)*W ≤ Wcorr → Wcorr ≤ 2*W → |H| ≤ Real.log 2 →
      |L| ≤ C23*(X^(3*a+3)+Wcorr^(m-2)*X^(-(1/2):ℝ)+Wcorr^(m-3)*X^(-(1/2):ℝ)) →
      |lead| ≤ 10*(2*(n:ℝ))^3*X^(-(1/2):ℝ)*W^(m-3) →
      |L-Real.exp (-3*H)*lead| ≤ Cfar*W^(m-2)*X^(-(1/2):ℝ)) :
    let c := b0c n
    let t := uEps eps
    let d := cEps c eps
    let a := d^2
    let b := 1-a
    let m := 1/(2*b)
    let β := 2-alphaC d
    let K := (curveCoeffEps c Λ eps)^b
    let S := firstStrip c Λ uIn eps
    let tEnd := epsilonSeam c Λ eps
    let σ := firstStripPowerV c eps t
    let Vend := firstStripPowerV c eps tEnd
    let H₀ := fun v => eps*(2-eps)*Real.log (2*partialV source.domain source.radius (t,v))
    let H := fun W => if σ < W then H₀ (outgoingPowerInverse m W)
      else H₀ (outgoingPowerInverse m σ)
    let χ := renormalizedV H Vend
    let P := fun p : ℝ × ℝ => (p.1,negativePowerChart b p.2)
    let Fhat := fun q : ℝ × ℝ => (q.1,χ q.2)
    let T := P '' S
    let w := fun q : ℝ × ℝ => (q.1,negativePowerChart b⁻¹ q.2)
    let O := fun y : ℝ × ℝ => Ω (w y)/(b*(-(w y).2)^(b-1))
    let inv := Function.invFunOn χ (Icc z Vend)
    let Lhat := fun y : ℝ × ℝ => Real.log (O (y.1,inv y.2)*Real.exp (-H (inv y.2)))
    let closedSide := fun right : Bool =>
      if right then closure (S ∩ Prod.snd ⁻¹' Ioi t) else closure (S ∩ Prod.snd ⁻¹' Iio t)
    let openSide := fun right : Bool =>
      if right then S ∩ Prod.snd ⁻¹' Ioi t else S ∩ Prod.snd ⁻¹' Iio t
    let uC := fun W : ℝ => -(|W|/K)^(1/β)
    IsDoubleNullSolution 3 Λ T O (r ∘ w) (φ ∘ w) →
    ContDiffOn ℝ 1 H (Icc z Vend) →
    MapsTo Prod.snd T (Icc z Vend) →
    (∀ W ∈ Icc z Vend, |H W| ≤ Real.log 2) →
    (∀ right : Bool, IsDoubleNullSolution 3 Λ (Fhat '' (P '' closedSide right))
      (fun y => O (y.1, inv y.2)*Real.exp (-H (inv y.2)))
      ((r ∘ w) ∘ fun y => (y.1,inv y.2)) ((φ ∘ w) ∘ fun y => (y.1,inv y.2))) →
    (∀ q ∈ T, |partialV (Fhat '' T) Lhat (Fhat q)| +
      |partialV (Fhat '' T) Lhat (Fhat (uC q.2,q.2))| ≤
      B*(|q.1|^(a+1)+|χ q.2|^(m-1)*|uC q.2|^(-(1/2):ℝ))) →
    (∀ (right : Bool) (q) (_ : q ∈ P '' closedSide right),
      let D := Fhat '' (P '' closedSide right)
      |partialV D (partialV D Lhat) (Fhat q)| ≤
        C23*(|q.1|^(2*a+2)+|χ q.2|^(m-2)*|uC q.2|^(-(1/2):ℝ))) →
    (∀ (right : Bool) (q) (_ : q ∈ P '' openSide right),
      let D := Fhat '' (P '' openSide right)
      |((partialV D)^[3] Lhat) (Fhat q)| ≤
        C23*(|q.1|^(3*a+3)+|χ q.2|^(m-2)*|uC q.2|^(-(1/2):ℝ)+
          |χ q.2|^(m-3)*|q.1|^(-(1/2):ℝ))) →
    (∀ s ∈ Icc uIn t, |s| ≤ δ →
      let p := vCurveEps c Λ eps s
      let l := if t < p then t else s
      let Q := fun v : ℝ => -|v|^(1/(2*m))
      let V := Q p
      let J := Icc (Q l) V
      let K := Icc (χ (Q l)) (χ V)
      let f := fun W => Real.log ((2*m*|W|^(2*m-1)*Ω (s,outgoingPowerInverse m W))*Real.exp (-H W))
      let M := fun W => Real.log (1+|W|^m*|s|^(-(1/2):ℝ))
      Q l < V ∧ V ≤ Vend ∧ Vend < 0 ∧
      (∀ W ∈ J, (s,outgoingPowerInverse m W) ∈ regionIEps uIn t c Λ eps) ∧
      |iteratedDerivWithin 3 (f ∘ Function.invFunOn χ J) K (χ V) -
        Real.exp (-3*H V)*(4*d^2*iteratedDerivWithin 3 M (Iio 0) V)| ≤
        Cnear*|V|^(m-2)*|s|^(-(1/2):ℝ)) →
    ∀ right : Bool,
      let Sside := closedSide right
      let Tside := P '' Sside
      let Dside := Fhat '' Tside
      ∀ s ∈ Icc uIn t,
        let q := P (s,vCurveEps c Λ eps s)
        q ∈ Tside →
        let p := Fhat q
        let V := |q.2|
        let X := |s|
        let M := fun W : ℝ => Real.log (1+|W|^m*X^(-(1/2):ℝ))
        let lead := 4*d^2*iteratedDerivWithin 3 M (Iio 0) q.2
        |partialV Dside Lhat p| ≤ Cfinal*V^(m-1)*X^(-(1/2):ℝ) ∧
        |partialV Dside (partialV Dside Lhat) p| ≤ Cfinal*V^(m-2)*X^(-(1/2):ℝ) ∧
        |((partialV Dside)^[3] Lhat) p-Real.exp (-3*H q.2)*lead| ≤
          Cfinal*V^(m-2)*X^(-(1/2):ℝ) := by
  intro c t d a b m β K S tEnd σ Vend H₀ H χ P Fhat T w O inv Lhat closedSide openSide uC
    hPower hH hMap hSmall hSideSoln hFirst hSecond hThird hNear
    right Sside Tside Dside s hs q hq p V X Mmodel lead
  obtain ⟨hc₀, hc₁⟩ := rrP_sourceParameterBounds hn (b0c_sq_eq n hn)
  have hShift := rrP_parameterShifts hc₀ hc₁ heps.le hepsCap
  have ht := uEps_neg heps
  have ha₀ : 3/4 ≤ a := hShift.2.2.2.1.le
  have ha₁ : a < 1 := hShift.2.2.2.2.1.trans_lt hc₁
  have hd : d ≠ 0 := sq_pos_iff.mp ((by norm_num : (0:ℝ) < 3/4).trans_le ha₀)
  have hEnd₀ : tEnd < 0 := vCurveEps_neg c Λ eps t hΛ hd ht
  have hβ : 0 < β := by
    change 0 < 2-a*(a+1)
    nlinarith only [mul_pos (sub_pos.mpr ha₁) (show 0 < a+2 by positivity)]
  have hK : 0 < K := (firstStripPower_coefficient_uniform hΛ ha₀ ha₁).1
  have hShape : T = {y : ℝ × ℝ | uIn ≤ y.1 ∧ y.1 ≤ t ∧
      -(K*|y.1|^β) ≤ y.2 ∧ y.2 ≤ -(K*|t|^β)} :=
    firstStripPower_eq_realFirstStrip hΛ hd ha₁ ht
  have hvc : Continuous (fun x : ℝ => -(K*|x|^β)) :=
    (continuous_const.mul (continuous_abs.rpow_const (fun _ => Or.inr hβ.le))).neg
  have hClosed : IsClosed T := by
    rw [hShape]
    exact (isClosed_le continuous_const continuous_fst).inter
      ((isClosed_le continuous_fst continuous_const).inter
        ((isClosed_le (hvc.comp continuous_fst) continuous_snd).inter
          (isClosed_le continuous_snd continuous_const)))
  have hβ₁ : β ≤ 1 := by
    change 2-a*(a+1) ≤ 1
    nlinarith only [ha₀, sq_nonneg (a-3/4)]
  have hCalc := realFirstStrip_calculus hut ht hK hβ hβ₁
  have hConv : Convex ℝ T := by rw [hShape]; exact hCalc.1
  have hDense : T ⊆ closure (interior T) := by rw [hShape]; exact hCalc.2.2.2
  have hSetSide : Sside = closure (S ∩ Prod.snd ⁻¹' (if right then Ioi t else Iio t)) := by
    cases right <;> rfl
  have hSideSol := rrF1Ch_solutionOnClosedPowerSide (sub_pos.mpr ha₁) hEnd₀ ht
    (fun _ hy => hy.2) right hClosed hConv hDense hPower
  have hImage : Tside = closure (T ∩ Prod.snd ⁻¹'
      (if right then Ioi (negativePowerChart b t) else Iio (negativePowerChart b t))) := by
    change P '' Sside = _
    rw [hSetSide]
    exact hSideSol.1
  have hSub : Tside ⊆ T := hImage.symm ▸ closure_minimal inter_subset_left hClosed
  have hVend : Vend < 0 := neg_lt_zero.mpr (Real.rpow_pos_of_pos (abs_pos.mpr hEnd₀.ne) _)
  have hσVend : σ < Vend := by
    change firstStripPowerV c eps t < firstStripPowerV c eps tEnd
    unfold firstStripPowerV
    apply neg_lt_neg
    rw [abs_of_neg ht, abs_of_neg hEnd₀]
    exact Real.rpow_lt_rpow (neg_nonneg.mpr hEnd₀.le) (neg_lt_neg source.hab)
      (by change 0 < 1/(2*m); dsimp [m]; positivity)
  let curve := fun x : ℝ => -(K*|x|^β)
  let qCurve := fun x : ℝ => P (x,vCurveEps c Λ eps x)
  let Vcurve := fun x => (qCurve x).2
  let pCurve := fun x => Fhat (qCurve x)
  let Uside := Icc uIn t ∩ qCurve ⁻¹' Tside
  let Oside := if right then Ioi σ else Iio σ
  let Aside := Icc uIn t ∩ Vcurve ⁻¹' Oside
  have hVcurve (x : ℝ) : Vcurve x = curve x := firstStripPower_matchingCurve hΛ hd x
  have hQcurve (x : ℝ) : qCurve x = (x,curve x) := Prod.ext rfl (hVcurve x)
  have hVCont : Continuous Vcurve := by rw [funext hVcurve]; exact hvc
  have hσPower : σ = negativePowerChart b t := by
    change -|t|^(1/(2*m)) = -(-t)^b
    rw [firstStripPower_exponent ha₁, abs_of_neg ht]
  have hVendPower : Vend = negativePowerChart b tEnd := by
    change -|tEnd|^(1/(2*m)) = -(-tEnd)^b
    rw [firstStripPower_exponent ha₁, abs_of_neg hEnd₀]
  have hCurveEnd : curve t = Vend := by
    rw [hVendPower]
    exact (firstStripPower_matchingCurve hΛ hd t).symm
  have hShape' : T = {y : ℝ × ℝ | y.1 ∈ Icc uIn t ∧ curve y.1 ≤ y.2 ∧ y.2 ≤ Vend} := by
    rw [hShape, ← hCurveEnd]
    ext y
    exact ⟨fun hy => ⟨⟨hy.1,hy.2.1⟩,hy.2.2⟩, fun hy => ⟨hy.1.1,hy.1.2,hy.2⟩⟩
  have hMonoCurve : StrictMonoOn curve (Icc uIn t) := by
    intro x hx y hy hxy
    dsimp only [curve]
    rw [abs_of_neg (hx.2.trans_lt ht),abs_of_neg (hy.2.trans_lt ht)]
    exact neg_lt_neg (mul_lt_mul_of_pos_left
      (Real.rpow_lt_rpow (neg_nonneg.mpr (hy.2.trans_lt ht).le) (neg_lt_neg hxy) hβ) hK)
  have hImage' : Tside = closure (T ∩ Prod.snd ⁻¹' Oside) := by rw [hImage, ← hσPower]
  have hDenseTime : Aside ⊆ Uside ∧ Uside ⊆ closure Aside := by
    simpa only [Uside, Aside, hImage',funext hVcurve,funext hQcurve, Oside] using
      rrF1Ch_matchingTimeInClosure hShape' hMonoCurve hut.le hCurveEnd hσVend right
  have hSolSide : IsDoubleNullSolution 3 Λ Dside (fun y => O (y.1, inv y.2) *
        Real.exp (-H (inv y.2))) ((r ∘ w) ∘ fun y => (y.1,inv y.2))
        ((φ ∘ w) ∘ fun y => (y.1,inv y.2)) := by
    exact hSideSoln right
  have hLogSide : ContDiffOn ℝ (3:ℕ) Lhat Dside :=
    hSolSide.2.2.1.log fun y hy => (hSolSide.2.2.2.2.2.1 y hy).ne'
  have hLabelMap : MapsTo Vcurve Uside (Icc z Vend) :=
    fun _ hx => hMap (hSub hx.2)
  have hCoordBound : ∀ x ∈ Uside, x < 0 ∧ Vcurve x < 0 :=
    fun x hx => ⟨hx.1.2.trans_lt ht, (hLabelMap hx).2.trans_lt hVend⟩
  -- Establish the three estimates on the strict side before taking the
  -- trace in the corrected solution on the corresponding closed side.
  have hOnOpen : ∀ x ∈ Aside,
    let p := pCurve x
    let V := |Vcurve x|
    let X := |x|
    let lead := 4*d^2*iteratedDerivWithin 3
      (fun W => Real.log (1+|W|^m*X^(-(1/2):ℝ))) (Iio 0) (Vcurve x)
    |partialV Dside Lhat p| ≤ Cfinal*V^(m-1)*X^(-(1/2):ℝ) ∧
    |partialV Dside (partialV Dside Lhat) p| ≤ Cfinal*V^(m-2)*X^(-(1/2):ℝ) ∧
    |((partialV Dside)^[3] Lhat) p-Real.exp (-3*H (Vcurve x))*lead| ≤
      Cfinal*V^(m-2)*X^(-(1/2):ℝ) := by
    intro s hsOpen p V X lead
    let q := qCurve s
    have hs : s ∈ Icc uIn t := hsOpen.1
    have hSide : q.2 ∈ Oside := hsOpen.2
    have hq : q ∈ Tside := (hDenseTime.1 hsOpen).2
    have hs₀ := hs.2.trans_lt ht
    have hs₁ : |s| ≤ 1 := by rw [abs_of_neg hs₀]; linarith only [hs.1,hIn]
    have hCurve : q.2 = -(K*|s|^β) := firstStripPower_matchingCurve hΛ hd s
    have hInvCurve : -(|q.2|/K)^(1/β) = s :=
      strip2B_realFirstStripMatchingTime hK hβ hs₀ hCurve.symm
    have hQ := hSub hq
    have hMapQ : q.2 ∈ Icc z Vend := hMap hQ
    have hDistort : |χ q.2| ≤ 2*|q.2| :=
      (rrF1ChDef_comparability hVend.le hMapQ hH.continuousOn (fun y hy => hSmall y hy)).2
    have hW : |q.2| = K*|s|^β := by
      rw [hCurve,abs_neg,abs_of_nonneg (by positivity)]
    have hFirstOnSide : partialV Dside Lhat p = partialV (Fhat '' T) Lhat p := by
      exact rrF1Ch_firstLapseSideDerivative (hz.trans hσVend) hH hPower hMap hSub hSolSide.2.1 hq
    have hFirstBulk := hFirst q hQ
    have hSecondBulk := hSecond right q hq
    have hCq : (- (|q.2|/K)^(1/β),q.2) = q := Prod.ext hInvCurve rfl
    dsimp only [uC] at hFirstBulk hSecondBulk
    rw [hCq,hInvCurve] at hFirstBulk
    rw [hInvCurve] at hSecondBulk
    have hWeight₁ := hWeight 1 le_rfl (by norm_num) (b0c_sq_eq n hn) heps.le hepsCap
      (abs_pos.mpr hs₀.ne) hs₁ hW (abs_nonneg _) hDistort
    have hWeight₂ := hWeight 2 (by norm_num) le_rfl (b0c_sq_eq n hn) heps.le hepsCap
      (abs_pos.mpr hs₀.ne) hs₁ hW (abs_nonneg _) hDistort
    simp only [one_mul, mul_add, mul_one] at hWeight₁ hWeight₂
    have hFirstRow : |partialV Dside Lhat p| ≤
        (B*M)*V^(m-1)*X^(-(1/2):ℝ) := by
      rw [hFirstOnSide]
      exact (le_add_of_nonneg_right (abs_nonneg _)).trans
        (hFirstBulk.trans ((mul_le_mul_of_nonneg_left hWeight₁ hB).trans_eq (by ring)))
    have hSecondRow : |partialV Dside (partialV Dside Lhat) p| ≤
        (C23*M)*V^(m-2)*X^(-(1/2):ℝ) := by
      exact hSecondBulk.trans ((mul_le_mul_of_nonneg_left hWeight₂ hC23.le).trans_eq (by ring))
    -- Near zero, retain the leading term using the landed T2 estimate
    -- transported from the Region I fibre.
    have hThirdNear (hsSmall : |s| ≤ δ)
        (hStrict : (right = false ∧ q.2 ≤ σ) ∨ (right = true ∧ σ < q.2)) :
        |((partialV Dside)^[3] Lhat) p-Real.exp (-3*H q.2)*lead| ≤
          Cnear*V^(m-2)*X^(-(1/2):ℝ) := by
      let Q := fun v : ℝ => -|v|^(1/(2*m))
      let l := if t < vCurveEps c Λ eps s then t else s
      have hb : 0 < b := sub_pos.mpr ha₁
      have hCapNeg : vCurveEps c Λ eps s < 0 := vCurveEps_neg c Λ eps s hΛ hd hs₀
      have hExp : 1/(2*m) = b := firstStripPower_exponent ha₁
      have hPowerEq (v : ℝ) (hv : v < 0) : Q v = negativePowerChart b v := by
        dsimp only [Q,negativePowerChart]
        rw [hExp, abs_of_neg hv]
      have hQq : Q (vCurveEps c Λ eps s) = q.2 := hPowerEq _ hCapNeg
      have hσeq : σ = negativePowerChart b t := hPowerEq t ht
      have hJnear := hNear s hs hsSmall
      dsimp only at hJnear
      have hRaw := hJnear.2.2.2.2
      have hQl : Q l < q.2 := by rw [← hQq]; exact hJnear.1
      have hIMap : ∀ W ∈ Icc (Q l) q.2, (s,outgoingPowerInverse m W) ∈ regionIEps uIn t c Λ eps := by
        rw [← hQq]
        exact hJnear.2.2.2.1
      have hqNeg : q.2 < 0 := by
        rw [hCurve]
        exact neg_lt_zero.mpr (mul_pos hK (Real.rpow_pos_of_pos (abs_pos.mpr hs₀.ne) _))
      have hJPos : 0 < m := div_pos one_pos (mul_pos (by norm_num) hb)
      have hSolB : IsDoubleNullSolution 3 Λ Tside O (r ∘ w) (φ ∘ w) := by
        change IsDoubleNullSolution 3 Λ (P '' Sside) _ _ _
        rw [hSetSide]
        exact hSideSol.2
      have hBQ : Tside ⊆ P '' (domain ∩ Prod.snd ⁻¹' Iio 0) := by
        apply hSub.trans
        exact image_mono fun y hy => ⟨hSD hy,hy.2.trans_lt hEnd₀⟩
      have hMapB : MapsTo Prod.snd Tside (Icc z Vend) := hMap.mono_left hSub
      have hHLeft (W : ℝ) (hW : W ≤ σ) : H W = H σ := by
        dsimp only [H]
        rw [ite_eq_right (not_lt_of_ge hW), ite_eq_right (lt_irrefl _)]
      have hHRight : ContDiffOn ℝ (3 : ℕ) H (Icc σ Vend) :=
        (rrF1T2_matchingConePowerAnomaly source hEnd₀ hJPos).1
      have hSameSide : (q.2 ≤ σ ∧ MapsTo Prod.snd Tside (Iic σ)) ∨
          (σ ≤ Q l ∧ MapsTo Prod.snd Tside (Ici σ)) := by
        rcases hStrict with ⟨hr, hv⟩ | ⟨hr,hv⟩
        · left
          refine ⟨hv, ?_⟩
          rw [hImage, ← hσeq, hr]
          exact closure_minimal (fun _ hy => hy.2.le) (isClosed_Iic.preimage continuous_snd)
        · right
          have hlt : t < vCurveEps c Λ eps s :=
            ((negativePowerChart_diffeomorphism hb 1).strictMonoOn.lt_iff_lt ht hCapNeg).mp
              (by rw [← hσeq]; exact hv)
          refine ⟨?_, ?_⟩
          · rw [show l = t from ite_eq_left hlt]
            exact le_rfl
          · rw [hImage, ← hσeq, hr]
            exact closure_minimal (fun _ hy => hy.2.le) (isClosed_Ici.preimage continuous_snd)
      have hJet := rrF1Ch_correctedJetOnClippedFibre hb hz hσVend hDev hSolB.2.1
        hHLeft hHRight hMapB hQl hMapQ.2 hqNeg hq hSameSide hBQ
        (fun W hW => hID (hIMap W hW))
      let fNear := fun W : ℝ => Real.log
        ((2*m*|W|^(2*m-1)*Ω (s,outgoingPowerInverse m W))*Real.exp (-H W))
      let Vq := Q (vCurveEps c Λ eps s)
      let M := fun W : ℝ => Real.log (1+|W|^m*|s|^(-(1/2):ℝ))
      change |iteratedDerivWithin 3 (fNear ∘ Function.invFunOn χ (Icc (Q l) Vq))
        (Icc (χ (Q l)) (χ Vq)) (χ Vq) -
        Real.exp (-3*H Vq)*(4*d^2*iteratedDerivWithin 3 M (Iio 0) Vq)| ≤
        Cnear*|Vq|^(m-2)*|s|^(-(1/2):ℝ) at hRaw
      have hVq : Vq = q.2 := hQq
      rw [hVq] at hRaw
      change iteratedDerivWithin 3 (fNear ∘ Function.invFunOn χ (Icc (Q l) q.2))
        (Icc (χ (Q l)) (χ q.2)) (χ q.2) = ((partialV Dside)^[3] Lhat) p at hJet
      rw [← hJet]
      exact hRaw
    -- A positive lower bound on the label makes the open C23 estimate
    -- and the leading-term bound sufficient for the same remainder weight.
    have hThirdFar (hsLarge : δ ≤ |s|)
        (hsSide : q.2 ∈ (if right then Ioi σ else Iio σ)) :
        |((partialV Dside)^[3] Lhat) p-Real.exp (-3*H q.2)*lead| ≤
          Cfar*V^(m-2)*X^(-(1/2):ℝ) := by
      have hb : 0 < b := sub_pos.mpr ha₁
      have hα : 0 ≤ a := sq_nonneg d
      have hDenom : 0 < 2*b := mul_pos (by norm_num) hb
      have hm : 2 ≤ m := (le_div_iff₀ hDenom).mpr (by
        change 2*(2*(1-a)) ≤ 1
        linarith only [ha₀])
      have hmN : m ≤ n := by
        have hnPos : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
        have hBase : (n:ℝ)*(2*(1-c^2)) = 1 := by
          rw [show c^2 = 1 - 1/(2*(n:ℝ)) from b0Par_c_sq n hn]
          field_simp [hnPos.ne']
          ring
        have hdc : a ≤ c^2 := hShift.2.2.2.2.1
        have hB : 2*(1-c^2) ≤ 2*b := by
          change 2*(1-c^2) ≤ 2*(1-a)
          linarith only [hdc]
        exact (div_le_iff₀ hDenom).mpr
          (hBase.symm.trans_le (mul_le_mul_of_nonneg_left hB hnPos.le))
      let cap := vCurveEps c Λ eps s
      have hcNeg : cap < 0 := vCurveEps_neg c Λ eps s hΛ hd hs₀
      let Bopen := T ∩ Prod.snd ⁻¹' Oside
      let Dopen := Fhat '' Bopen
      let Sopen := openSide right
      have hImgOpen : P '' Sopen = Bopen := by
        have h := rrF1Ch_strictPowerSide (S := S) hb ht (fun y hy => hy.2.trans_lt hEnd₀) right
        change P '' (S ∩ Prod.snd ⁻¹' (if right then Ioi t else Iio t)) =
          T ∩ Prod.snd ⁻¹' (if right then Ioi (negativePowerChart b t) else Iio (negativePowerChart b t)) at h
        rw [← hσPower] at h
        cases right <;> exact h
      have hDsideShape : Dside = Fhat '' closure Bopen := by
        change Fhat '' Tside = _
        rw [hImage']
      have hχ := rrF1ChDef_diffeomorphism (hz.trans hσVend) 1 hH
      have hqOpen : q ∈ Bopen := ⟨hQ,hsSide⟩
      have hpOpen : p ∈ Dopen := mem_image_of_mem Fhat hqOpen
      have hJet : ((partialV Dopen)^[3] Lhat) p = ((partialV Dside)^[3] Lhat) p := by
        have hD : UniqueDiffOn ℝ (Fhat '' closure Bopen) := hDsideShape ▸ hSolSide.2.1
        have hL : ContDiffOn ℝ (3:ℕ) Lhat (Fhat '' closure Bopen) := hDsideShape ▸ hLogSide
        have Hjet := rrF1Ch_openSideJet (L := Lhat) (σ := σ) hClosed hχ.strictMonoOn ⟨hz.le,hσVend.le⟩
          hMap right hD hL 3 le_rfl hpOpen
        rw [hDsideShape]
        exact Hjet
      have hRaw := hThird right q (hImgOpen.symm ▸ hqOpen)
      dsimp only [uC] at hRaw
      change |((partialV (Fhat '' (P '' Sopen)))^[3] Lhat) p| ≤ _ at hRaw
      rw [hImgOpen, hInvCurve, hJet] at hRaw
      have hpS : (s,cap) ∈ S := by
        refine ⟨⟨hs.1, hs.2, le_rfl, hcNeg.le⟩,?_⟩
        exact (rr64bW_curveStrictMono hΛ hd).monotoneOn hs₀.le ht.le hs.2
      have hsc : s ≤ cap := hDomain _ (hSD hpS)
      have hd₁ : |d| ≤ 1 := (sq_le_sq₀ (abs_nonneg d) zero_le_one).mp (by
        rw [sq_abs,one_pow]; exact ha₁.le)
      have hGarf := rrF1Ch_matchingLead_bound hsc hcNeg hd₁ (one_le_two.trans hm) hmN
      dsimp only at hGarf
      have hqLabel : -|cap|^(1/(2*m)) = q.2 := by
        change -|cap|^(1/(2*m)) = -(-cap)^b
        rw [firstStripPower_exponent ha₁,abs_of_neg hcNeg]
      rw [hqLabel] at hGarf
      have hWlower : Wmin ≤ |q.2| := by
        rw [hW]
        exact hLower (b0c_sq_eq n hn) heps.le hepsCap hsLarge hs₁
      have hLo := (rrF1ChDef_comparability hVend.le hMapQ hH.continuousOn (fun y hy => hSmall y hy)).1
      exact hFar hα hm hmN (abs_pos.mpr hs₀.ne) hs₁ hWlower hLo hDistort (hSmall q.2 hMapQ)
        hRaw hGarf
    have hNearOrFar : |((partialV Dside)^[3] Lhat) p-Real.exp (-3*H q.2)*lead| ≤
          Cfinal*V^(m-2)*X^(-(1/2):ℝ) := by
      by_cases hsSmall : |s| ≤ δ
      · have hStrict : (right = false ∧ q.2 ≤ σ) ∨ (right = true ∧ σ < q.2) := by
          cases right
          · exact Or.inl ⟨rfl, le_of_lt (show q.2 < σ from hSide)⟩
          · exact Or.inr ⟨rfl, hSide⟩
        exact (hThirdNear hsSmall hStrict).trans
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hNearLe (by positivity)) (by positivity))
      · exact (hThirdFar (le_of_lt (lt_of_not_ge hsSmall)) hSide).trans
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hFarLe (by positivity)) (by positivity))
    exact ⟨hFirstRow.trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hFirstLe (by positivity)) (by positivity)),
      hSecondRow.trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hSecondLe (by positivity)) (by positivity)),
      hNearOrFar⟩
  have hsU : s ∈ Uside := ⟨hs,hq⟩
  have hMaps : MapsTo pCurve Uside Dside := fun _ hy => mem_image_of_mem Fhat hy.2
  have hχC : ContinuousOn χ (Icc z Vend) :=
    (rrF1ChDef_diffeomorphism (hz.trans hσVend) 1 hH).contDiffOn.continuousOn
  have hpC : ContinuousOn pCurve Uside :=
    continuousOn_id.prodMk (hχC.comp hVCont.continuousOn hLabelMap)
  have hHC : ContinuousOn (H ∘ Vcurve) Uside :=
    hH.continuousOn.comp hVCont.continuousOn hLabelMap
  exact rrF1Ch_matchingBounds_of_closure (C := Cfinal) (d := d) (m := m) hsU hDenseTime.1 (hDenseTime.2 hsU)
    hSolSide.2.1 hLogSide hMaps hpC hCoordBound hVCont.continuousOn hHC hOnOpen

/-- Assemble RR-F1-CH on the audited common range with a C23 coefficient
uniform in `eta`. -/
theorem RR_F1_CH_of_skel (h_RR_64_B2 : Skel.RR_64_B2) : Skel.RR_F1_CH := by
  intro n Λ hn hΛ
  refine Exists.elim (h_RR_64_B2 n Λ hn hΛ) ?_
  intro C23 hC23Spec
  have hC23 := hC23Spec.1
  have hBulk := hC23Spec.2
  let hFixed := rr64B1_constructedSourceContract hn hΛ 0 le_rfl
  refine Exists.elim (rrF1Ch_matchingLapseWeight hn hΛ) ?_
  intro M hMSpec
  have hWeight := hMSpec.2
  refine Exists.elim (rrF1Ch_rebasedThirdFibreBound hn hΛ) ?_
  intro δ hδSpec
  refine Exists.elim hδSpec.2 ?_
  intro Cnear hCNearSpec
  refine Exists.elim (rrF1Ch_matchingPowerLower hn hΛ hδSpec.1) ?_
  intro Wmin hWSpec
  refine Exists.elim (rrF1Ch_thirdRemainderAway hWSpec.1
    (show (2:ℝ) ≤ n by exact_mod_cast (show 2 ≤ n by omega)) hC23) ?_
  intro Cfar hCFarSpec
  have hEContract := hFixed.choose_spec.2.choose_spec.2
  have he16 := hEContract.1
  refine Exists.elim hEContract.2 ?_
  intro Cγ hCγSpec
  have hCγ := hCγSpec.1
  refine Exists.elim hCγSpec.2 ?_
  intro Cd hCdSpec
  have hCd := hCdSpec.1
  refine Exists.elim hCdSpec.2 ?_
  intro Cr hCrSpec
  have hCr := hCrSpec.1
  refine Exists.elim hCrSpec.2 ?_
  intro Cu hCuSpec
  have hCu := hCuSpec.1
  refine Exists.elim hCuSpec.2 ?_
  intro lo hloSpec
  have hlo := hloSpec.1
  refine Exists.elim hloSpec.2 ?_
  intro hi hhiSpec
  have hhi := hhiSpec.1
  refine Exists.elim hhiSpec.2 ?_
  intro C hCSpec
  have hC := hCSpec.1
  refine Exists.elim hCSpec.2 ?_
  intro B hBSpec
  have hB := hBSpec.1
  refine Exists.elim hBSpec.2 ?_
  intro J₀ hJ₀Spec
  have hJ₀ := hJ₀Spec.1
  have hDev := hJ₀Spec.2
  let Cfirst := 2*B*(2:ℝ)^(n:ℝ)*M
  let Csecond := C23*M
  let Cfinal := max C23 (max Cfirst (max Csecond (max Cnear Cfar)))
  have hC23Le : C23 ≤ Cfinal := le_max_left _ _
  have hFirstLe : Cfirst ≤ Cfinal := (le_max_left _ _).trans (le_max_right _ _)
  have hSecondLe : Csecond ≤ Cfinal :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hNearLe : Cnear ≤ Cfinal := (le_max_left _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hFarLe : Cfar ≤ Cfinal := (le_max_right _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  refine ⟨Cfinal, hC23.trans_le hC23Le, ?_⟩
  intro eta hEta L1 params cut hRR64B1 U1 e1 hSIDES hSIDESeta US eS U2 e2 U e
  refine ⟨Cγ, hCγ, Cd, hCd, Cr, hCr, Cu, hCu, lo, hlo, hi, hhi, C, hC, B, hB, J₀, hJ₀, ?_⟩
  intro uIn huIn V₀ hV₀ Ωb rb φb hBackground hCenter eps hEps c t d a b m β K S I X P₀ a₀
  have huB2 : uIn ∈ Ico (-U2) 0 :=
    ⟨(neg_le_neg (show U ≤ U2 from min_le_right _ _)).trans huIn.1, huIn.2⟩
  have heB2 : eps ∈ Ioo (0 : ℝ) (min e2 (eps1 uIn)) :=
    ⟨hEps.1, hEps.2.trans_le (min_le_min (show e ≤ e2 from min_le_right _ _) le_rfl)⟩
  have huB1 : uIn ∈ Ico (-hFixed.choose) 0 :=
    ⟨(neg_le_neg (show U2 ≤ U1 from min_le_left _ _)).trans huB2.1, huB2.2⟩
  have heB1 : eps ∈ Ioo (0 : ℝ) (min hFixed.choose_spec.2.choose (eps1 uIn)) := by
    have he21 : e2 ≤ e1 := (min_le_left _ _).trans (min_le_left _ _)
    exact ⟨heB2.1, heB2.2.trans_le (min_le_min he21 le_rfl)⟩
  refine Exists.elim (hDev uIn huB1 V₀ hV₀ Ωb rb φb hBackground hCenter eps heB1)
    fun η' hXL => Exists.elim hXL fun XL hΩm => Exists.elim hΩm fun Ωm hrm =>
      Exists.elim hrm fun rm hφm => Exists.elim hφm fun φm hMixedDev =>
        Exists.elim hMixedDev.2 fun dev hDevelopmentSpec => ?_
  have hMixed := hMixedDev.1
  have hMax := hDevelopmentSpec.1
  have hDevelopment := hDevelopmentSpec.2
  have hI := hDevelopment.1
  have hID := hDevelopment.2.1
  have hCI := hDevelopment.2.2.1
  have hData := hDevelopment.2.2.2.1
  have hCover := hDevelopment.2.2.2.2.1
  have hSD := hDevelopment.2.2.2.2.2.1
  have hStrip := hDevelopment.2.2.2.2.2.2.1
  have hPower := hDevelopment.2.2.2.2.2.2.2.1
  have hRows := hDevelopment.2.2.2.2.2.2.2.2.1
  have hRad := hDevelopment.2.2.2.2.2.2.2.2.2.1
  have hMetric := hDevelopment.2.2.2.2.2.2.2.2.2.2.1
  have hPoint := hDevelopment.2.2.2.2.2.2.2.2.2.2.2.1
  refine Exists.elim hDevelopment.2.2.2.2.2.2.2.2.2.2.2.2 fun source hzSpec =>
    Exists.elim hzSpec fun z hCorrectedSpec => ?_
  have hz := hCorrectedSpec.1
  have hCorrected := hCorrectedSpec.2
  have hDom := hCorrected.1
  have hDomEps := hCorrected.2.1
  have hΩEq := hCorrected.2.2.1
  have hrEq := hCorrected.2.2.2.1
  have hφEq := hCorrected.2.2.2.2.1
  have hH := hCorrected.2.2.2.2.2.1
  have hMap := hCorrected.2.2.2.2.2.2.1
  have hThat := hCorrected.2.2.2.2.2.2.2.1
  have hEnd := hCorrected.2.2.2.2.2.2.2.2.1
  have hSmall := hCorrected.2.2.2.2.2.2.2.2.2.1
  have hFirst := hCorrected.2.2.2.2.2.2.2.2.2.2
  have hUnique : UniqueDiffOn ℝ (I ∪ S) := by
    rintro p (hp | hp)
    · exact (hI p hp).mono subset_union_left
    · exact (hStrip.2.1 p hp).mono subset_union_right
  have hUnion := Model2.isDoubleNullSolution_mono dev.solution (union_subset hID hSD) hUnique
  have hC23Rows := hBulk eta hEta uIn huB2 V₀ hV₀ Ωb rb φb hBackground hCenter eps heB2
    dev.lapse dev.radius dev.scalar
    (Trans.isDoubleNullSolution_of_le hUnion (by decide) (by decide))
    hCI hData source z hz hDom hDomEps hΩEq hrEq hφEq hH hMap
  refine ⟨η', XL, Ωm, rm, φm, hMixed, dev, hMax, hI, hID, hCI, hData, hCover, hSD,
    hStrip, hPower, hRows, hRad, hMetric, hPoint, source, z, hz, hDom, hDomEps,
    hΩEq, hrEq, hφEq, hH, hMap, hThat, hEnd, hSmall, hFirst, ?_⟩
  have hepsCap : eps ≤ 1/16 :=
    (heB1.2.le.trans (min_le_left _ _)).trans he16
  have hEps1 : eps < eps1 uIn := hEps.2.trans_le (min_le_right _ _)
  have hAbs := abs_pos.mpr huIn.2.ne
  have hLog : 0 < Real.logb 2 (1/|uIn|) := one_div_pos.mp (hEps.1.trans hEps1)
  have hUabs := (Real.logb_pos_iff (by norm_num) (one_div_pos.mpr hAbs)).mp hLog
  have hIn : -1 < uIn := by
    rw [lt_div_iff₀ hAbs, one_mul, abs_of_neg huIn.2] at hUabs
    linarith only [hUabs]
  have hut := ((bn01_between_iff huIn.2 hIn hEps.1).mpr hEps1).1
  obtain ⟨hc₀, hc₁⟩ := rrP_sourceParameterBounds hn (b0c_sq_eq n hn)
  have hShift := rrP_parameterShifts hc₀ hc₁ hEps.1.le hepsCap
  have hSideRows := rrF1Ch_prescribedSideReads (c := c) hΛ hEps.1 hut
    hShift.2.2.2.1.le (hShift.2.2.2.2.1.trans_lt hc₁) source hz hPower hH hMap
  refine ⟨?_, ?_, ?_, hC23Rows.2.2.2, ?_, ?_⟩
  · intro q hq
    obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩ := hC23Rows.1 q hq
    exact ⟨h₁.trans (mul_le_mul_of_nonneg_right hC23Le (by positivity)),
      h₂.trans (mul_le_mul_of_nonneg_right hC23Le (by positivity)),
      h₃.trans (mul_le_mul_of_nonneg_right hC23Le (by positivity)),
      h₄.trans (mul_le_mul_of_nonneg_right hC23Le (by positivity)),
      h₅.trans (mul_le_mul_of_nonneg_right hC23Le (by positivity)),
      h₆.trans (mul_le_mul_of_nonneg_right hC23Le (by positivity)),
      h₇.trans (mul_le_mul_of_nonneg_right hC23Le (by positivity))⟩
  · intro right _ _ _ _ q hq
    obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := hC23Rows.2.1 right q hq
    exact ⟨h₁.trans (mul_le_mul_of_nonneg_right hC23Le (by positivity)),
      h₂.trans (mul_le_mul_of_nonneg_right hC23Le (by positivity)),
      h₃.trans (mul_le_mul_of_nonneg_right hC23Le (by positivity)),h₄,h₅⟩
  · intro right _ _ _ _ q hq
    obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁⟩ := hC23Rows.2.2.1 right q hq
    exact ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,
      h₈.trans (mul_le_mul_of_nonneg_right hC23Le (by positivity)),
      h₉.trans (mul_le_mul_of_nonneg_right hC23Le (by positivity)),h₁₀,h₁₁⟩
  · intro right
    cases right
    · exact hSideRows false
    · exact hSideRows true
  ·
    have hSolI := Model2.isDoubleNullSolution_mono dev.solution hID hI
    have hBg := (B0ChainB.paperChart_solutionAndPartialV hn huIn.2 hV₀ hBackground).1
    exact matchingSideBounds (B := 2*B*(2:ℝ)^(n:ℝ)) (M := M)
      hn hΛ hEps.1 hepsCap hIn hut (by positivity) hC23 hFirstLe hSecondLe hNearLe hFarLe
      source hz dev.solution (fun _ hy => (dev.sub hy).2.2.1) hID hSD hWeight hWSpec.2 hCFarSpec.2 hPower hH hMap
      (fun W hW => (hSmall W hW).1)
      (fun right => by
        cases right
        · exact (hSideRows false).1
        · exact (hSideRows true).1)
      (fun q hq => (hFirst q hq).2.2.2.2.2.2.2.2.2.2.2.2.1)
      (fun right q hq => (hC23Rows.2.1 right q hq).1)
      (fun right q hq => (hC23Rows.2.2.1 right q hq).2.2.2.2.2.2.2.1)
      (hCNearSpec.2 hut hEps.1 hepsCap hBg hCenter hSolI hCI hData source hDomEps hrEq)

end CriticalCollapse.Cond
