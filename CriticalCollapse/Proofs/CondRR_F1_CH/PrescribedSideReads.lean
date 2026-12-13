module

public import CriticalCollapse.Proofs.CondRR_F1_CH.ClosedSideReads
public import CriticalCollapse.Proofs.EpsChainB.RealFirstStripGeometry
public import CriticalCollapse.Proofs.EpsChainB.RealFirstStripHorizontal
public import CriticalCollapse.Proofs.EpsChainB.RealFirstStripSource
public import CriticalCollapse.Proofs.Prio12.FirstStripEnergyIdentities
public import CriticalCollapse.Proofs.RrChainC.MatchingConePowerAnomaly

@[expose] public section

namespace CriticalCollapse.Cond

open Set Elem NCData Rrx294 RrChainA RrChainB RrChainC EpsChainB GammaCe Gt36 Prio12

/-- The corrected equations, anomaly transport and Bondi identities
on the prescribed first strip of RR-F1-CH. -/
theorem rrF1Ch_prescribedSideReads
    {c Λ uIn eps z : ℝ} {Ω r φ : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (he : 0 < eps) (hu : uIn < uEps eps)
    (ha₀ : 3/4 ≤ (cEps c eps)^2) (ha₁ : (cEps c eps)^2 < 1)
    (source : NonCollapsingSolutionData (uEps eps) (epsilonSeam c Λ eps) eps Λ)
    (hz : z < firstStripPowerV c eps (uEps eps)) :
    let t := uEps eps
    let d := cEps c eps
    let b := 1-d^2
    let m := 1/(2*b)
    let β := 2-alphaC d
    let K := (curveCoeffEps c Λ eps)^b
    let S := firstStrip c Λ uIn eps
    let P := fun p : ℝ × ℝ => (p.1, negativePowerChart b p.2)
    let T := P '' S
    let σ := firstStripPowerV c eps t
    let Vend := firstStripPowerV c eps (epsilonSeam c Λ eps)
    let J := Icc z Vend
    let H₀ := fun v => eps*(2-eps)*Real.log (2*partialV source.domain source.radius (t,v))
    let H := fun W => if σ < W then H₀ (outgoingPowerInverse m W)
      else H₀ (outgoingPowerInverse m σ)
    let χ := renormalizedV H Vend
    let F := fun q : ℝ × ℝ => (q.1, χ q.2)
    let w := fun q : ℝ × ℝ => (q.1,negativePowerChart b⁻¹ q.2)
    let inv := Function.invFunOn χ J
    let wHat := fun q : ℝ × ℝ => (q.1,inv q.2)
    let R := r ∘ w
    let Φ := φ ∘ w
    let O := fun q => Ω (w q)/(b*(-(w q).2)^(b-1))
    let rHat := R ∘ wHat
    let φHat := Φ ∘ wHat
    let ΩHat := fun q => O (wHat q)*Real.exp (-H (inv q.2))
    let uC := fun W : ℝ => -(|W|/K)^(1/β)
    IsDoubleNullSolution 3 Λ T O R Φ →
    ContDiffOn ℝ 1 H J → MapsTo Prod.snd T J →
    ∀ right : Bool,
      let B := closure (S ∩ Prod.snd ⁻¹' (if right then Ioi t else Iio t))
      let I := if right then Icc σ Vend else Icc z σ
      let Tside := P '' B
      let D := F '' Tside
      IsDoubleNullSolution 3 Λ D ΩHat rHat φHat ∧
        ∀ q ∈ Tside,
          let qc := (uC q.2,q.2)
          let p := F q
          let L := fun y => Real.log (O y)
          let Q := fun y => (Λ/2)*O y-partialU Tside Φ y*partialV Tside Φ y
          (∀ k : ℕ, 1 ≤ k → k ≤ 3 →
            ((partialV Tside)^[k] L) q-iteratedDerivWithin k H I q.2 =
              ((partialV Tside)^[k] L) qc-iteratedDerivWithin k H I q.2 +
                ∫ x in qc.1..q.1, ((partialV Tside)^[k-1] Q) (x,q.2)) ∧
          (∀ k : ℕ, k ≤ 3 →
            let radial := radialOperator Tside R
            let radialHat := radialOperator D rHat
            (radialHat^[k] (bondiGamma D ΩHat rHat)) p =
              (radial^[k] (bondiGamma Tside O R)) q ∧
            (radialHat^[k] (bondiGammabar D rHat)) p =
              (radial^[k] (bondiGammabar Tside R)) q ∧
            (radialHat^[k] φHat) p = (radial^[k] Φ) q ∧
            (radialHat^[k] (partialU D φHat)) p = (radial^[k] (partialU Tside Φ)) q) := by
  intro t d b m β K S P T σ Vend J H₀ H χ F w inv wHat R Φ O rHat φHat ΩHat
    uC hSol hH hMap right B I Tside D
  let curve := fun x : ℝ => -(K*|x|^β)
  let cap := epsilonSeam c Λ eps
  have ht : t < 0 := uEps_neg he
  have hd : d ≠ 0 := sq_pos_iff.mp ((by norm_num : (0:ℝ) < 3/4).trans_le ha₀)
  have hb : 0 < b := sub_pos.mpr ha₁
  have hm : 0 < m := div_pos one_pos (by positivity)
  have hcap : cap < 0 := vCurveEps_neg c Λ eps t hΛ hd ht
  have hK : 0 < K := Real.rpow_pos_of_pos (rrP_curveCoefficient_pos hΛ) _
  have hβ : 0 < β := by
    change 0 < 2-d^2*(d^2+1)
    have h := mul_pos (sub_pos.mpr ha₁) (show 0 < d^2+2 by positivity)
    nlinarith only [h]
  have hβ₁ : β ≤ 1 := by
    change 2-d^2*(d^2+1) ≤ 1
    nlinarith only [ha₀, sq_nonneg (d^2-3/4)]
  have hexp : 1/(2*m) = b := by
    dsimp only [m]
    field_simp [hb.ne']
  have hPar (v : ℝ) (hv : v < 0) : firstStripPowerV c eps v = negativePowerChart b v := by
    change -|v|^(1/(2*m)) = -(-v)^b
    rw [hexp, abs_of_neg hv]
  have hσ : σ = negativePowerChart b t := hPar t ht
  have hVend : Vend = negativePowerChart b cap := hPar cap hcap
  have hσVend : σ < Vend := by
    rw [hσ, hVend]
    exact (negativePowerChart_diffeomorphism hb 1).strictMonoOn ht hcap source.hab
  have hCurveEnd : curve t = Vend := by
    rw [hVend]
    exact (firstStripPower_matchingCurve hΛ hd t).symm
  have hShape : T = {q : ℝ × ℝ | uIn ≤ q.1 ∧ q.1 ≤ t ∧ curve q.1 ≤ q.2 ∧ q.2 ≤ curve t} :=
    firstStripPower_eq_realFirstStrip hΛ hd ha₁ ht
  have hT : T = {q : ℝ × ℝ | q.1 ∈ Icc uIn t ∧ curve q.1 ≤ q.2 ∧ q.2 ≤ Vend} := by
    rw [hShape, hCurveEnd]
    ext q
    exact ⟨fun hq => ⟨⟨hq.1,hq.2.1⟩,hq.2.2⟩, fun hq => ⟨hq.1.1,hq.1.2,hq.2⟩⟩
  have hContinuous : Continuous curve :=
    (continuous_const.mul (continuous_abs.rpow_const (fun _ => Or.inr hβ.le))).neg
  have hClosed : IsClosed T := by
    rw [hT]
    exact (isClosed_Icc.preimage continuous_fst).inter
      ((isClosed_le (hContinuous.comp continuous_fst) continuous_snd).inter
        (isClosed_le continuous_snd continuous_const))
  obtain ⟨hConvex, _, _, hDense⟩ : Convex ℝ T ∧ (interior T).Nonempty ∧
      UniqueDiffOn ℝ T ∧ T ⊆ closure (interior T) := hShape.symm ▸
    realFirstStrip_calculus hu ht hK hβ hβ₁
  have hMono : StrictMonoOn curve (Icc uIn t) := by
    intro x hx y hy hxy
    have habs : |y| < |x| := by
      rw [abs_of_neg (hy.2.trans_lt ht), abs_of_neg (hx.2.trans_lt ht)]
      exact neg_lt_neg hxy
    exact neg_lt_neg (mul_lt_mul_of_pos_left
      (Real.rpow_lt_rpow (abs_nonneg _) habs hβ) hK)
  have hMatch (q : ℝ × ℝ) (hq : q ∈ T) :
      uC q.2 ∈ Icc uIn t ∧ q.1 ≤ uC q.2 ∧ curve (uC q.2) = q.2 := by
    have hq' := hShape ▸ hq
    obtain ⟨s,⟨hs,hsV⟩,_⟩ := realFirstStrip_matchingPoint ht hK hβ hq'
    have hs' : uC q.2 = s :=
      strip2B_realFirstStripMatchingTime hK hβ (hs.2.trans_lt ht) hsV
    rw [hs']
    exact ⟨⟨hq'.1.trans hs.1, hs.2⟩, hs.1, hsV⟩
  have hSmooth : ContDiffOn ℝ 3 H I := by
    cases right
    · have hConst : ContDiffOn ℝ 3 (fun _ : ℝ => H₀ (outgoingPowerInverse m σ)) I :=
        contDiffOn_const
      apply hConst.congr
      intro W hW
      exact ite_eq_right (not_lt_of_ge hW.2)
    · exact (rrF1T2_matchingConePowerAnomaly source hcap hm).1
  have hSide := (rrF1Ch_solutionOnClosedPowerSide hb hcap ht
    (fun _ hp => hp.2) right hClosed hConvex hDense hSol).1
  have hSideEq : Tside = closure (T ∩ Prod.snd ⁻¹' (if right then Ioi σ else Iio σ)) := by
    rw [hσ]
    exact hSide
  have hReads := rrF1Ch_readsOnClosedCut hT hClosed hConvex hDense hMono hMatch
    hz hσVend hMap hH.continuousOn hSol right hSmooth
  dsimp only [D]
  rw [hSideEq]
  exact hReads

end CriticalCollapse.Cond
