module

public import CriticalCollapse.Proofs.CondRR_F1_RI.InheritedRange
public import CriticalCollapse.Proofs.CondRR_F1_RI.CommutedRadius
public import CriticalCollapse.Proofs.CondRR_F1_RI.SignedLapse
public import CriticalCollapse.Proofs.RrChainC.MatchingCurveLapseFibre
public import CriticalCollapse.Proofs.RrChainC.CurveLapseRemainderWeights
public import CriticalCollapse.Proofs.RrChainC.WeightGeometry

@[expose] public section

namespace CriticalCollapse.Cond

open Set DoubleNull Elem GammaCe NCData RrChainA RrChainB RrChainC Rrx294

set_option autoImplicit false

/-- The matching-curve lapse rows before the final change of coordinate.
The fibre uses the inherited RR-P and RR-F1-L1 cutoffs and the prescribed
Region I fields. -/
theorem rrF1RI_matchingCurveLapseOnFibre {n : ℕ} {Λ η : ℝ}
    (hn : 4 ≤ n) (hΛ : Λ < 0) (hη : η ∈ Ioc (0 : ℝ) 1) :
    let L1 := rrF1L1_source hn hΛ
    let params := rrP_source hn hΛ hη.1
    let cut := params.choose_spec.2.2.choose_spec.2.choose_spec.2.choose_spec.2
    let U := min params.choose L1.choose_spec.2.choose
    let e := min cut.choose L1.choose_spec.2.choose_spec.2.choose
    ∃ C > 0, ∀ c : ℝ, c^2 = (2*(n : ℝ)-1)/(2*(n : ℝ)) →
      ∀ uIn ∈ Ico (-U) 0, ∀ eps ∈ Ioo (0 : ℝ) (min e (eps1 uIn)),
      let a := uEps eps
      let z := epsilonSeam c Λ eps
      let G := regionIEps uIn a c Λ eps
      let ce := cEps c eps
      ∀ D : NonCollapsingSolutionData a z eps Λ,
      D.domain = Ri211.regionK (c^2) (curveCoeffEps c Λ 0) uIn → D.domainEps = G →
      HasCenterData D.domain (phiCenterLog c) D.OmegaSq D.radius D.phi →
      HasCenterData G (phiCenterLog ce) D.OmegaEpsSq D.radiusEps D.phiEps →
      let H := fun v => eps*(2-eps)*Real.log (2*partialV D.domain D.radius (a,v))
      let m := firstStripIndex c eps
      let P := firstStripPowerV c eps
      let v := outgoingPowerInverse m
      let E := fun W => if P a < W then H (v W) else H (v (P a))
      ∀ s ∈ Icc uIn a,
        let t := vCurveEps c Λ eps s
        let l := if a < t then a else s
        let W := P t
        let J := Icc (P l) W
        let Lbar := fun x => Real.log (2*m*|x|^(2*m-1)*D.OmegaEpsSq (s,v x))-E x
        let lead := 4*ce^2*iteratedDerivWithin 3
          (fun x => Real.log (1+|x|^m*|s|^(-(1/2):ℝ))) J W
        l < t →
        ContDiffOn ℝ 3 Lbar J ∧
        |derivWithin Lbar J W| ≤ C*(|W|^(m-1)*|s|^(-(1/2):ℝ)) ∧
        |iteratedDerivWithin 2 Lbar J W| ≤ C*(|W|^(m-2)*|s|^(-(1/2):ℝ)) ∧
        |iteratedDerivWithin 3 Lbar J W-lead| ≤ C*|W|^(m-2) := by
  intro L1 params cut U e
  obtain ⟨K₀,hK₀,HK⟩ := rrF1T2_uniformCurveLapseCoefficient hn hΛ
  obtain ⟨_,hU1,_,heCap,_,_⟩ := rrF1RI_inheritedRange hn hΛ hη
  let M := L1.choose
  let N := (n : ℝ)
  let B := M*K₀+|Λ|/2
  let A := (2*N+2*(2*N)^2+5*(2*N)^3)*B
  let C := 4*(2*N)^2+A
  have hM : 0 < M := L1.choose_spec.1
  have hN : 4 ≤ N := by change (4 : ℝ) ≤ n; exact_mod_cast hn
  have hN0 : 0 ≤ N := by linarith only [hN]
  have hB : 0 < B := by dsimp only [B]; positivity
  have hA : 0 < A := by
    have : 0 < N := by linarith only [hN]
    dsimp only [A]
    positivity
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨C,hC,?_⟩
  intro c hc uIn hu eps he a z G ce D hDB hDG hdB hdG H m P v E s hs t l W J Lbar lead hlt
  have hu1 := (neg_le_neg hU1).trans hu.1
  have he' := he.2.trans_le (min_le_left _ _)
  have he16 := he'.le.trans heCap
  have hIn := rrF1RI_beforeEpsilonEnd hu1 hu.2 he.1 (he.2.trans_le (min_le_right _ _))
  have hUL := min_le_right params.choose L1.choose_spec.2.choose
  have heL := he'.trans_le (min_le_right cut.choose L1.choose_spec.2.choose_spec.2.choose)
  have hRows := (rrF1RI_signedLapseOnPrescribedFields hn hΛ c hc uIn hu.2
    (by rw [abs_of_neg hu.2]; exact (neg_le_of_neg_le hu.1).trans hUL) eps he.1 heL hIn D hDB hDG hdB hdG).2
  obtain ⟨hc₀,hc₁⟩ := rrP_sourceParameterBounds hn hc
  have hshift := rrP_parameterShifts hc₀ hc₁ he.1.le he16
  have hxlo : (3/4:ℝ) < ce^2 := hshift.2.2.2.1
  have hxhi : ce^2 < 1 := hshift.2.2.2.2.1.trans_lt hc₁
  have hce : ce ≠ 0 := sq_pos_iff.mp (by linarith only [hxlo])
  have hDen : 0 < 2*(1-ce^2) := by linarith only [hxhi]
  have hm : 1 ≤ m := (le_div_iff₀ hDen).2 (by linarith only [hxlo])
  have hm0 : 0 < m := zero_lt_one.trans_le hm
  have hmN : m ≤ N := by
    apply (div_le_iff₀ hDen).2
    have ht : N*(2*(1-c^2)) = 1 := by dsimp only [N]; rw [hc]; field_simp; ring
    calc
      1 = N*(2*(1-c^2)) := ht.symm
      _ ≤ N*(2*(1-ce^2)) := mul_le_mul_of_nonneg_left
        (by linarith only [hshift.2.2.2.2.1]) hN0
  have hIndex : 2*m*(1-ce^2) = 1 := by
    change 2*(1/(2*(1-ce^2)))*(1-ce^2) = 1
    field_simp [ne_of_gt (sub_pos.mpr hxhi)]
  have ha := uEps_neg he.1
  have hs0 := hs.2.trans_lt ha
  have hz : z < 0 := vCurveEps_neg c Λ eps a hΛ hce ha
  have ht : t < 0 := vCurveEps_neg c Λ eps s hΛ hce hs0
  have htz : t ≤ z := (rr64bW_curveStrictMono hΛ hce).monotoneOn hs0.le ha.le hs.2
  have hsl : s ≤ l := by dsimp only [l]; split <;> first | exact hs.2 | exact le_rfl
  have hside : t ≤ a ∨ a ≤ l := by
    by_cases h : a < t
    · exact Or.inr (by simp [l,h])
    · exact Or.inl (le_of_not_gt h)
  have hFibre (b : ℝ) (hb : b ∈ Icc l t) : (s,b) ∈ G :=
    ⟨hs.1,hs.2,hsl.trans hb.1,hb.2⟩
  have hG0 : G ⊆ GarfExact.D0 := fun p hp =>
    ⟨hp.2.2.1,hp.2.2.2.trans_lt (vCurveEps_neg c Λ eps p.1 hΛ hce (hp.2.1.trans_lt ha))⟩
  have hsD : IsDoubleNullSolution 3 Λ G D.OmegaEpsSq D.radiusEps D.phiEps :=
    hDG ▸ D.solutionEps
  have hΩ := hsD.2.2.2.2.2.1
  have hGar := GarfExact.garfExact_solution ce 3 (by norm_num)
  let L := Rij276.logLapseError D.OmegaEpsSq ce
  have hSmooth : ContDiffOn ℝ 3 L G :=
    (hsD.2.2.1.log (fun p hp => (hΩ p hp).ne')).sub
      ((hGar.2.2.1.mono hG0).log (fun p hp => (hGar.2.2.2.2.2.1 p (hG0 hp)).ne'))
  have hX : 0 < |s| := abs_pos.mpr hs0.ne
  have hX1 : |s| ≤ 1 := by rw [abs_of_neg hs0]; linarith only [hs.1,hu1]
  have ht1 : |t| ≤ 1 := by
    rw [abs_of_neg ht]
    rw [abs_of_neg hs0] at hX1
    linarith only [hsl,hlt,hX1]
  let Y := |W|
  have hW : W < 0 := neg_lt_zero.mpr (Real.rpow_pos_of_pos (abs_pos.mpr ht.ne) _)
  have hY : 0 < Y := abs_pos.mpr hW.ne
  have hY1 : Y ≤ 1 := by
    change |- |t|^(1/(2*m))| ≤ 1
    rw [abs_neg,abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    exact Real.rpow_le_one (abs_nonneg _) ht1 (by positivity)
  have hmPow : Y^(2*m) = |t| := by
    rw [show Y = |t|^(1/(2*m)) by
      change |- |t|^(1/(2*m))| = _
      rw [abs_neg, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]]
    rw [← Real.rpow_mul (abs_nonneg _), show 1/(2*m)*(2*m)=1 by field_simp, Real.rpow_one]
  obtain ⟨hK,hKsum,hcurve⟩ := HK c eps m hc he.1.le he16 hm hIndex
  let k := (curveCoeffEps c Λ eps)^(1/(2*m))
  have hCurve : Y = k*|s|^(2-ce^2*(ce^2+1)) := by
    have heq : Y = |t|^(1/(2*m)) := by
      change |- |t|^(1/(2*m))| = _
      rw [abs_neg, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    rw [heq]
    exact hcurve s
  let h₁ := fun b => eps*(2-eps)*
    (partialV D.domain (partialV D.domain D.radius) (a,b)/partialV D.domain D.radius (a,b))
  let h₂ := fun b => eps*(2-eps)*
    (partialV D.domain (partialV D.domain (partialV D.domain D.radius)) (a,b)/
      partialV D.domain D.radius (a,b)-
      (partialV D.domain (partialV D.domain D.radius) (a,b)/partialV D.domain D.radius (a,b))^2)
  let h₃ := derivWithin h₂ (Icc a z)
  let p := (s,t)
  let e₁ := partialV G L p-(if a < t then h₁ t else 0)
  let e₂ := partialV G (partialV G L) p-(if a < t then h₂ t else 0)
  let e₃ := partialV G (partialV G (partialV G L)) p-(if a < t then h₃ t else 0)
  obtain ⟨b₁,_,b₂,b₃,_,_,_⟩ := hRows p (hFibre t ⟨hlt.le,le_rfl⟩)
  have hb₁ : |e₁| ≤ M*|s|^(3/2+(ce^2+1)/2-ce^2*(ce^2+1))*Y^(-m) := by
    have hpow : Real.sqrt (|s|/|t|) = |s|^(1/2:ℝ)*Y^(-m) := by
      rw [Real.sqrt_eq_rpow,Real.div_rpow hX.le (abs_nonneg t),div_eq_mul_inv,
        ← Real.rpow_neg (abs_nonneg t),← hmPow,← Real.rpow_mul hY.le]
      congr 2
      ring
    rw [show 3/2+(ce^2+1)/2-ce^2*(ce^2+1) = (1-ce^2)*(3+2*ce^2)/2+1/2 by ring,
      Real.rpow_add hX]
    change |e₁| ≤ M*(|s|^((1-ce^2)*(3+2*ce^2)/2)*|s|^(1/2:ℝ))*Y^(-m)
    change |e₁| ≤ M*(|s|^((1-ce^2)*(3+2*ce^2)/2)*Real.sqrt (|s|/|t|)) at b₁
    rw [hpow] at b₁
    exact b₁.trans_eq (by ring)
  have hb₂ : |e₂+Λ/2| ≤ M*(|s|/Y^(2*m))^(ce^2+1) := by
    rw [hmPow]
    convert b₂ using 2 <;> dsimp only [e₂,p] <;> ring
  have hb₃ : |e₃| ≤ M*(|s|^(ce^2+1)*(Y^(2*m))^(-ce^2-2)) := by
    rw [hmPow,← mul_assoc]
    exact b₃
  have hsmall := rrF1T2_curveLapseRemainderWeights hm hmN (sq_nonneg ce) hIndex
    hX hX1 hY hY1 hK hM.le hCurve hb₁ hb₂ hb₃
  have hBsum : M*(k⁻¹+k^(-m))+|Λ|/2 ≤ B := by
    simpa only [add_comm (|Λ|/2)] using
      add_le_add_right (mul_le_mul_of_nonneg_left hKsum hM.le) (|Λ|/2)
  have hpos₃ : 0 ≤ 5*(2*N)^3 := by positivity
  have hBound (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 2*N+2*(2*N)^2+5*(2*N)^3) :
      x*(M*(k⁻¹+k^(-m))+|Λ|/2) ≤ A :=
    (mul_le_mul_of_nonneg_left hBsum hx).trans (mul_le_mul_of_nonneg_right hx' hB.le)
  have hA₁ : (2*N)*(M*(k⁻¹+k^(-m))+|Λ|/2) ≤ A := by
    exact hBound _ (by positivity) (by linarith only [hpos₃,sq_nonneg (2*N)])
  have hA₂ : 2*(2*N)^2*(M*(k⁻¹+k^(-m))+|Λ|/2) ≤ A := by
    exact hBound _ (by positivity) (by linarith only [hpos₃,hN0])
  have hA₃ : 5*(2*N)^3*(M*(k⁻¹+k^(-m))+|Λ|/2) ≤ A :=
    hBound _ hpos₃ (by linarith only [hN0,sq_nonneg (2*N)])
  have hYneg : Y = -W := abs_of_neg hW
  let j₁ := fun w : ℝ => 2*m*w^(2*m-1)
  let j₂ := fun w : ℝ => -(2*m)*(2*m-1)*w^(2*m-2)
  let j₃ := fun w : ℝ => 2*m*(2*m-1)*(2*m-2)*w^(2*m-3)
  obtain ⟨hL,hL₁,hL₂,hL₃⟩ := rrF1T2_matchingCurveLapseFibre D ha hz htz hlt hsl hside
    hm hmN (by linarith only [hIndex]) hX1 ht1 hA.le hsD.2.1 hG0 hΩ hSmooth hFibre
    (by
      change |j₁ (-W)*e₁| ≤ A*(-W)^m
      rw [← hYneg]
      exact hsmall.1.trans (mul_le_mul_of_nonneg_right hA₁ (by positivity)))
    (by
      change |j₂ (-W)*e₁+(j₁ (-W))^2*e₂| ≤ A*(-W)^(m-1)
      rw [← hYneg]
      exact hsmall.2.1.trans (mul_le_mul_of_nonneg_right hA₂ (by positivity)))
    (by
      change |j₃ (-W)*e₁+3*j₁ (-W)*j₂ (-W)*e₂+(j₁ (-W))^3*e₃| ≤ A*(-W)^(m-2)
      rw [← hYneg]
      exact hsmall.2.2.trans (mul_le_mul_of_nonneg_right hA₃ (by positivity)))
  have hWJ : W ∈ J := by
    refine ⟨?_,le_rfl⟩
    apply neg_le_neg
    rw [abs_of_neg (hlt.trans ht),abs_of_neg ht]
    exact Real.rpow_le_rpow (neg_nonneg.mpr ht.le) (neg_le_neg hlt.le) (by positivity)
  have hnJ : J ⊆ Iio (0:ℝ) := fun _ hx => hx.2.trans_lt hW
  let Lprod := fun x => Real.log ((2*m*|x|^(2*m-1)*D.OmegaEpsSq (s,v x))*Real.exp (-E x))
  have heq : EqOn Lbar Lprod J := by
    intro x hx
    have hmono := (rrF1ChDef_powerInverseGeometry hm0).2.monotoneOn
    have hl0 : P l < 0 := neg_lt_zero.mpr (Real.rpow_pos_of_pos (abs_pos.mpr (hlt.trans ht).ne) _)
    have hmap : v x ∈ Icc l t := by
      refine ⟨?_,?_⟩
      · have h := hmono hl0 (hnJ hx) hx.1
        change outgoingPowerInverse m (-|l|^(1/(2*m))) ≤ v x at h
        rwa [rrF1ChDef_powerInverse_left hm0 (hlt.trans ht)] at h
      · have h := hmono (hnJ hx) hW hx.2
        change v x ≤ outgoingPowerInverse m (-|t|^(1/(2*m))) at h
        rwa [rrF1ChDef_powerInverse_left hm0 ht] at h
    have hp := hFibre _ hmap
    exact (rrF1ChDef_lapse (P := 1) (H := E x) (show 0 < 2*m*|x|^(2*m-1)*D.OmegaEpsSq (s,v x) by
      have := hΩ (s,v x) hp
      have := abs_pos.mpr (hnJ hx).ne
      positivity)).1.symm
  simp only [show (-1:ℝ)/2 = -(1/2:ℝ) by ring] at hL₁ hL₂ hL₃
  change |derivWithin Lprod J W| ≤ (4*N+A)*|s|^(-(1/2):ℝ)*(-W)^(m-1) at hL₁
  change |iteratedDerivWithin 2 Lprod J W| ≤ C*|s|^(-(1/2):ℝ)*(-W)^(m-2) at hL₂
  change |iteratedDerivWithin 3 Lprod J W-lead| ≤ A*(-W)^(m-2) at hL₃
  rw [← hYneg] at hL₁ hL₂ hL₃
  refine ⟨hL.congr heq,?_,?_,?_⟩
  · rw [derivWithin_congr heq (heq hWJ)]
    have hc' : 4*N+A ≤ C := by dsimp only [C]; nlinarith only [hN,sq_nonneg (N-4)]
    calc
      _ ≤ (4*N+A)*|s|^(-(1/2):ℝ)*Y^(m-1) := hL₁
      _ = (4*N+A)*(Y^(m-1)*|s|^(-(1/2):ℝ)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hc' (by positivity)
  · rw [iteratedDerivWithin_congr heq hWJ]
    exact hL₂.trans_eq (by change _ = C*(Y^(m-2)*|s|^(-(1/2):ℝ)); ring)
  · rw [iteratedDerivWithin_congr heq hWJ]
    have hc' : A ≤ C := by dsimp only [C]; linarith only [sq_nonneg (2*N)]
    exact hL₃.trans (mul_le_mul_of_nonneg_right hc' (by positivity))

end CriticalCollapse.Cond
