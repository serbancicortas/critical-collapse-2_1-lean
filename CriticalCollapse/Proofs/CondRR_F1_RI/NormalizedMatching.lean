module

public import CriticalCollapse.Proofs.CondRR_F1_RI.MatchingCurve
public import CriticalCollapse.Proofs.CondRR_F1_RI.CurveAnomaly
public import CriticalCollapse.Proofs.CondRR_F1_RI.CurveNormalization

@[expose] public section

namespace CriticalCollapse.Cond

open Set DoubleNull Elem GammaCe NCData RrChainA RrChainB RrChainC Rrx294

set_option autoImplicit false

private theorem matchingJet_zero {f : ℝ → ℝ} {a b : ℝ} (hab : b ≤ a) (j : ℕ) :
    iteratedDerivWithin (j+1) f (Icc a b) b = 0 := by
  have hnot : ¬ AccPt b (Filter.principal (Icc a b)) := by
    intro h
    obtain ⟨x,hx,hxne⟩ := accPt_iff_nhds.mp h univ Filter.univ_mem
    exact hxne (le_antisymm hx.2.2 (hab.trans hx.2.1))
  rw [iteratedDerivWithin_succ]
  exact derivWithin_zero_of_not_accPt hnot

/-- All three corrected matching-curve lapse reads on the prescribed
Region I fields, at the cutoffs in RR-F1-RI. -/
theorem rrF1RI_matchingCurveLapseOnInheritedRange {n : ℕ} {Λ η : ℝ}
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
      let χ := renormalizedV E (P z)
      ∀ s ∈ Icc uIn a,
        let t := vCurveEps c Λ eps s
        let l := if a < t then a else s
        let W := P t
        let J := Icc (P l) W
        let K := Icc (χ (P l)) (χ W)
        let Lbar := fun x => Real.log (2*m*|x|^(2*m-1)*D.OmegaEpsSq (s,v x))-E x
        let LHat := Lbar ∘ Function.invFunOn χ J
        let lead := 4*ce^2*iteratedDerivWithin 3
          (fun x => Real.log (1+|x|^m*|s|^(-(1/2):ℝ))) J W
        |derivWithin LHat K (χ W)| ≤ C*|W|^(m-1)*|s|^(-(1/2):ℝ) ∧
        |iteratedDerivWithin 2 LHat K (χ W)| ≤ C*|W|^(m-2)*|s|^(-(1/2):ℝ) ∧
        |iteratedDerivWithin 3 LHat K (χ W)-Real.exp (-3*E W)*lead| ≤
          C*|W|^(m-2)*|s|^(-(1/2):ℝ) := by
  intro L1 params cut U e
  obtain ⟨A,hA,hFibre⟩ := rrF1RI_matchingCurveLapseOnFibre hn hΛ hη
  obtain ⟨K₀,hK₀,HK⟩ := rrF1T2_uniformCurveLapseCoefficient hn hΛ
  obtain ⟨_,hU1,_,heCap,_,_⟩ := rrF1RI_inheritedRange hn hΛ hη
  let M := L1.choose
  let N := (n : ℝ)
  let B := M*64*K₀
  let B' := 8*N^2*B
  let C := (1+4*B'+2*B'^2)*A
  have hM : 0 < M := L1.choose_spec.1
  have hN : 4 ≤ N := by change (4 : ℝ) ≤ n; exact_mod_cast hn
  have hN0 : 0 ≤ N := by linarith only [hN]
  have hB : 0 < B := by dsimp only [B]; positivity
  have hB' : 0 ≤ B' := by dsimp only [B']; positivity
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨C,hC,?_⟩
  intro c hc uIn hu eps he a z G ce D hDB hDG hdB hdG H m P v E χ s hs t l W J K Lbar LHat lead
  have hu1 := (neg_le_neg hU1).trans hu.1
  have he' := he.2.trans_le (min_le_left _ _)
  have he16 := he'.le.trans heCap
  have hIn := rrF1RI_beforeEpsilonEnd hu1 hu.2 he.1 (he.2.trans_le (min_le_right _ _))
  have hUL := min_le_right params.choose L1.choose_spec.2.choose
  have heL := he'.trans_le (min_le_right cut.choose L1.choose_spec.2.choose_spec.2.choose)
  have hRows := rrF1RI_signedLapseOnPrescribedFields hn hΛ c hc uIn hu.2
    (by rw [abs_of_neg hu.2]; exact (neg_le_of_neg_le hu.1).trans hUL) eps he.1 heL hIn D hDB hDG hdB hdG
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
  have hla : l ≤ a := by dsimp only [l]; split <;> first | exact hs.2 | exact le_rfl
  have hlSide : t ≤ a ∨ l = a := by
    by_cases h : a < t
    · exact Or.inr (by simp [l,h])
    · exact Or.inl (le_of_not_gt h)
  have hPm : StrictMonoOn P (Iio (0:ℝ)) := by
    intro x hx y hy hxy
    apply neg_lt_neg
    rw [abs_of_neg hx,abs_of_neg hy]
    exact Real.rpow_lt_rpow (neg_nonneg.mpr hy.le) (neg_lt_neg hxy) (by positivity)
  have hl0 := hla.trans_lt ha
  by_cases hlt : l < t
  · have hX : 0 < |s| := abs_pos.mpr hs0.ne
    have hX1 : |s| ≤ 1 := by rw [abs_of_neg hs0]; linarith only [hs.1,hu1]
    have ht1 : |t| ≤ 1 := by
      rw [abs_of_neg ht]
      rw [abs_of_neg hs0] at hX1
      linarith only [hsl,hlt,hX1]
    have hW : W < 0 := neg_lt_zero.mpr (Real.rpow_pos_of_pos (abs_pos.mpr ht.ne) _)
    have hY1 : |W| ≤ 1 := by
      change |- |t|^(1/(2*m))| ≤ 1
      rw [abs_neg,abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
      exact Real.rpow_le_one (abs_nonneg _) ht1 (by positivity)
    obtain ⟨hK,hKsum,hcurve⟩ := HK c eps m hc he.1.le he16 hm hIndex
    let k := (curveCoeffEps c Λ eps)^(1/(2*m))
    let β := 2-ce^2*(ce^2+1)
    let β₀ := 2-c^2*(c^2+1)
    have ha1 : |a| ≤ 1 := by rw [abs_of_neg ha]; linarith only [hs.1,hs.2,hu1]
    have haAbs : 0 < |a| := abs_pos.mpr ha.ne
    have hβ : -6*eps ≤ β₀-β := by
      have h := hshift.2.2.2.2.2.2.1
      dsimp only [β₀,β,ce,alphaEps] at h ⊢
      linarith only [h]
    have hPower : |a|^(β₀-β) ≤ 64 := by
      refine (Real.rpow_le_rpow_of_exponent_ge haAbs ha1 hβ).trans ?_
      have h := (rrP_powerWidth he.1 (le_refl |a|) ha1 (-6)).2
      norm_num at h
      simpa only [neg_mul] using h
    have hPa : |P z| = k*|a|^β := by
      change |- |z|^(1/(2*m))| = _
      rw [abs_neg,abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
      exact hcurve a
    have hZW : |P z| ≤ |W| := by
      rw [abs_of_neg (show P z < 0 from neg_lt_zero.mpr (Real.rpow_pos_of_pos (abs_pos.mpr hz.ne) _)), abs_of_neg hW]
      exact neg_le_neg (hPm.monotoneOn ht hz htz)
    have hKinv : k⁻¹ ≤ K₀ := hKsum.trans' (le_add_of_nonneg_right (Real.rpow_nonneg hK.le _))
    have hscale : M*(eps*|a|^β₀) ≤ B*|W| := by
      calc
        _ ≤ M*|a|^β₀ := mul_le_mul_of_nonneg_left
          (mul_le_of_le_one_left (Real.rpow_nonneg haAbs.le _) (he16.trans (by norm_num))) hM.le
        _ = M*(|a|^(β₀-β)*|a|^β) := by rw [← Real.rpow_add haAbs,sub_add_cancel]
        _ ≤ M*(64*|a|^β) := by gcongr
        _ = (M*64*k⁻¹)*|P z| := by rw [hPa]; field_simp [ne_of_gt (show 0 < k from hK)]
        _ ≤ B*|W| := mul_le_mul (by dsimp only [B]; gcongr) hZW (abs_nonneg _) hB.le
    have hJz : P l < W := hPm hl0 ht hlt
    have hJets := rrF1RI_matchingFibreChart D hz htz hla hlt hlSide hm hmN hB.le
    obtain ⟨hF,hEcd,hEpos,hE₁,hE₂⟩ := hJets (fun x hx => (hRows.1 x hx).1) (by
      intro hat
      have hp : (s,t) ∈ G := ⟨hs.1,hs.2,hsl.trans hlt.le,le_rfl⟩
      obtain ⟨_,_,_,_,_,b₁,b₂⟩ := hRows.2 (s,t) hp
      have hat' : uEps eps < t := hat
      simp only [ite_eq_left hat'] at b₁ b₂
      exact ⟨b₁.trans (mul_le_mul_of_nonneg_right hscale (by positivity)),
        b₂.trans (mul_le_mul_of_nonneg_right hscale (by positivity))⟩)
    obtain ⟨hL,hL₁,hL₂,hL₃⟩ :=
      hFibre c hc uIn hu eps he D hDB hDG hdB hdG s hs hlt
    have out := rrF1RI_normalizedLapseWeights hJz hX hX1 hW.ne hY1 hA.le hB'
      hEcd hF hL hEpos hE₁ hE₂ hL₁ hL₂ hL₃
    exact ⟨out.1.trans_eq (by ring),out.2.1.trans_eq (by ring),out.2.2.trans_eq (by ring)⟩
  · have htl := le_of_not_gt hlt
    have hWl : W ≤ P l := hPm.monotoneOn ht hl0 htl
    have hWa : W ≤ P a := hPm.monotoneOn ht ha (htl.trans hla)
    have hPaZ : P a < P z := hPm ha hz D.hab
    have hVlz : P l ≤ P z := hPm.monotoneOn hl0 hz (hla.trans D.hab.le)
    have hEL : ContinuousOn E (Icc W (P a)) := by
      refine (continuousOn_const (c := H (v (P a)))).congr (fun x hx => ?_)
      exact ite_eq_right (not_lt.mpr hx.2)
    have hER : ContinuousOn E (Icc (P a) (P z)) :=
      (rrF1T2_matchingConePowerAnomaly D hz hm0).1.continuousOn
    have hEc : ContinuousOn E (Icc W (P z)) := by
      rw [← Icc_union_Icc_eq_Icc hWa hPaZ.le]
      exact hEL.union_of_isClosed hER isClosed_Icc isClosed_Icc
    have hχ := rrF1ChDef_diffeomorphism (hWa.trans_lt hPaZ) 0 (contDiffOn_zero.mpr hEc)
    have hχl : χ W ≤ χ (P l) := hχ.strictMonoOn.monotoneOn ⟨le_rfl,hWa.trans hPaZ.le⟩
      ⟨hWl,hVlz⟩ hWl
    have hf₁ : derivWithin LHat K (χ W) = 0 := by
      rw [← iteratedDerivWithin_one]
      exact matchingJet_zero hχl 0
    have hf₂ : iteratedDerivWithin 2 LHat K (χ W) = 0 := matchingJet_zero hχl 1
    have hf₃ : iteratedDerivWithin 3 LHat K (χ W) = 0 := matchingJet_zero hχl 2
    have hl₀ : lead = 0 := by
      dsimp only [lead,J]
      rw [matchingJet_zero (f := fun x => Real.log (1+|x|^m*|s|^(-(1/2):ℝ))) hWl 2,mul_zero]
    rw [hf₁,hf₂,hf₃,hl₀]
    simp only [abs_zero,mul_zero,sub_zero]
    exact ⟨by positivity,by positivity,by positivity⟩

end CriticalCollapse.Cond
