module

public import CriticalCollapse.Proofs.RrChainD.FirstStripPrescribedRawTransport
public import CriticalCollapse.Proofs.RrChainD.FirstStripCorrectedAnomaly
public import CriticalCollapse.Proofs.RrChainD.FirstStripCorrectedPartials
public import CriticalCollapse.Proofs.RrChainD.FirstStripCorrectedWeights
public import CriticalCollapse.Proofs.RrChainC.FirstStripComparison
public import CriticalCollapse.Proofs.RrChainA.FirstLapseFullSource

@[expose] public section

namespace CriticalCollapse.RrChainD

open Set Geom NCData Elem LocRi191 Gcc258 RrChainA RrChainB B0 MiscBGB Ri211 DoubleNull
  GammaCe GarfExact Rij276 EpsChainB RrChainC Rrx294

/-- RR-64-B §3.5 (B1-Ωu, B1-ΩV and B1-uu). The prescribed mixed
development carries the three bounds in the actual normalized
first-strip chart. The signed anomaly in the raw lapse jet is
the derivative of the prescribed anomaly and is bounded by C epsilon. -/
theorem rr64b1_prescribedCorrectedLapse {n : ℕ} {Λ : ℝ} (hn : 4 ≤ n) (hΛ : Λ < 0) :
    ∃ C > 0, ∃ U > 0, ∃ E > 0,
    ∀ c : ℝ, c^2 = (2*(n:ℝ)-1)/(2*(n:ℝ)) →
    ∀ uIn ∈ Ico (-U) 0, ∀ eps ∈ Ioo (0:ℝ) (min E (eps1 uIn)),
      let t := uEps eps
      let vCap := vCurveEps c Λ eps t
      let d := cEps c eps
      let I := regionIEps uIn t c Λ eps
      let a := phiCenterLog d
      uIn < t → t < vCap →
      ∀ X η : ℝ, ∀ (XL : ℝ → ℝ × ℝ × ℝ) (Ω₀ r₀ φ₀ : ℝ × ℝ → ℝ),
      MixedData 3 Λ uIn t X η a XL Ω₀ r₀ φ₀ →
      ∀ M : BackwardDevelopment 3 Λ (kM uIn t X) (dataM uIn t X)
        centerLine a (fun p => Real.exp (mixedDatum t a XL p).2.1)
        (fun p => (mixedDatum t a XL p).1) (fun p => (mixedDatum t a XL p).2.2),
      IsMaximalBackwardDevelopment M → I ⊆ M.domain →
      (∀ v ∈ Icc t vCap, M.radius (t,v) = bgSourceRadius hn hΛ uIn (t,v) ∧
        M.scalar (t,v) = (1-eps)*((c/b0c n)*bgSourceScalar hn hΛ uIn (t,v))) →
      let S := firstStrip c Λ uIn eps
      let α := d^2
      let b := 1-α
      let m := 1/(2*b)
      let F := fun p : ℝ × ℝ => (p.1,negativePowerChart b p.2)
      let P := F '' S
      let w := fun q : ℝ × ℝ => (q.1,negativePowerChart b⁻¹ q.2)
      let ρ := M.radius ∘ w
      let _Φ := M.scalar ∘ w
      let O := fun q => M.lapse (w q)/(b*(-(w q).2)^(b-1))

      0 < c →
      ∃ D : NonCollapsingSolutionData t vCap eps Λ,
        D.domain = regionK (c^2) (curveCoeffEps c Λ 0) uIn ∧
        HasCenterData D.domain (phiCenterLog c) D.OmegaSq D.radius D.phi ∧
        let V := firstStripPowerV c eps
        let v := outgoingPowerInverse (firstStripIndex c eps)
        let H := fun x => eps*(2-eps)*Real.log (2*partialV D.domain D.radius (t,x))
        let E := fun W => if V t < W then H (v W) else H (v (V t))
        let g := renormalizedV E (V vCap)
        ∃ left < V t,
          let J := Icc left (V vCap)
          let gi := Function.invFunOn g J
          let F' := fun q : ℝ × ℝ => (q.1,g q.2)
          let P' := F' '' P
          let w' := fun q : ℝ × ℝ => (q.1,gi q.2)
          let O' := fun q => O (w' q)*Real.exp (-E (gi q.2))
          ContDiffOn ℝ 1 E J ∧ MapsTo Prod.snd P J ∧ g (V vCap) = V vCap ∧
          UniqueDiffOn ℝ P' ∧
          (∀ W ∈ J, (1/2 : ℝ) ≤ Real.exp (-E W) ∧ Real.exp (-E W) ≤ 2 ∧
            (1/2 : ℝ)*|W| ≤ |g W| ∧ |g W| ≤ 2*|W|) ∧
          ∀ q ∈ P,
            let uC := uCurve d Λ (negativePowerChart b⁻¹ q.2)
            |derivWithin E J q.2| ≤ C*eps ∧
            |partialU P' (fun z => Real.log (O' z)) (F' q)| ≤ C*|q.1|^(-1:ℝ) ∧
            |partialU P' (partialU P' (ρ ∘ w')) (F' q)| ≤ C*|q.1| ∧
            |partialV P' (fun z => Real.log (O' z)) (F' q)| ≤
              C*(|q.1|^(α+1)+|g q.2|^(m-1)*|uC|^(-(1/2):ℝ)) := by
  obtain ⟨C₀,hC₀,U₀,hU₀,E₀,hE₀,H₀⟩ := rr64b1_prescribedRawTransport hn hΛ
  obtain ⟨C₁,hC₁,U₁,hU₁,E₁,hE₁,_,H₁⟩ := r63b4_firstLapse_source hn hΛ
  obtain ⟨C₂,hC₂,H₂⟩ := rr64b1_correctedChartOnStrip hn hΛ
  let U₂ := rr63RegionICutoff hn hΛ
  have hU₂ : 0 < U₂ := (Classical.choose_spec (rrF1ChDef_uniformRegionIAnomaly hn hΛ)).1
  let U := min U₀ (min U₁ U₂)
  let Ecut := min E₀ (min E₁ (1/16))
  let C := max C₂ (2*(2:ℝ)^(2*(n:ℝ))*C₀)
  have hnR : (4:ℝ) ≤ n := by exact_mod_cast hn
  have hFac : 1 ≤ 2*(2:ℝ)^(2*(n:ℝ)) :=
    (by norm_num : (1:ℝ) ≤ 2).trans
      (le_mul_of_one_le_right (by norm_num) (Real.one_le_rpow (by norm_num) (by positivity)))
  have hC₀C : C₀ ≤ C :=
    (le_mul_of_one_le_left hC₀.le hFac).trans (le_max_right _ _)
  refine ⟨C,hC₂.trans_le (le_max_left _ _),U,lt_min hU₀ (lt_min hU₁ hU₂),
    Ecut,lt_min hE₀ (lt_min hE₁ (by norm_num)),?_⟩
  intro c hc uIn hu eps he t vCap d I a hIn hTop X η XL Ω₀ r₀ φ₀
    hMix M hMax hI hTrace S α b m F P w ρ _Φ O hc₀
  have huOf {T : ℝ} (hT : U ≤ T) : uIn ∈ Ico (-T) 0 :=
    ⟨(neg_le_neg hT).trans hu.1,hu.2⟩
  have heOf {T : ℝ} (hT : Ecut ≤ T) : eps ∈ Ioo (0:ℝ) (min T (eps1 uIn)) :=
    ⟨he.1,he.2.trans_le (min_le_min hT le_rfl)⟩
  have he₁ := heOf ((min_le_right E₀ (min E₁ (1/16))).trans (min_le_left _ _))
  have he₁₆ := heOf ((min_le_right E₀ (min E₁ (1/16))).trans (min_le_right _ _))
  obtain ⟨_,hSol,R,hRD,hRI,hOR,hRR,hΦR,HRaw⟩ :=
    H₀ c hc uIn (huOf (min_le_left _ _)) eps (heOf (min_le_left _ _)) hIn hTop
      X η XL Ω₀ r₀ φ₀ hMix M hMax hI hTrace hc₀
  have hu₁ : |uIn| ≤ U₁ := by
    rw [abs_of_neg hu.2]
    exact neg_le.mp (huOf ((min_le_right _ _).trans (min_le_left _ _))).1
  obtain ⟨D,hDom,hDI,hCenter,_,hCone,_⟩ :=
    H₁ c hc uIn hu.2 hu₁ eps he.1 (he₁.2.trans_le (min_le_left _ _)) hIn
  have hEq : ∀ x ∈ Icc t vCap, R.radiusEps (t,x) = D.radiusEps (t,x) := by
    intro x hx
    have hxI : (t,x) ∈ I := ⟨hIn.le,le_rfl,hx.1,hx.2⟩
    exact (hRR hxI).symm.trans ((hTrace x hx).1.trans (hCone x hxI).1.symm)
  have hHu := huOf ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨left,hleft,hvb,hJP,hE,hEnd,HChart⟩ := H₂ c uIn eps hc hHu he₁₆ D hDom hCenter
  refine ⟨D,hDom,hCenter,?_⟩
  intro V v H E g
  refine ⟨left,hleft,?_⟩
  intro J gi F' P' w' O'
  have hAB : left < V vCap := hleft.trans hvb
  have hOPos : ∀ q ∈ P, 0 < O q := hSol.2.2.2.2.2.1
  have hR₁ : ContDiffOn ℝ 1 ρ P := hSol.2.2.2.1.of_le (by norm_num)
  have hR₂ : ContDiffOn ℝ 2 ρ P := hSol.2.2.2.1.of_le (by norm_num)
  obtain ⟨hP',_,_,HPartial⟩ := rr64b1_correctedPartials hAB hE hSol.2.1 hJP
  have HLapse := rr64b1_correctedLapsePartials hAB hE hSol.2.1 hJP
    (hSol.2.2.1.of_le (by norm_num)) hOPos
  have heCap : eps ≤ 1/16 := he₁₆.2.le.trans (min_le_left _ _)
  obtain ⟨hcPos,hcOne⟩ := rrP_sourceParameterBounds hn hc
  have hShift := rrP_parameterShifts hcPos hcOne he.1.le heCap
  have ha₁ : α < 1 := hShift.2.2.2.2.1.trans_lt hcOne
  have hb : 0 < b := sub_pos.mpr ha₁
  have hce : d ≠ 0 := sq_pos_iff.mp (by linarith only [hShift.2.2.2.1])
  have hCap : vCap < 0 := vCurveEps_neg c Λ eps _ hΛ hce (uEps_neg he.1)
  have hVneg : V vCap < 0 :=
    neg_neg_of_pos (Real.rpow_pos_of_pos (abs_pos.mpr hCap.ne) _)
  have hPow : 2*m = b⁻¹ := by
    dsimp [m]
    field_simp [hb.ne']
  have hm₀ : 0 < m := by dsimp [m]; positivity
  obtain ⟨hm2,hmn,_⟩ := rr64bW_indexBounds hn hc he.1.le heCap
  change m ≤ (n:ℝ) at hmn
  have hm : 1 ≤ m := by
    have hprod : 2*m*b = 1 := by rw [hPow,inv_mul_cancel₀ hb.ne']
    have ha : 1/2 ≤ α := by linarith only [hShift.2.2.2.1]
    have hble : 2*b ≤ 1 := by dsimp [b]; linarith only [ha]
    linarith only [hprod,mul_le_mul_of_nonneg_left hble hm₀.le]
  refine ⟨hE,hJP,hEnd,hP',fun W hW => ?_,?_⟩
  · obtain ⟨h₁,h₂,h₃,h₄,_,_⟩ := HChart W hW
    exact ⟨h₁,h₂,h₃,h₄⟩
  · intro q hq uC
    have hqJ : q.2 ∈ J := hJP hq
    have hqNeg := hqJ.2.trans_lt hVneg
    have hvEq : v q.2 = negativePowerChart b⁻¹ q.2 := by
      change -(-q.2)^(2*m) = -(-q.2)^b⁻¹
      rw [hPow]
    have hVCap : v (V vCap) = vCap := rrF1ChDef_powerInverse_left hm₀ hCap
    obtain ⟨hjl,hjh,hgl,hgh,hsmall,hderiv⟩ := HChart q.2 hqJ
    have hJet : derivWithin E J q.2 =
        (2*m*|v q.2|^α)*(if t < v q.2 then eps*(2-eps)*
          (partialV R.domain (partialV R.domain R.radius) (t,v q.2) /
            partialV R.domain R.radius (t,v q.2)) else 0) := by
      change derivWithin E J q.2 = (2*m*|v q.2|^α)*
        (if t < v q.2 then eps*(2-eps)*
          (partialV D.domain (partialV D.domain D.radius) (t,v q.2) /
            partialV D.domain D.radius (t,v q.2)) else 0) at hderiv
      rw [hderiv]
      by_cases hside : t < v q.2
      · have hMono := (rrF1ChDef_powerInverseGeometry hm₀).2
        have hRight : v q.2 ≤ vCap :=
          hVCap ▸ hMono.monotoneOn hqNeg hVneg hqJ.2
        rw [ite_eq_left hside,ite_eq_left hside,(rr64b1_coneAnomaly_congr R D hEq _ ⟨hside.le,hRight⟩).2]
      · simp only [ite_eq_right hside]
    have hLaws := HLapse q hq
    obtain ⟨hRawU,hRawUU,hRawV⟩ := HRaw q hq
    have hSigned : |partialV P (fun z => Real.log (O z)) q-derivWithin E J q.2| ≤
        C₀*(|q.2|^(m-1)*|uC|^(-(1/2):ℝ)+|q.1|^(α+1)) := by
      rw [hJet,hvEq]
      rw [add_comm]
      exact (le_add_of_nonneg_right (abs_nonneg _)).trans hRawV
    have hWeight := rr64b1_correctedJetWeight hm hmn hgl hgh (Real.exp_pos _).le hjh
      hC₀.le (by positivity : 0 ≤ |uC|^(-(1/2):ℝ)) (by positivity : 0 ≤ |q.1|^(α+1)) hSigned
    refine ⟨hsmall.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) he.1.le),?_,?_,?_⟩
    · rw [hLaws.2.1]
      exact hRawU.trans (mul_le_mul_of_nonneg_right hC₀C (by positivity))
    · rw [((HPartial ρ hR₁).2 hR₂ q hq).1]
      exact hRawUU.trans (mul_le_mul_of_nonneg_right hC₀C (abs_nonneg _))
    · rw [hLaws.2.2,add_comm]
      exact hWeight.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
end CriticalCollapse.RrChainD
