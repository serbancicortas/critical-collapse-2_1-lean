module

public import CriticalCollapse.Proofs.RrChainB.FirstStripPowerContract
public import CriticalCollapse.Proofs.RrChainB.FirstStripPowerPointwiseEnergy
public import CriticalCollapse.Proofs.RrChainB.FirstStripStandingCurveJets
public import CriticalCollapse.Proofs.RrChainB.FirstStripPointwiseGeometry
public import CriticalCollapse.Proofs.RrChainC.FirstStripPrescribedApproximateGradient

@[expose] public section

namespace CriticalCollapse.RrChainB

open Set MeasureTheory Geom NCData Elem EpsChainB Gcc258 LocRi191 B0 B0x287 RrChainC

/-- RR-64-B1 (B1-A1 through B1-C0, B1-φ, B1-Ωu, B1-uu),
RR64B-CLOSE §§3–4. The prescribed development satisfies the power-chart
energy and metric bounds and the scalar and incoming pointwise rows.
The matching-data constant A stands before the chosen cutoffs. -/
theorem rr64B1_prescribedPowerPointwise {n : ℕ} {Λ : ℝ} (hn : 4 ≤ n) (hΛ : Λ < 0)
    (A : ℝ) (hA : 0 ≤ A) :
    ∃ U > 0, ∃ e > 0, e ≤ 1/16 ∧ ∃ Cγ > 0, ∃ Cd > 0, ∃ Cr > 0, ∃ Cu > 0,
    ∃ lo > 0, ∃ hi > 0, ∃ C > 0,
    ∀ uIn ∈ Ico (-U) 0, ∀ V0 > 0,
    ∀ Ωb rb φb : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 3 Λ (b0P n uIn V0) Ωb rb φb →
      HasCenterData (b0D uIn) (phiCenterLog (b0c n))
        (paperLapse n Ωb) (fun p => rb (toUV n p)) (fun p => φb (toUV n p)) →
    ∀ eps ∈ Ioo (0:ℝ) (min e (eps1 uIn)),
      let c := b0c n
      let t := uEps eps
      let d := cEps c eps
      let a := d^2
      let b := 1-a
      let m := 1/(2*b)
      let β := 2-alphaC d
      let K := (curveCoeffEps c Λ eps)^b
      let S := firstStrip c Λ uIn eps
      let I := regionIEps uIn t c Λ eps
      let X := vCurveEps c Λ eps t
      let P₀ := kM uIn t X
      let a₀ := phiCenterLog d
      ∃ (η : ℝ) (XL : ℝ → ℝ × ℝ × ℝ) (Ωm rm φm : ℝ × ℝ → ℝ),
        MixedData 3 Λ uIn t X η a₀ XL Ωm rm φm ∧
        ∃ dev : BackwardDevelopment 3 Λ P₀ (dataM uIn t X)
          centerLine a₀ (fun p => Real.exp (mixedDatum t a₀ XL p).2.1)
          (fun p => (mixedDatum t a₀ XL p).1) (fun p => (mixedDatum t a₀ XL p).2.2),
          IsMaximalBackwardDevelopment dev ∧
        let D := dev.domain
        let Ω := dev.lapse
        let r := dev.radius
        let φ := dev.scalar
        let F := fun q : ℝ × ℝ => (q.1,negativePowerChart b q.2)
        let T := F '' S
        let VC := fun x : ℝ => -(K*|x|^β)
        let uC := fun W : ℝ => -(|W|/K)^(1/β)
        let Q := fun p : ℝ × ℝ =>
          {q : ℝ × ℝ | q.1 ∈ Icc p.1 (uC p.2) ∧ VC q.1 ≤ q.2 ∧ q.2 ≤ p.2}
        let w := fun q : ℝ × ℝ => (q.1,negativePowerChart b⁻¹ q.2)
        let θ := fun v => Real.sqrt (r (uCurve d Λ v,v)) *
          partialV D φ (uCurve d Λ v,v) / partialV D r (uCurve d Λ v,v)
        let φC := fun u => φ (u,vCurve d Λ u)
        let Φ := phiA d Λ θ φC ∘ w
        let ψ := fun q => φ (w q)-Φ q
        let f := partialU T ψ
        let g := partialV T ψ
        let R := r ∘ w
        let L := fun q => Ω (w q)/(b*(-(w q).2)^(b-1))
        let γ := Model2.renormLapse D Ω r
        UniqueDiffOn ℝ I ∧ I ⊆ D ∧
        HasCenterData I a₀ Ω r φ ∧
        (∀ v, (t,v) ∈ I → r (t,v) = rb (toUV n (t,v)) ∧
          φ (t,v) = (1-eps)*φb (toUV n (t,v))) ∧
        P₀ ⊆ D ∧ S ⊆ D ∧ IsDoubleNullSolution 3 Λ S Ω r φ ∧
        IsDoubleNullSolution 3 Λ T (fun p => Ω (w p)/(b*(-(w p).2)^(b-1)))
          (r ∘ w) (φ ∘ w) ∧
        (∀ p ∈ S,
          ((∫ W in VC p.1..(F p).2, (g (p.1,W))^2) +
            (∫ z in Q (F p), |z.1|⁻¹*(g z)^2 ∂(volume.prod volume)) ≤
            (1/2)*|p.1|^(RiiEps.energyOne m)) ∧
          ((∫ x in p.1..uC (F p).2, |x|^a*(f (x,(F p).2))^2) ≤
            (1/2)*|p.1|^(RiiEps.energyTwo m)) ∧
          |γ p/gammaA d Λ p-1| ≤ Cγ*|p.1|^β ∧
          (∃ e, |e| ≤ Cd*|p.1|^β ∧ partialV D r p = dvRA d Λ p*(1+e)) ∧
          |r p-|p.1|/2| ≤ Cr*|p.1|^(a+2) ∧ |partialU D r p+1/2| ≤ Cu*|p.1|^2) ∧
        (∀ p ∈ S,
          R (F p) = r p ∧ partialU T R (F p) = partialU D r p) ∧
        (∀ q ∈ T,
          let X := |q.1|
          let W := (|q.2|^(2*m-1)*X^(-a)+X^(2:ℝ))⁻¹
          let Y := X^(a+2)+|q.2|^(2*m-1)
          (lo*W ≤ L q/partialV T R q ∧ L q/partialV T R q ≤ hi*W) ∧
          (lo*Y ≤ partialV T R q ∧ partialV T R q ≤ hi*Y) ∧
          lo*X^a ≤ L q ∧ L q ≤ hi*X^a) ∧
        ∀ q ∈ T,
          abs (partialU T (φ ∘ w) q-d/|q.1|) ≤ C*|q.1|^(1-a*(a+1)) ∧
          |partialV T (φ ∘ w) q| ≤ C*(|q.2|^(m-1)*|q.1|^(-(1/2):ℝ)+|q.1|^(a+1)) ∧
          |partialU T (partialV T (φ ∘ w)) q| ≤ C*(|q.2|^(m-1)*|q.1|^(-(3/2):ℝ)+|q.1|^a) ∧
          |partialU T (fun z => Real.log (L z)) q| ≤ C*|q.1|^(-1:ℝ) ∧
          |partialU T (partialU T R) q| ≤ C*|q.1| := by
  obtain ⟨UP,hUP,eP,heP,he16,Cγ,hCγ,Cd,hCd,Cr,hCr,Cu,hCu,lo,hlo,hi,hhi,HP⟩ :=
    rr64B1_prescribedPowerMetricAndEnergy hn hΛ
  obtain ⟨UG,hUG,eG,heG,M,hM,HG⟩ := rr64b1_prescribedApproximateGradient hn hΛ
  obtain ⟨UJ,hUJ,eJ,heJ,J,hJ,HJ⟩ := rr64B1_standingCurveJetsInPowerChart hn hΛ
  obtain ⟨UR,hUR,hUR₁,HR⟩ := rr64B1_pointwiseRadiusComparisons hCr.le hCu.le
  let U := min (1/2) (min UP (min UG (min UJ UR)))
  let e := min eP (min eG eJ)
  let B := max A J
  let Cr' := max Cr hi
  obtain ⟨C,hC,HC⟩ := rr64B1_pointwiseFromPowerEnergy (b0c n) Λ B M Cr' hi hΛ
    (hA.trans (le_max_left _ _)) hM.le (hCr.le.trans (le_max_left _ _)) hhi.le
  refine ⟨U,lt_min (by norm_num) (lt_min hUP (lt_min hUG (lt_min hUJ hUR))),
    e,lt_min heP (lt_min heG heJ),(min_le_left _ _).trans he16,
    Cγ,hCγ,Cd,hCd,Cr,hCr,Cu,hCu,lo,hlo,hi,hhi,C,hC,?_⟩
  intro uIn hu V0 hV0 Ωb rb φb hSb hCb eps he c t d a b m β K S I X P₀ a₀
  have hCut (W : ℝ) (hW : U ≤ W) : uIn ∈ Ico (-W) 0 :=
    ⟨(neg_le_neg hW).trans hu.1,hu.2⟩
  have hEps (W : ℝ) (hW : e ≤ W) : eps ∈ Ioo (0:ℝ) (min W (eps1 uIn)) :=
    ⟨he.1,he.2.trans_le (min_le_min hW le_rfl)⟩
  have hTail : U ≤ min UP (min UG (min UJ UR)) := min_le_right _ _
  have hPcut : U ≤ UP := hTail.trans (min_le_left _ _)
  have hGcut : U ≤ UG := hTail.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hJcut : U ≤ UJ := hTail.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hRcut : U ≤ UR := hTail.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hIn : uIn < t := ((bn01_between_iff hu.2
    (by linarith only [hu.1,min_le_left (1/2:ℝ) (min UP (min UG (min UJ UR)))]) he.1).mpr
    (he.2.trans_le (min_le_right _ _))).1
  have hu1 : -1 ≤ uIn := by
    linarith only [hu.1,min_le_left (1/2:ℝ) (min UP (min UG (min UJ UR)))]
  have heP' := hEps eP (min_le_left _ _)
  have heG' := hEps eG ((min_le_right _ _).trans (min_le_left _ _))
  have heJ' := hEps eJ ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨η,XL,Ωm,rm,φm,hMix,dev,hMax,hI,hID,hCI,hData,hCover,hSD,hStrip,hPower,hRows,hRad,hMetric⟩ :=
    HP uIn (hCut UP hPcut) V0 hV0 Ωb rb φb hSb hCb eps heP'
  refine ⟨η,XL,Ωm,rm,φm,hMix,dev,hMax,hI,hID,hCI,hData,hCover,hSD,hStrip,hPower,hRows,hRad,hMetric,?_⟩
  let D := dev.domain
  let Ω := dev.lapse
  let r := dev.radius
  let φ := dev.scalar
  let F := fun q : ℝ × ℝ => (q.1,negativePowerChart b q.2)
  let T := F '' S
  let w := fun q : ℝ × ℝ => (q.1,negativePowerChart b⁻¹ q.2)
  let θ := fun v => Real.sqrt (r (uCurve d Λ v,v)) *
    partialV D φ (uCurve d Λ v,v) / partialV D r (uCurve d Λ v,v)
  let φC := fun u => φ (u,vCurve d Λ u)
  let Φ := phiA d Λ θ φC ∘ w
  let R := r ∘ w
  let L := fun q => Ω (w q)/(b*(-(w q).2)^(b-1))
  have ha16 := heP'.2.le.trans ((min_le_left _ _).trans he16)
  obtain ⟨hc₀,hc₁⟩ := RrChainA.rrP_sourceParameterBounds hn (b0c_sq_eq n hn)
  have hShift := Rrx294.rrP_parameterShifts hc₀ hc₁ he.1.le ha16
  have ha₀ : 3/4 ≤ a := hShift.2.2.2.1.le
  have ha₁ : a < 1 := hShift.2.2.2.2.1.trans_lt hc₁
  obtain ⟨hΦ,hGrad⟩ := HG uIn (hCut UG hGcut) V0 hV0 Ωb rb φb hSb hCb eps heG'
    hIn hI hID dev.solution hCI hData T subset_rfl hPower.2.1
  have hJets := HJ uIn (hCut UJ hJcut) V0 hV0 Ωb rb φb hSb hCb eps heJ'
    dev.solution hI hID hStrip hSD hCI hData
  have hGeom (q : ℝ × ℝ) (hq : q ∈ T) :
      |q.1|/4 ≤ R q ∧ R q ≤ |q.1| ∧ |R q-|q.1|/2| ≤ Cr'*|q.1|^(a+2) ∧
      |partialU T R q| ≤ 1 ∧
      |partialV T R q| ≤ Cr'*(|q.1|^(a+2)+|q.2|^(2*m-1)) ∧ |L q| ≤ hi*|q.1|^a := by
    have hMetr := hMetric q hq
    obtain ⟨p,hp,rfl⟩ := hq
    have hp₀ : p.1 < 0 := hp.1.2.1.trans_lt (uEps_neg he.1)
    have hpU : |p.1| ≤ UR := by rw [abs_of_neg hp₀]; linarith only [hp.1.1,hu.1,hRcut]
    have hRrow := (hRows p hp).2.2.2.2
    obtain ⟨hR,hRU⟩ := hRad p hp
    change R (F p) = r p at hR
    change partialU T R (F p) = partialU D r p at hRU
    have ⟨hLo,hHi,hSlope⟩ := HR (abs_pos.mpr hp₀.ne) hpU (sq_nonneg d) hRrow.1 hRrow.2
    refine ⟨?_,?_,?_,?_,?_,?_⟩
    · change |p.1|/4 ≤ R (F p)
      rw [hR]
      exact hLo
    · change R (F p) ≤ |p.1|
      rw [hR]
      exact hHi
    · change |R (F p)-|p.1|/2| ≤ Cr'*|p.1|^(a+2)
      rw [hR]
      exact hRrow.1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    · change |partialU T R (F p)| ≤ 1
      rw [hRU]
      exact hSlope
    · have hNonneg : 0 ≤ partialV T R (F p) :=
        (show 0 ≤ lo*(|(F p).1|^(a+2)+|(F p).2|^(2*m-1)) by positivity).trans hMetr.2.1.1
      rw [abs_of_nonneg hNonneg]
      exact (hMetr.2.1.2).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
    · rw [abs_of_pos (hPower.2.2.2.2.2.1 (F p) ⟨p,hp,rfl⟩)]
      exact hMetr.2.2.2
  let VC := fun x : ℝ => -(K*|x|^β)
  let uC := fun W : ℝ => -(|W|/K)^(1/β)
  let Q := fun p : ℝ × ℝ =>
    {q : ℝ × ℝ | q.1 ∈ Icc p.1 (uC p.2) ∧ VC q.1 ≤ q.2 ∧ q.2 ≤ p.2}
  let g := partialV T ((φ ∘ w)-Φ)
  have hEnergy (q : ℝ × ℝ) (hq : q ∈ T) :
      ((∫ V in VC q.1..q.2, (g (q.1,V))^2) +
        (∫ z in Q q, |z.1|⁻¹*(g z)^2 ∂(volume.prod volume))) ≤
          (1/2)*|q.1|^(RiiEps.energyOne m) := by
    obtain ⟨p,hp,rfl⟩ := hq
    exact (hRows p hp).1
  apply HC (eps := eps) (uIn := uIn) he.1 hu1 hIn ha₀ ha₁ L R (φ ∘ w) Φ
    hPower hΦ hEnergy hGeom (fun q hq => (hGrad q hq).2)
  intro u hu'
  obtain ⟨_,hUφ,hVφ,hL,hR⟩ := hJets u hu'
  have hBJ : J ≤ B := le_max_right _ _
  exact ⟨hUφ.trans (mul_le_mul_of_nonneg_right hBJ (by positivity)),
    hVφ.trans (mul_le_mul_of_nonneg_right hBJ (by positivity)),
    hL.trans (mul_le_mul_of_nonneg_right hBJ (by positivity)),
    hR.trans (mul_le_mul_of_nonneg_right hBJ (abs_nonneg _))⟩

end CriticalCollapse.RrChainB
