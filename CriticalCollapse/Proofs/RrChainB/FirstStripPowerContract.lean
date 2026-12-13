module

public import CriticalCollapse.Proofs.RrChainB.FirstStripPrescribedBootstrap
public import CriticalCollapse.Proofs.RrChainB.FirstStripAmbientMetric

@[expose] public section
namespace CriticalCollapse.RrChainB
open Set MeasureTheory Geom NCData Elem EpsChainB Gcc258 LocRi191 B0 B0x287 RrChainC

/-- Graph node RR-64-B1 (B1-A1 through B1-C0), RR-64-B §3.2–3.5:
the prescribed strip satisfies both energy estimates, both relative
bootstrap estimates and all metric bounds in the original power chart. -/
theorem rr64B1_prescribedPowerMetricAndEnergy {n : ℕ} {Λ : ℝ} (hn : 4 ≤ n) (hΛ : Λ < 0) :
    ∃ U > 0, ∃ e > 0, e ≤ 1/16 ∧ ∃ Cγ > 0, ∃ Cd > 0, ∃ Cr > 0, ∃ Cu > 0,
    ∃ lo > 0, ∃ hi > 0,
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
        ∀ q ∈ T,
          let X := |q.1|
          let W := (|q.2|^(2*m-1)*X^(-a)+X^(2:ℝ))⁻¹
          let Y := X^(a+2)+|q.2|^(2*m-1)
          (lo*W ≤ L q/partialV T R q ∧ L q/partialV T R q ≤ hi*W) ∧
          (lo*Y ≤ partialV T R q ∧ partialV T R q ≤ hi*Y) ∧
          lo*X^a ≤ L q ∧ L q ≤ hi*X^a := by
  obtain ⟨US,hUS,e,he,he16,Cγ,hCγ,Cd,hCd,Cr,hCr,Cu,hCu,HS⟩ :=
    rr64B1_prescribedExistenceAndBootstrap hn hΛ
  obtain ⟨UM,hUM,lo,hlo,hi,hhi,HM⟩ := rr64B1_ambientPowerMetric hn hΛ Cγ Cd hCγ.le hCd.le
  let U := min US UM
  refine ⟨U,lt_min hUS hUM,e,he,he16,Cγ,hCγ,Cd,hCd,Cr,hCr,Cu,hCu,lo,hlo,hi,hhi,?_⟩
  intro uIn hu V0 hV0 Ωb rb φb hSb hCb eps heps c t d a b m β K S I X P₀ a₀
  have huS : uIn ∈ Ico (-US) 0 := ⟨(neg_le_neg (min_le_left _ _)).trans hu.1,hu.2⟩
  have huM : uIn ∈ Ico (-UM) 0 := ⟨(neg_le_neg (min_le_right _ _)).trans hu.1,hu.2⟩
  have heps16 : eps ∈ Ioc (0:ℝ) (1/16) :=
    ⟨heps.1,(heps.2.trans_le (min_le_left _ _)).le.trans he16⟩
  obtain ⟨η,XL,Ωm,rm,φm,hMix,dev,hMax,hI,hID,hCI,hData,hCover,hSD,hStrip,hPower,hRows⟩ :=
    HS uIn huS V0 hV0 Ωb rb φb hSb hCb eps heps
  have hc := b0c_sq_eq n hn
  obtain ⟨hc₀,hc₁⟩ := RrChainA.rrP_sourceParameterBounds hn hc
  have hShift := Rrx294.rrP_parameterShifts hc₀ hc₁ heps16.1.le heps16.2
  have hd : d ≠ 0 := sq_pos_iff.mp ((by norm_num : (0:ℝ) < 3/4).trans hShift.2.2.2.1)
  have ha : a < 1 := hShift.2.2.2.2.1.trans_lt hc₁
  refine ⟨η,XL,Ωm,rm,φm,hMix,dev,hMax,hI,hID,hCI,hData,hCover,hSD,hStrip,hPower,hRows,?_,?_⟩
  · intro p hp
    have hn := firstStrip_negativeOutgoing hΛ heps.1 hd p hp
    have hw : (p.1,negativePowerChart b⁻¹ (negativePowerChart b p.2)) = p := by
      exact Prod.ext rfl (negativePowerChart_inverse (sub_pos.mpr ha).ne' hn)
    have hR := dev.solution.2.2.2.1.differentiableOn (by norm_num) p (hSD hp)
    refine ⟨congrArg dev.radius hw,?_⟩
    have hU := (firstStripPower_partials (f := dev.radius) hΛ heps.1 hd ha hStrip p hp
      (hR.mono hSD)).1
    exact hU.trans (Model2.partialU_subset hSD hStrip.2.1 hp hR)
  exact HM c (b0c_sq_eq n hn) uIn huM eps heps16 dev.domain hSD dev.lapse dev.radius dev.scalar
    dev.solution hStrip (fun p hp => ⟨(hRows p hp).2.2.1,(hRows p hp).2.2.2.1⟩)

end CriticalCollapse.RrChainB
