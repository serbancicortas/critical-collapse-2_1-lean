module

public import CriticalCollapse.Proofs.RrChainB.FirstStripConstructedContract
public import CriticalCollapse.Proofs.EpsChainB.PerturbedIndexWindow
import CriticalCollapse.Proofs.RiiOwnerA.ContinuationSource
import CriticalCollapse.Proofs.RiiOwnerB.C0ClosedSource
import CriticalCollapse.Proofs.RiiOwnerB.C0XClosedSource
import CriticalCollapse.Proofs.RiiOwnerB.SecondScalarClosedSource
import CriticalCollapse.Proofs.RiiOwnerC.ClosedIntegralThird
import CriticalCollapse.Proofs.RiiOwnerB.DuPhiSource
import CriticalCollapse.Proofs.RiiOwnerB.DvPhiClosedSource
import CriticalCollapse.Proofs.RiiGa164.RiiGa
import CriticalCollapse.Proofs.Glim313.Main
import CriticalCollapse.Proofs.RiiAux.DominatedIntervals
import CriticalCollapse.Proofs.RiiAux.BoundaryExtension
import CriticalCollapse.Proofs.RiiOwnerC.ClosedR3
import CriticalCollapse.Proofs.RiiOwnerC.Crunchy1Wiring
import CriticalCollapse.Proofs.RiiAux.IntegratingFactor
import CriticalCollapse.Proofs.RiiX2R.R42B
import CriticalCollapse.Proofs.RiiOwnerA.SmoothSource
import CriticalCollapse.Proofs.Rii283.XiMain
import CriticalCollapse.Proofs.RiiOwnerA.EnergyExports
import CriticalCollapse.Proofs.RiiOwnerA.SourceEnergy
import CriticalCollapse.Proofs.RiiOwnerA.A3Gamma
import CriticalCollapse.Proofs.RiiOwnerA.A4Gamma
import CriticalCollapse.Proofs.RrChainA.ParameterSource
import CriticalCollapse.Proofs.RrChainB.CurveConstructedContract
import CriticalCollapse.Proofs.RrChainB.ChartInheritedRange
import CriticalCollapse.Proofs.RrChainA.SignedRegionILapseSource
import CriticalCollapse.Proofs.RrChainA.RegionIFourthRowsSource
import CriticalCollapse.Proofs.Boot271.Root
import CriticalCollapse.Proofs.FrontierGT.ContinuationData
import CriticalCollapse.Proofs.FrontierGT.ExteriorJacobian

@[expose] public section

namespace CriticalCollapse.FrontierTRERUN

open Set MeasureTheory Geom NCData Elem EpsChainB Gcc258 LocRi191 B0 B0x287 RrChainB
  RrChainC RrChainD DoubleNull GammaCe Prio12 Rrx294 Ri211

/-- Graph node RIIE1-TRERUN (RR64B-CLOSE §0 and §§3–4, C-TRANSFER).
The two scalar energy estimates and the reviewed first-order rows hold on the
negative first strip at its prescribed real index in `[n - 0.02, n]`. The estimates
use the same perturbed data and the inherited outgoing lapse correction, with
constants uniform in the perturbation and its real index. -/
theorem riiE1Trerun_atSourceIndex {n : ℕ} {Λ : ℝ} (hn : 4 ≤ n) (hΛ : Λ < 0) :
    ∃ U > 0, ∃ e > 0, e ≤ 1/16 ∧ ∃ Cγ > 0, ∃ Cd > 0, ∃ Cr > 0, ∃ Cu > 0,
    ∃ lo > 0, ∃ hi > 0, ∃ C > 0, ∃ B > 0,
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
      (n:ℝ)-0.02 ≤ m ∧ m ≤ n ∧
      let β := 2-alphaC d
      let K := (curveCoeffEps c Λ eps)^b
      let S := firstStrip c Λ uIn eps
      let I := regionIEps uIn t c Λ eps
      let X := vCurveEps c Λ eps t
      let P₀ := kM uIn t X
      let a₀ := phiCenterLog d
      ∃ (η : ℝ) (XL : ℝ → ℝ × ℝ × ℝ) (Ωm rm φm : ℝ × ℝ → ℝ),
        MixedData 3 Λ uIn t X η a₀ XL Ωm rm φm ∧
        ∃ dev : BackwardDevelopment 2 Λ P₀ (dataM uIn t X)
          centerLine a₀ (fun p => Real.exp (mixedDatum t a₀ XL p).2.1)
          (fun p => (mixedDatum t a₀ XL p).1) (fun p => (mixedDatum t a₀ XL p).2.2),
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
        I ⊆ D ∧ S ⊆ D ∧
        HasCenterData I a₀ Ω r φ ∧
        (∀ v, (t,v) ∈ I → r (t,v) = rb (toUV n (t,v)) ∧
          φ (t,v) = (1-eps)*φb (toUV n (t,v))) ∧
        (∀ p ∈ S,
          ((∫ W in VC p.1..(F p).2, (g (p.1,W))^2) +
            (∫ z in Q (F p), |z.1|⁻¹*(g z)^2 ∂(volume.prod volume)) ≤
            (1/2)*|p.1|^(RiiEps.energyOne m)) ∧
          ((∫ x in p.1..uC (F p).2, |x|^a*(f (x,(F p).2))^2) ≤
            (1/2)*|p.1|^(RiiEps.energyTwo m)) ∧
          |γ p/gammaA d Λ p-1| ≤ Cγ*|p.1|^β ∧
          (∃ e, |e| ≤ Cd*|p.1|^β ∧ partialV D r p = dvRA d Λ p*(1+e)) ∧
          |r p-|p.1|/2| ≤ Cr*|p.1|^(a+2) ∧ |partialU D r p+1/2| ≤ Cu*|p.1|^2) ∧
        (∀ q ∈ T,
          let X := |q.1|
          let W := (|q.2|^(2*m-1)*X^(-a)+X^(2:ℝ))⁻¹
          let Y := X^(a+2)+|q.2|^(2*m-1)
          (lo*W ≤ L q/partialV T R q ∧ L q/partialV T R q ≤ hi*W) ∧
          (lo*Y ≤ partialV T R q ∧ partialV T R q ≤ hi*Y) ∧
          lo*X^a ≤ L q ∧ L q ≤ hi*X^a) ∧
        (∀ q ∈ T,
          abs (partialU T (φ ∘ w) q-d/|q.1|) ≤ C*|q.1|^(1-a*(a+1)) ∧
          |partialV T (φ ∘ w) q| ≤ C*(|q.2|^(m-1)*|q.1|^(-(1/2):ℝ)+|q.1|^(a+1)) ∧
          |partialU T (partialV T (φ ∘ w)) q| ≤ C*(|q.2|^(m-1)*|q.1|^(-(3/2):ℝ)+|q.1|^a) ∧
          |partialU T (fun z => Real.log (L z)) q| ≤ C*|q.1|^(-1:ℝ) ∧
          |partialU T (partialU T R) q| ≤ C*|q.1|) ∧
        ∃ source : NonCollapsingSolutionData t (epsilonSeam c Λ eps) eps Λ,
        ∃ z < firstStripPowerV c eps t,
          let Vend := firstStripPowerV c eps (epsilonSeam c Λ eps)
          let J := Icc z Vend
          let H₀ := fun v => eps*(2-eps)*Real.log (2*partialV source.domain source.radius (t,v))
          let H := fun W => if firstStripPowerV c eps t < W then H₀ (outgoingPowerInverse m W)
            else H₀ (outgoingPowerInverse m (firstStripPowerV c eps t))
          let χ := renormalizedV H Vend
          let Fhat := fun q : ℝ × ℝ => (q.1,χ q.2)
          let That := Fhat '' T
          let inv := Function.invFunOn χ J
          let wHat := fun q : ℝ × ℝ => (q.1,inv q.2)
          let rHat := R ∘ wHat
          let φHat := (φ ∘ w) ∘ wHat
          let LHat := fun q => L (wHat q)*Real.exp (-H (inv q.2))
          let ψHat := ψ ∘ wHat
          let fHat := partialU That ψHat
          let gHat := partialV That ψHat
          let clean := fun q : ℝ × ℝ => partialV T (fun y => Real.log (L y)) q - derivWithin H J q.2
          (∀ v ∈ Icc t (epsilonSeam c Λ eps), source.radius (t,v) = r (t,v)) ∧
          MapsTo Prod.snd T J ∧
          ∀ q ∈ T,
            let qc := (uC q.2,q.2)
            let qHat := Fhat q
            let qcHat := Fhat qc
            let VHat := |qHat.2|
            let Uq := |q.1|
            let Uc := |qc.1|
            let QHat := {y : ℝ × ℝ | y.1 ∈ Icc q.1 qc.1 ∧ y.2 ∈ Icc (χ (VC y.1)) qHat.2}
            let W := (VHat^(2*m-1)*Uq^(-a)+Uq^(2:ℝ))⁻¹
            let Y := Uq^(a+2)+VHat^(2*m-1)
            let lo' := lo/(2*(2:ℝ)^(2*(n:ℝ)))
            let hi' := 2*(2:ℝ)^(2*(n:ℝ))*hi
            let B' := 2*B*(2:ℝ)^(n:ℝ)
            ((∫ V in χ (VC q.1)..qHat.2, (gHat (q.1,V))^2) +
              (∫ y in QHat, |y.1|⁻¹*(gHat y)^2 ∂(volume.prod volume))) ≤ Uq^(RiiEps.energyOne m) ∧
            (∫ x in q.1..qc.1, |x|^a*(fHat (x,qHat.2))^2) ≤ Uq^(RiiEps.energyTwo m) ∧
            |rHat qHat-Uq/2| ≤ Cr*Uq^(a+2) ∧
            |partialU That rHat qHat+1/2| ≤ Cu*Uq^2 ∧
            (lo'*W ≤ LHat qHat/partialV That rHat qHat ∧ LHat qHat/partialV That rHat qHat ≤ hi'*W) ∧
            (lo'*Y ≤ partialV That rHat qHat ∧ partialV That rHat qHat ≤ hi'*Y) ∧
            (lo'*Uq^a ≤ LHat qHat ∧ LHat qHat ≤ hi'*Uq^a) ∧
            abs (partialU That φHat qHat-d/Uq) ≤ C*Uq^(1-a*(a+1)) ∧
            |partialV That φHat qHat| ≤ B'*(VHat^(m-1)*Uq^(-(1/2):ℝ)+Uq^(a+1)) ∧
            |partialU That (partialV That φHat) qHat| ≤ B'*(VHat^(m-1)*Uq^(-(3/2):ℝ)+Uq^a) ∧
            |partialU That (fun y => Real.log (LHat y)) qHat| ≤ C*Uq^(-1:ℝ) ∧
            |partialU That (partialU That rHat) qHat| ≤ C*Uq ∧
            |partialV That (fun y => Real.log (LHat y)) qHat|+
              |partialV That (fun y => Real.log (LHat y)) qcHat| ≤
              B'*(Uq^(a+1)+VHat^(m-1)*Uc^(-(1/2):ℝ)) ∧
            |clean q|+|clean qc| ≤ B*(Uq^(a+1)+|q.2|^(m-1)*Uc^(-(1/2):ℝ)) := by
  have hnR : (4:ℝ) ≤ n := by exact_mod_cast hn
  have hc : b0c n ^ 2 = 1-1/(2*(n:ℝ)) := by
    rw [b0c_sq_eq n hn]
    field_simp
  obtain ⟨E,hE,_,HE⟩ := firstStrip_perturbedIndexWindow (n:ℝ) hnR
  obtain ⟨U,hU,e,he,he₁,Cγ,hCγ,Cd,hCd,Cr,hCr,Cu,hCu,lo,hlo,hi,hhi,C,hC,B,hB,_,_,H⟩ :=
    rr64B1_constructedSourceContract hn hΛ 1 zero_le_one
  refine ⟨U,hU,min e E,lt_min he hE,(min_le_left _ _).trans he₁,
    Cγ,hCγ,Cd,hCd,Cr,hCr,Cu,hCu,lo,hlo,hi,hhi,C,hC,B,hB,?_⟩
  intro uIn hu V0 hV0 Ωb rb φb hSol hCentre eps hε c t d a b m
  have hεE : eps ∈ Icc 0 E :=
    ⟨hε.1.le,hε.2.le.trans ((min_le_left _ _).trans (min_le_right _ _))⟩
  have hεe : eps ∈ Ioo 0 (min e (eps1 uIn)) :=
    ⟨hε.1,hε.2.trans_le (min_le_min (min_le_left _ _) le_rfl)⟩
  obtain ⟨_,_,hmₗ,hmᵤ,_⟩ := HE c hc eps hεE
  obtain ⟨η, XL, Ωm, rm, φm, hMixed, dev, _, _, hID, hCentreI, hCone, _, hSD, _, _,
    hPowerRows, _, hMetric, hPointwise, source, z, hz, _, hSourceI, _, hSourceR, _, _,
    hMap, _, _, _, hCorrectedRows⟩ :=
    H uIn hu V0 hV0 Ωb rb φb hSol hCentre eps hεe
  have hSolution : IsDoubleNullSolution 2 Λ dev.domain dev.lapse dev.radius dev.scalar := by
    obtain ⟨_, hDiff, hΩ, hr, hφ, hPos, hEquations⟩ := dev.solution
    exact ⟨le_rfl, hDiff, hΩ.of_le (by norm_num), hr.of_le (by norm_num),
      hφ.of_le (by norm_num), hPos, hEquations⟩
  refine ⟨hmₗ, hmᵤ, η, XL, Ωm, rm, φm, hMixed, { dev with solution := hSolution },
    hID, hSD, hCentreI, hCone,
    hPowerRows, hMetric, hPointwise, source, z, hz, ?_, hMap, ?_⟩
  · intro v hv
    exact (source.radius_data v hv).symm.trans
      (hSourceR (hSourceI ▸ source.coneEps v hv)).symm
  · intro q hq
    obtain ⟨hA1, hA2, hr, hru, hγ, hrV, hΩ, hφu, hφV, hφuV, hΩu, hruu, hΩV, hClean, _⟩ :=
      hCorrectedRows q hq
    exact ⟨hA1, hA2, hr, hru, hγ, hrV, hΩ, hφu, hφV, hφuV, hΩu, hruu, hΩV, hClean⟩

end CriticalCollapse.FrontierTRERUN
