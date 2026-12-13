module

public import CriticalCollapse.Proofs.RrChainB.FirstStripConstructedContract
public import CriticalCollapse.Proofs.FrontierSIDES.Source
public import CriticalCollapse.Proofs.RrChainC.Bondi
public import CriticalCollapse.Proofs.BondiConv2.Formulas

@[expose] public section

namespace CriticalCollapse.Skel

open Set Filter MeasureTheory Geom NCData Elem EpsChainB Gcc258 LocRi191 B0 B0x287 RrChainC
  RrChainD DoubleNull GammaCe Prio12 Rrx294 Ri211 RrChainB GarfEight
open scoped Topology

set_option autoImplicit false

/-- The first-strip rerun of Proposition 4.1 on the prescribed development.
The two energies and size estimates precede the corrected C23 estimates and seam identities. -/
def RR_64_B : Prop :=
  ∀ (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0),
    let hRR64B1 := rr64B1_constructedSourceContract hn hΛ 0 le_rfl
    let U1 := hRR64B1.choose
    let e1 := hRR64B1.choose_spec.2.choose
    let hSIDES := FrontierSIDES.rr64b2Sides_source hn hΛ
    let eta : ℝ := (6 * (n : ℝ) - 1) / (320 * (n : ℝ)^2)
    let hSIDESeta := hSIDES.choose_spec.2 eta (by
      have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
      have hnPos : (0 : ℝ) < n := by linarith
      have hnum : 0 < 6 * (n : ℝ) - 1 := by linarith
      refine ⟨div_pos hnum (by positivity), div_le_div_of_nonneg_left hnum.le (by positivity) ?_⟩
      nlinarith [sq_nonneg (n : ℝ)])
    let US := hSIDESeta.choose
    let eS := hSIDESeta.choose_spec.2.choose
    let U2 := min U1 US
    let e2 := min (min e1 eS) (1 / 3184 : ℝ)
    ∃ η₀ > 0, ∀ η ∈ Ioc (0 : ℝ) η₀,
    ∃ U > 0, ∃ e > 0, e ≤ 1 / (200 * (n : ℝ)^2) ∧ ∃ C₂₃ > 0, ∃ Cγ > 0, ∃ Cd > 0, ∃ Cr > 0, ∃ Cu > 0,
    ∃ lo > 0, ∃ hi > 0, ∃ C > 0, ∃ B > 0, ∃ J₀ > 0,
    ∀ uIn ∈ Ico (-(min U U2)) 0, ∀ V0 > 0,
    ∀ Ωb rb φb : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 3 Λ (b0P n uIn V0) Ωb rb φb →
      HasCenterData (b0D uIn) (phiCenterLog (b0c n))
        (paperLapse n Ωb) (fun p => rb (toUV n p)) (fun p => φb (toUV n p)) →
    ∀ eps ∈ Ioo (0:ℝ) (min (min e e2) (eps1 uIn)),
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
      ContDiffOn ℝ ⊤ (firstStripPowerV c eps) (Iio 0) ∧
      (∀ p ∈ S, firstStripPowerV c eps p.2 < 0) ∧
      let P₀ := kM uIn t X
      let a₀ := phiCenterLog d
      ∃ (ηMixed : ℝ) (XL : ℝ → ℝ × ℝ × ℝ) (Ωm rm φm : ℝ × ℝ → ℝ),
        MixedData 3 Λ uIn t X ηMixed a₀ XL Ωm rm φm ∧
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
        P₀ ⊆ D ∧ S ⊆ D ∧ IsDoubleNullSolution 2 Λ (I ∪ S) Ω r φ ∧
        IsDoubleNullSolution 3 Λ S Ω r φ ∧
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
          source.domain = regionK (c^2) (curveCoeffEps c Λ 0) uIn ∧
          source.domainEps = I ∧ EqOn Ω source.OmegaEpsSq I ∧ EqOn r source.radiusEps I ∧
          EqOn φ source.phiEps I ∧
          ContDiffOn ℝ 1 H J ∧ MapsTo Prod.snd T J ∧ UniqueDiffOn ℝ That ∧ χ Vend = Vend ∧
          (∀ W ∈ J, |H W| ≤ Real.log 2 ∧ |derivWithin H J W| ≤ J₀*eps) ∧
          (∀ q ∈ T,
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
            |clean q|+|clean qc| ≤ B*(Uq^(a+1)+|q.2|^(m-1)*Uc^(-(1/2):ℝ)) ∧
            partialV T (fun y => Real.log (L y)) q =
              Real.exp (H q.2)*partialV That (fun y => Real.log (LHat y)) qHat + derivWithin H J q.2) ∧
          let seam := firstStripPowerV c eps t
          let left := (Fhat ∘ F) '' (S ∩ Prod.snd ⁻¹' Iic t)
          let right := (Fhat ∘ F) '' (S ∩ Prod.snd ⁻¹' Ici t)
          let leftOpen := (Fhat ∘ F) '' (S ∩ Prod.snd ⁻¹' Iio t)
          let rightOpen := (Fhat ∘ F) '' (S ∩ Prod.snd ⁻¹' Ioi t)
          let logHat := fun p => Real.log (LHat p)
          let logPower := fun q => Real.log (L q)
          let scalar := φ ∘ w
          let g := fun q : ℝ × ℝ => Real.exp (-H q.2)
          let j := fun q : ℝ × ℝ => derivWithin H J q.2
          let Q := fun f q => g q^2 * (partialV T (partialV T f) q - j q * partialV T f q)
          let dV := fun f q => g q * partialV T f q
          let radius₂ := Q R
          let scalar₂ := fun q => Real.sqrt (R q) * Q scalar q
          let scalarMixed := Q (partialU T scalar)
          let lapseMixed₁ := dV (partialU T logPower)
          let radiusMixed₁ := dV (partialU T (partialU T R))
          let radiusMixed₂ := Q (partialU T R)
          let lapseMixed₂ := Q (partialU T logPower)
          let c23 := fun q : ℝ × ℝ =>
            let p := Fhat q
            let U := |p.1|
            let W := |p.2|
            let UC := |uC q.2|
            |radius₂ q| ≤ C₂₃ * (U^(2*a+3) + U^(a+2)*W^(m-1)*UC^(-(1/2):ℝ) + W^(2*m-2)) ∧
            |scalar₂ q| ≤ C₂₃ * (W^(m-2) + U^(2*a+5/2)) ∧
            |scalarMixed q| ≤ C₂₃ * (U^(-(3/2):ℝ)*W^(m-2) + U^(2*a+1)) ∧
            |lapseMixed₁ q| ≤ C₂₃ * (U^a + W^(m-1)*U^(-(3/2):ℝ)) ∧
            |radiusMixed₁ q| ≤ C₂₃ * U^a ∧
            |radiusMixed₂ q| ≤ C₂₃ * (U^(2*a+2) + U^(a+1)*W^(m-1)*UC^(-(1/2):ℝ)) ∧
            |lapseMixed₂ q| ≤ C₂₃ * (U^(2*a+1) + U^(-(3/2):ℝ)*W^(m-2))
          let closedRows := fun (side : Set (ℝ × ℝ)) (q : ℝ × ℝ) =>
            let p := Fhat q
            let U := |p.1|
            let W := |p.2|
            let UC := |uC q.2|
            let v := partialV side
            |v (v logHat) p| ≤ C₂₃ * (U^(2*a+2) + W^(m-2)*UC^(-(1/2):ℝ)) ∧
            |v (v (v rHat)) p| ≤ C₂₃ * (U^(3*a+4) + U^(a+2)*W^(m-2)*UC^(-(1/2):ℝ) + W^(2*m-3)) ∧
            |Real.sqrt (rHat p)*v (v (v φHat)) p| ≤
              C₂₃ * (U^(3*a+7/2) + W^(m-3) + W^(m-2)*UC^(-(1/2):ℝ)*U^(a+3/2))
          let openRows := fun (side : Set (ℝ × ℝ)) (q : ℝ × ℝ) =>
            let p := Fhat q
            let U := |p.1|
            let W := |p.2|
            let UC := |uC q.2|
            let v := partialV side
            |v (v (v logHat)) p| ≤ C₂₃ * (U^(3*a+3) + W^(m-2)*UC^(-(1/2):ℝ) + W^(m-3)*U^(-(1/2):ℝ)) ∧
            |v (v (v (v rHat))) p| ≤ C₂₃ * (U^(4*a+5) + U^(a+2)*W^(m-2)*UC^(-(1/2):ℝ) + W^(m-3))
          (∀ q ∈ T, c23 q ∧
            (Fhat q ∈ left → closedRows left q) ∧
            (Fhat q ∈ right → closedRows right q) ∧
            (Fhat q ∈ leftOpen → openRows leftOpen q) ∧
            (Fhat q ∈ rightOpen → openRows rightOpen q)) ∧
          (∀ f ∈ ({radius₂, scalar₂, scalarMixed, lapseMixed₁, radiusMixed₁,
              radiusMixed₂, lapseMixed₂} : Set (ℝ × ℝ → ℝ)), ContinuousOn f T) ∧
          (∀ side ∈ ({leftOpen, rightOpen} : Set (Set (ℝ × ℝ))), ∀ q ∈ T, Fhat q ∈ side →
            let u := partialU side
            let v := partialV side
            let p := Fhat q
            v (v rHat) p = radius₂ q ∧ Real.sqrt (rHat p) * v (v φHat) p = scalar₂ q ∧
            u (v (v φHat)) p = scalarMixed q ∧ u (v logHat) p = lapseMixed₁ q ∧
            u (u (v rHat)) p = radiusMixed₁ q ∧ u (v (v rHat)) p = radiusMixed₂ q ∧
            u (v (v logHat)) p = lapseMixed₂ q) ∧
          (∀ q ∈ T,
            let s := uC q.2
            let neg := Iio (0 : ℝ)
            let model := fun V : ℝ => Real.log (1 + |V|^m*|s|^(-(1/2):ℝ))
            (g q)^3 * (4*d^2*iteratedDerivWithin 3 model neg q.2) +
              (g q)^3 * (2*d*iteratedDerivWithin 3 (chartPhi d m s) neg q.2) = 0) ∧
          (∀ isRight : Bool,
            let physical := S ∩ (if isRight then Prod.snd ⁻¹' Ici t else Prod.snd ⁻¹' Iic t)
            let Tside := F '' physical
            let Dside := Fhat '' Tside
            let K := if isRight then Icc seam Vend else Icc z seam
            let Dv := partialV Tside
            let Vh := partialV Dside
            let correctedLog := fun q => logPower q - H q.2
            ∀ q ∈ Tside,
              let p := Fhat q
              let h₁ := derivWithin H K q.2
              let h₂ := iteratedDerivWithin 2 H K q.2
              Vh (Vh logHat) p = (g q)^2 * (Dv (Dv correctedLog) q - h₁*Dv correctedLog q) ∧
              (∀ f fHat : ℝ × ℝ → ℝ, (f = R ∧ fHat = rHat) ∨ (f = scalar ∧ fHat = φHat) →
                Vh (Vh (Vh fHat)) p =
                  (g q)^3 * (Dv (Dv (Dv f)) q - 3*h₁*Dv (Dv f) q + (2*h₁^2-h₂)*Dv f q))) ∧
          (∀ isRight : Bool,
            let physical := S ∩ (if isRight then Prod.snd ⁻¹' Ioi t else Prod.snd ⁻¹' Iio t)
            let Tside := F '' physical
            let Dside := Fhat '' Tside
            let K := if isRight then Icc seam Vend else Icc z seam
            let Dv := partialV Tside
            let Vh := partialV Dside
            let correctedLog := fun q => logPower q - H q.2
            ∀ q ∈ Tside,
              let p := Fhat q
              let h₁ := derivWithin H K q.2
              let h₂ := iteratedDerivWithin 2 H K q.2
              let h₃ := iteratedDerivWithin 3 H K q.2
              Vh (Vh (Vh logHat)) p =
                (g q)^3 * (Dv (Dv (Dv correctedLog)) q - 3*h₁*Dv (Dv correctedLog) q +
                  (2*h₁^2-h₂)*Dv correctedLog q) ∧
              Vh (Vh (Vh (Vh rHat))) p =
                (g q)^4 * (Dv (Dv (Dv (Dv R))) q - 6*h₁*Dv (Dv (Dv R)) q +
                  (11*h₁^2-4*h₂)*Dv (Dv R) q + (-6*h₁^3+7*h₁*h₂-h₃)*Dv R q)) ∧
          let h₂ := fun K => iteratedDerivWithin 2 H K seam
          let δ := (2*m*|seam|^(2*m-1))^2 * (eps*(2-eps)*|Λ|/2)
          h₂ (Icc seam Vend) - h₂ (Icc z seam) = δ ∧
          (∀ q ∈ T, q.2 = seam →
            let p := Fhat q
            let g := Real.exp (-H seam)
            let vl := partialV left
            let vr := partialV right
            let traces := fun (f : Set (ℝ × ℝ) → ℝ × ℝ → ℝ) =>
              Tendsto (f leftOpen) (𝓝[leftOpen] p) (𝓝 (f left p)) ∧
              Tendsto (f rightOpen) (𝓝[rightOpen] p) (𝓝 (f right p))
            traces (fun side => (partialV side)^[2] logHat) ∧
            traces (fun side => (partialV side)^[3] rHat) ∧
            traces (fun side y => Real.sqrt (rHat y) * ((partialV side)^[3] φHat) y) ∧
            traces (fun side => partialU side ((partialV side)^[2] logHat)) ∧
            ((partialV right (partialV right logHat) p -
                partialV left (partialV left logHat) p = -g^2 * δ) ↔
              vCurveEps c Λ eps uIn ≠ t ∨
                ((partialV T)^[2] (fun q => Real.log (L q)) q = 0)) ∧
            (vCurveEps c Λ eps uIn < t →
              vr (vr (vr rHat)) p - vl (vl (vl rHat)) p = -g^3*δ*partialV T R q ∧
              Real.sqrt (rHat p) * (vr (vr (vr φHat)) p - vl (vl (vl φHat)) p) =
                -g^3*δ*Real.sqrt (R q)*partialV T (φ ∘ w) q ∧
              partialU right (vr (vr logHat)) p = partialU left (vl (vl logHat)) p))

end CriticalCollapse.Skel
