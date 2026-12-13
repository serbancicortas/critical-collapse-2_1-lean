module

public import CriticalCollapse.Proofs.Skel.P_region_ii_epsilon_part_1_proposition_existence_and_c3_uV_eps
public import CriticalCollapse.Proofs.CondP_region_ii_epsilon_part_1_proposition.NativeBackground
import CriticalCollapse.Proofs.CondP_region_i_epsilon_proposition.Geometry
import CriticalCollapse.Proofs.RiiOwnerA.ContinuationGeometry

@[expose] public section
namespace CriticalCollapse.Cond

open Set Filter MeasureTheory Geom NCData Elem EpsChainB Gcc258 LocRi191 B0 B0x287 RrChainC
  RrChainD DoubleNull GammaCe Prio12 Rrx294 Ri211 RrChainB GarfEight
open scoped Classical Topology
set_option autoImplicit false

/-- Proposition 6.4, structural and quantitative existence on the supplied background.
All eleven constants precede the background. The incoming bound precedes its width,
and the per-cone epsilon range gives the signed seam equalities. -/
theorem firstStrip_nativeQuantitativeExistence
    (existence : Skel.P_region_ii_epsilon_part_1_proposition_existence_and_c3_uV_eps) :
  ∀ (n : ℕ), 4 ≤ n → ∀ (c : ℝ), 0 < c →
    c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n) → ∀ (Λ : ℝ), Λ < 0 →
    ∃ C₂₃ > 0, ∃ Cγ > 0, ∃ Cd > 0, ∃ Cr > 0, ∃ Cu > 0,
    ∃ lo > 0, ∃ hi > 0, ∃ C > 0, ∃ B > 0, ∃ J₀ > 0, ∃ C_B > 0,
    ∃ η₀ > 0, η₀ ≤ (2 - alphaC c) / 40 ∧
    ∀ η ∈ Ioc (0 : ℝ) η₀, ∀ (Cbg : ℝ), Cbg > 0 →
    ∃ U > 0, ∃ VStar > 0,
    ∃ e > 0, e ≤ 1 / (200 * (n : ℝ)^2) ∧
    ∀ uIn ∈ Ico (-U) 0, ∃ C_in > 0,
    ∀ V₀ ∈ Ioc (0 : ℝ) VStar,
    ∀ (Ω2 r φ Ω2V rV φV : ℝ × ℝ → ℝ),
      IsSection3to5Background n c Λ uIn V₀ Cbg Ω2 r φ Ω2V rV φV →
    let RI_bg := CriticalCollapse.regionI c Λ uIn
    let rbg := r
    let φbg := φ
    ∃ epsIn > 0, epsIn ≤ min e (eps1 uIn) ∧
    ∀ eps ∈ Ioo (0 : ℝ) epsIn,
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
      d ∈ Icc (c / 2) c ∧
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
        (∀ v, (t,v) ∈ I → r (t,v) = rbg (t,v) ∧
          φ (t,v) = (1-eps)*φbg (t,v)) ∧
        P₀ ⊆ D ∧ S ⊆ D ∧ IsDoubleNullSolution 2 Λ (I ∪ S) Ω r φ ∧
        IsDoubleNullSolution 3 Λ S Ω r φ ∧
        IsDoubleNullSolution 3 Λ T (fun p => Ω (w p)/(b*(-(w p).2)^(b-1)))
          (r ∘ w) (φ ∘ w) ∧
        (∀ p ∈ S, 0 < r p ∧ 0 < partialV D r p) ∧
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
          source.domain = RI_bg ∧
          source.domainEps = I ∧
          EqOn source.OmegaSq Ω2 source.domain ∧
          EqOn source.radius rbg source.domain ∧
          EqOn source.phi φbg source.domain ∧
          EqOn Ω source.OmegaEpsSq I ∧ EqOn r source.radiusEps I ∧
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
            vr (vr logHat) p - vl (vl logHat) p = -g^2*δ ∧
            vr (vr (vr rHat)) p - vl (vl (vl rHat)) p = -g^3*δ*partialV T R q ∧
            Real.sqrt (rHat p) * (vr (vr (vr φHat)) p - vl (vl (vl φHat)) p) =
              -g^3*δ*Real.sqrt (R q)*partialV T (φ ∘ w) q ∧
            partialU right (vr (vr logHat)) p = partialU left (vl (vl logHat)) p) ∧
          let Dr := radialOperator T R
          let bar := Gt36.bondiGammabar T R
          let lapse := Gt36.bondiGamma T L R
          (∀ q ∈ T, 0 < partialV T R q ∧
            |bar q| ≤ C₂₃ ∧ |partialU T scalar q| ≤ C₂₃*|q.1|^(-1:ℝ)) ∧
          (∀ f ∈ ({lapse, bar, scalar, partialU T scalar} : Set (ℝ × ℝ → ℝ)),
            ∀ j : ℕ, j ≤ 3 → ContinuousOn ((Dr^[j]) f) T) ∧
          (∀ q ∈ T, ∀ j : ℕ, 1 ≤ j → j ≤ 3 →
            let U := |q.1|
            let errorWeight := |(Fhat q).2|^(1/2:ℝ)*U^(-20:ℝ)
            |((Dr^[j]) lapse) q| ≤ C_B*(U^(-2-(j:ℝ)) + errorWeight) ∧
            |((Dr^[j]) bar) q| ≤ C_B*(U^(-(j:ℝ)) + errorWeight) ∧
            |((Dr^[j]) scalar) q| ≤ C_B*(U^(-(j:ℝ)) + errorWeight) ∧
            |((Dr^[j]) (partialU T scalar)) q| ≤ C_B*(U^(-1-(j:ℝ)) + errorWeight)) ∧
          (∀ q ∈ T, q.1 = uIn → ∀ j : ℕ, j ≤ 3 →
            |((Dr^[j]) scalar) q| ≤ C_in) ∧
          let incoming := BondiConv2.fixedUSlice T uIn
          let radiusOnCone := fun V => R (uIn, V)
          let radii := radiusOnCone '' incoming
          let phiOnCone := fun ρ => scalar (uIn, Function.invFunOn radiusOnCone incoming ρ)
          ContDiffOn ℝ 3 phiOnCone radii ∧
          (∀ ρ ∈ radii, ∀ j : ℕ, j ≤ 3 →
            |iteratedDerivWithin j phiOnCone radii ρ| ≤ C_in) := by
  intro n hn c hc hcn Λ hΛ
  have hsq := hcn.trans (b0c_sq_eq n hn).symm
  have heq : c = b0c n := by
    have prod : (c-b0c n)*(c+b0c n) = 0 := by nlinarith only [hsq]
    exact sub_eq_zero.mp ((mul_eq_zero.mp prod).resolve_right (add_pos hc (b0Par_c_pos n hn)).ne')
  subst c
  obtain ⟨C₂₃,hC₂₃,Cγ,hCγ,Cd,hCd,Cr,hCr,Cu,hCu,lo,hlo,hi,hhi,C,hC,B,hB,J₀,hJ₀,
    C_B,hCB,ηE,hηE,run⟩ := existence n hn Λ hΛ
  have hgap : 0 < (2-alphaC (b0c n))/40 := by
    have hx := (b0Par_c_sq_mem n hn).1.2
    unfold alphaC
    nlinarith [mul_pos (sub_pos.mpr hx) (show 0 < (b0c n)^2+2 by positivity)]
  obtain ⟨UD,hUD,domain⟩ := RiiOwnerA.riiBc_domain n hn Λ hΛ
  obtain ⟨US,hUS,crossing⟩ := firstStrip_nativeCrossing hn hΛ
  refine ⟨C₂₃,hC₂₃,Cγ,hCγ,Cd,hCd,Cr,hCr,Cu,hCu,lo,hlo,hi,hhi,C,hC,B,hB,J₀,hJ₀,C_B,hCB,
    min ηE _,lt_min hηE hgap,min_le_right _ _,?_⟩
  intro η hη Cbg hCbg
  obtain ⟨U,hU,e,he,hcap,U₂,hU₂,e₂,he₂,_,run⟩ := run η ⟨hη.1,hη.2.trans (min_le_left _ _)⟩
  let uCap := min (min U U₂) (min UD (min US (1/2)))
  let eCap := min e e₂
  refine ⟨uCap,lt_min (lt_min hU hU₂) (lt_min hUD (lt_min hUS (by norm_num))),1,one_pos,
    eCap,lt_min he he₂,(min_le_left _ _).trans hcap,?_⟩
  intro u hu
  have cone {x : ℝ} (h : uCap ≤ x) : u ∈ Ico (-x) 0 := ⟨(neg_le_neg h).trans hu.1,hu.2⟩
  obtain ⟨C_in,hCin,run⟩ := run u (cone (min_le_left _ _))
  obtain ⟨E,hE,hcross⟩ := crossing u (cone (by simp [uCap,min_le_iff]))
  have heps1 : 0 < eps1 u := by
    apply one_div_pos.mpr (Real.logb_pos (by norm_num) ?_)
    rw [lt_div_iff₀ (abs_pos.mpr hu.2.ne),abs_of_neg hu.2]
    linarith only [hu.1,show uCap ≤ 1/2 by simp [uCap,min_le_iff]]
  refine ⟨C_in,hCin,?_⟩
  intro V₀ hV Ω r φ ΩV rV φV hBg RI_bg rbg φbg
  have hD : regionI (b0c n) Λ u ∪ CriticalCollapse.regionII (b0c n) Λ u = b0D u := domain _ hcn u (cone (by simp [uCap,min_le_iff]))
  obtain ⟨_,_,eo,er,ef,_,paper,_⟩ := firstStrip_fullConeBackground hn hΛ hu.2 hV.1 hBg hD
  have normalized := firstStrip_normalizedBackground hΛ hBg hD ⟨eo,er,ef⟩
    ⟨fun p hp => (paper p hp).1,fun p hp => (paper p hp).2.1,fun p hp => (paper p hp).2.2⟩
  refine ⟨min (min eCap (eps1 u)) E,lt_min (lt_min (lt_min he he₂) heps1) hE,min_le_left _ _,?_⟩
  intro eps heps t d a b m β K S I X
  have valid := run V₀ hV.1 Cbg hCbg _ _ _ normalized eps
    ⟨heps.1,heps.2.trans_le (min_le_left _ _)⟩
  have crossing := hcross eps ⟨heps.1,heps.2.trans_le (min_le_right _ _)⟩
  obtain ⟨hd,smooth,negative,ηM,XL,Ωm,rm,φm,mixed,dev,maximal,
    uniqueI,subI,centre,trace,full,subS,unionSol,stripSol,powerSol,pos,energy,
    radiusChart,metric,first,source,z,hz,srcDom,srcEps,srcΩ,srcr,srcφ,matchΩ,matchr,matchφ,
    hH,maps,uniqueHat,endpoint,anomaly,hatRows,highRows,cont,transfer,cancel,jump,seam,bondi⟩ := valid
  refine ⟨hd,smooth,negative,ηM,XL,Ωm,rm,φm,mixed,dev,maximal,uniqueI,subI,centre,?_,
    full,subS,unionSol,stripSol,powerSol,pos,energy,radiusChart,metric,first,source,z,hz,?_⟩
  · intro v hv
    have hg : (t,v) ∈ regionIEpsSet (b0c n) Λ u eps := frozenRegionIEps_eq _ _ _ _ ▸ hv
    have hp := paper (t,v) (hD ▸ frozenRegionIEps_subset_background hΛ heps.1 hg)
    exact ⟨(trace v hv).1.trans hp.2.1,(trace v hv).2.trans (congrArg ((1-eps)*·) hp.2.2)⟩
  have srcRI : source.domain = RI_bg :=
    srcDom.trans (frozenRegionI_eq_regionK hc.ne' Λ u).symm
  have srcSub : source.domain ⊆ b0D u := by
    intro p hp
    have hpRI : p ∈ RI_bg := srcRI ▸ hp
    rw [← hD]
    exact Or.inl hpRI
  refine ⟨srcRI,srcEps,(fun p hp => (srcΩ hp).trans (paper p (srcSub hp)).1),
    (fun p hp => (srcr hp).trans (paper p (srcSub hp)).2.1),
    (fun p hp => (srcφ hp).trans (paper p (srcSub hp)).2.2),
    matchΩ,matchr,matchφ,hH,maps,uniqueHat,endpoint,anomaly,hatRows,highRows,cont,
    transfer,cancel,jump,?_,bondi⟩
  intro q hq hseam
  obtain ⟨h₁,h₂,h₃,h₄,jumps⟩ := seam q hq hseam
  exact ⟨h₁,h₂,h₃,h₄,jumps crossing⟩

end CriticalCollapse.Cond
