module

public import CriticalCollapse.Proofs.RiiOwnerC.ThirdRadiusSource
public import CriticalCollapse.Proofs.RiiOwnerC.FourthWeights
public import CriticalCollapse.Proofs.RiiOwnerC.RegularityNodes
public import CriticalCollapse.Proofs.RiiOwnerC.RadiusWeights
public import CriticalCollapse.Proofs.RiiOwnerC.RadialPolynomialBounds

@[expose] public section

namespace CriticalCollapse.RiiOwnerC

open Set MeasureTheory Filter Topology
open scoped ContDiff

section SourceContracts

variable (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0)
  (C0 Cu Cv C2r C1φ C2φ C2ℓ C3r C3φ C3ℓ : ℝ)
  (c : ℝ) (hc : c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n))
  (uIn : ℝ) (huIn : uIn ∈ Ico (-1 : ℝ) 0)
  (Ω2 r φ Ω2I : ℝ × ℝ → ℝ)

variable (hSolSource : IsDoubleNullSolution 2 Λ ((fun p : ℝ × ℝ => (p.1, coordV n p.2)) '' (regionI c Λ uIn ∪ regionII c Λ uIn)) Ω2 r φ)

variable (hRiiSm : ContDiffOn ℝ ∞ Ω2 ((fun p : ℝ × ℝ => (p.1, coordV n p.2)) '' (regionI c Λ uIn ∪ regionII c Λ uIn)) ∧ ContDiffOn ℝ ∞ r ((fun p : ℝ × ℝ => (p.1, coordV n p.2)) '' (regionI c Λ uIn ∪ regionII c Λ uIn)) ∧ ContDiffOn ℝ ∞ φ ((fun p : ℝ × ℝ => (p.1, coordV n p.2)) '' (regionI c Λ uIn ∪ regionII c Λ uIn)))

variable (hRiiC0B :
        0 < C0 ∧
        (∀ p ∈ (regionIIV n c Λ uIn),
          (C0⁻¹ * |p.1| ≤ r p ∧ r p ≤ C0 * |p.1|) ∧
          (C0⁻¹ * (|p.1| ^ 2 + |p.2| ^ (2 * (n : ℝ) - 1) * |p.1| ^ (-c ^ 2))⁻¹ ≤
              Ω2 p / partialV (regionIIV n c Λ uIn) r p ∧
            Ω2 p / partialV (regionIIV n c Λ uIn) r p ≤
              C0 * (|p.1| ^ 2 + |p.2| ^ (2 * (n : ℝ) - 1) * |p.1| ^ (-c ^ 2))⁻¹) ∧
          (C0⁻¹ * (|p.1| ^ (c ^ 2 + 2) + |p.2| ^ (2 * (n : ℝ) - 1)) ≤ partialV (regionIIV n c Λ uIn) r p ∧
            partialV (regionIIV n c Λ uIn) r p ≤ C0 * (|p.1| ^ (c ^ 2 + 2) + |p.2| ^ (2 * (n : ℝ) - 1))) ∧
          (C0⁻¹ * |p.1| ^ (c ^ 2) ≤ Ω2 p ∧ Ω2 p ≤ C0 * |p.1| ^ (c ^ 2)) ∧
          |partialU (regionIIV n c Λ uIn) r p + 1 / 2| ≤ C0 * |p.1| ^ 2 ∧
          |partialU (regionIIV n c Λ uIn) (partialV (regionIIV n c Λ uIn) r) p| ≤ C0 * |p.1| ^ (c ^ 2 + 1)) ∧
        ∃ r0 ru0 : ℝ × ℝ → ℝ,
          ContinuousOn r0 ((regionIIV n c Λ uIn ∪ coneC0Minus uIn)) ∧
          ContinuousOn ru0 ((regionIIV n c Λ uIn ∪ coneC0Minus uIn)) ∧
          EqOn r0 r ((regionIIV n c Λ uIn)) ∧
          EqOn ru0 (partialU ((regionIIV n c Λ uIn)) r) ((regionIIV n c Λ uIn)) ∧
          ∀ p ∈ coneC0Minus uIn,
            (C0⁻¹ * |p.1| ≤ r0 p ∧ r0 p ≤ C0 * |p.1|) ∧
            |ru0 p + 1 / 2| ≤ C0 * |p.1| ^ 2)

variable (hRiiC0X :
        0 < C0 ∧
        ∃ r0 γ0 h0 Ω0 q0 : ℝ × ℝ → ℝ,
          EqOn r0 r (regionIIV n c Λ uIn) ∧
          ContinuousOn γ0 (regionIIV n c Λ uIn ∪ coneC0Minus uIn) ∧ ContinuousOn h0 (regionIIV n c Λ uIn ∪ coneC0Minus uIn) ∧
          ContinuousOn Ω0 (regionIIV n c Λ uIn ∪ coneC0Minus uIn) ∧ ContinuousOn q0 (regionIIV n c Λ uIn ∪ coneC0Minus uIn) ∧
          EqOn γ0 (fun p => Ω2 p / partialV (regionIIV n c Λ uIn) r p) (regionIIV n c Λ uIn) ∧ EqOn h0 (partialV (regionIIV n c Λ uIn) r) (regionIIV n c Λ uIn) ∧
          EqOn Ω0 Ω2 (regionIIV n c Λ uIn) ∧ EqOn q0 (partialU (regionIIV n c Λ uIn) (partialV (regionIIV n c Λ uIn) r)) (regionIIV n c Λ uIn) ∧
          (∀ p ∈ coneC0Minus uIn, 0 < γ0 p ∧ 0 < h0 p ∧ 0 < Ω0 p) ∧
          (∀ p ∈ (regionIIV n c Λ uIn ∪ coneC0Minus uIn),
            (C0⁻¹ * |p.1| ≤ r0 p ∧ r0 p ≤ C0 * |p.1|) ∧
            (C0⁻¹ * (|p.1| ^ 2 + |p.2| ^ (2 * (n : ℝ) - 1) * |p.1| ^ (-c ^ 2))⁻¹ ≤ γ0 p ∧
              γ0 p ≤ C0 * (|p.1| ^ 2 + |p.2| ^ (2 * (n : ℝ) - 1) * |p.1| ^ (-c ^ 2))⁻¹) ∧
            (C0⁻¹ * (|p.1| ^ (c ^ 2 + 2) + |p.2| ^ (2 * (n : ℝ) - 1)) ≤ h0 p ∧
              h0 p ≤ C0 * (|p.1| ^ (c ^ 2 + 2) + |p.2| ^ (2 * (n : ℝ) - 1))) ∧
            (C0⁻¹ * |p.1| ^ (c ^ 2) ≤ Ω0 p ∧ Ω0 p ≤ C0 * |p.1| ^ (c ^ 2))))

variable (hLapseU :
        0 < Cu ∧
        (∀ p ∈ (regionIIV n c Λ uIn),
          let l := fun q => Real.log (Ω2 q)
          partialU (regionIIV n c Λ uIn) l p = partialU (regionIIV n c Λ uIn) l (p.1, coordV n (vCurve c Λ p.1)) +
            ∫ W in coordV n (vCurve c Λ p.1)..p.2,
              (Λ / 2) * Ω2 (p.1, W) - partialU (regionIIV n c Λ uIn) φ (p.1, W) * partialV (regionIIV n c Λ uIn) φ (p.1, W) ∧
          |partialU (regionIIV n c Λ uIn) l p| ≤ Cu * |p.1| ^ (-1 : ℝ)) ∧
        ∃ F : ℝ × ℝ → ℝ,
          ContinuousOn F ((regionIIV n c Λ uIn ∪ coneC0Minus uIn)) ∧
          EqOn F (partialU ((regionIIV n c Λ uIn)) (fun p => Real.log (Ω2 p)))
            ((regionIIV n c Λ uIn)))

variable (hLapseV :
        0 < Cv ∧
        (∀ p ∈ (regionIIV n c Λ uIn),
          let l := fun q => Real.log (Ω2 q)
          let uC := uCurve c Λ (-|p.2| ^ (2 * n))
          partialV (regionIIV n c Λ uIn) l p = partialV (regionIIV n c Λ uIn) l (uC, p.2) +
            ∫ t in uC..p.1, (Λ / 2) * Ω2 (t, p.2) - partialU (regionIIV n c Λ uIn) φ (t, p.2) * partialV (regionIIV n c Λ uIn) φ (t, p.2) ∧
          |partialV (regionIIV n c Λ uIn) l p| + |partialV (regionIIV n c Λ uIn) l (uC, p.2)| ≤
            Cv * (|p.1| ^ (c ^ 2 + 1) + |p.2| ^ (n - 1) * |uC| ^ (-1 / 2 : ℝ))) ∧
        (∀ p ∈ regionI c Λ uIn,
          Real.log ((2 * (n : ℝ)) * |p.2| ^ (c ^ 2) * Ω2I p) =
            4 * c ^ 2 * Real.log (1 + Real.sqrt (p.2 / p.1)) +
              (Real.log (Ω2I p) - Real.log (GarfExact.lapse c p)) +
              Real.log (2 * (n : ℝ) * (4 : ℝ) ^ (-2 * c ^ 2) * |p.1| ^ (c ^ 2)) ∧
          |partialV (regionI c Λ uIn)
              (fun q => Real.log ((2 * (n : ℝ)) * |q.2| ^ (c ^ 2) * Ω2I q)) p| ≤
            Cv * |p.1| ^ (-1 / 2 : ℝ) * |p.2| ^ (-1 / 2 : ℝ)) ∧
        ∃ F : ℝ × ℝ → ℝ,
          ContinuousOn F ((regionIIV n c Λ uIn ∪ coneC0Minus uIn)) ∧
          EqOn F (partialV ((regionIIV n c Λ uIn)) (fun p => Real.log (Ω2 p)))
            ((regionIIV n c Λ uIn)))

variable (hRadiusSecond :
        0 < C2r ∧
        (∀ p ∈ (regionIIV n c Λ uIn),
          |partialV (regionIIV n c Λ uIn) (partialV (regionIIV n c Λ uIn) r) p| ≤ C2r *
            (|p.1| ^ (2*c^2+3) + |p.1| ^ (c^2+2) * |p.2| ^ ((n:ℝ)-1) *
              |uCurve c Λ (-|p.2| ^ (2*n))| ^ (-1/2 : ℝ) + |p.2| ^ (2*(n:ℝ)-2)) ∧
          |partialU (regionIIV n c Λ uIn) (partialU (regionIIV n c Λ uIn) r) p| ≤ C2r * |p.1|) ∧
        ∃ F G : ℝ × ℝ → ℝ,
          ContinuousOn F ((regionIIV n c Λ uIn) ∪ coneC0Minus uIn) ∧ ContinuousOn G ((regionIIV n c Λ uIn) ∪ coneC0Minus uIn) ∧
          EqOn F (partialV (regionIIV n c Λ uIn) (partialV (regionIIV n c Λ uIn) r)) (regionIIV n c Λ uIn) ∧ EqOn G (partialU (regionIIV n c Λ uIn) (partialU (regionIIV n c Λ uIn) r)) (regionIIV n c Λ uIn))

variable (hScalarFirst :
        0 < C1φ ∧
        (∀ p ∈ (regionIIV n c Λ uIn),
          let uC := uCurve c Λ (-|p.2| ^ (2*n))
          Real.sqrt (r p) * partialV (regionIIV n c Λ uIn) φ p = Real.sqrt (r (uC,p.2)) * partialV (regionIIV n c Λ uIn) φ (uC,p.2) -
            ∫ t in uC..p.1, (1 / (2 * Real.sqrt (r (t,p.2)))) * partialV (regionIIV n c Λ uIn) r (t,p.2) * partialU (regionIIV n c Λ uIn) φ (t,p.2) ∧
          |partialV (regionIIV n c Λ uIn) φ p| ≤ C1φ * (|p.2| ^ ((n:ℝ)-1) * |p.1| ^ (-1/2 : ℝ) + |p.1| ^ (c^2+1)) ∧
          |partialU (regionIIV n c Λ uIn) (partialV (regionIIV n c Λ uIn) φ) p| ≤ C1φ * (|p.2| ^ ((n:ℝ)-1) * |p.1| ^ (-3/2 : ℝ) + |p.1| ^ (c^2))) ∧
        ∃ F G : ℝ × ℝ → ℝ,
          ContinuousOn F ((regionIIV n c Λ uIn) ∪ coneC0Minus uIn) ∧ ContinuousOn G ((regionIIV n c Λ uIn) ∪ coneC0Minus uIn) ∧
          EqOn F (partialV (regionIIV n c Λ uIn) φ) (regionIIV n c Λ uIn) ∧ EqOn G (partialU (regionIIV n c Λ uIn) (partialV (regionIIV n c Λ uIn) φ)) (regionIIV n c Λ uIn))

variable (hScalarSecond :
        0 < C2φ ∧
        (∀ p ∈ (regionIIV n c Λ uIn),
          let uC := uCurve c Λ (-|p.2| ^ (2*n))
          partialV (regionIIV n c Λ uIn) (fun q => Real.sqrt (r q) * partialV (regionIIV n c Λ uIn) φ q) p =
            partialV (regionIIV n c Λ uIn) (fun q => Real.sqrt (r q) * partialV (regionIIV n c Λ uIn) φ q) (uC,p.2) -
              ∫ t in uC..p.1, partialV (regionIIV n c Λ uIn)
                (fun q => (1/(2*Real.sqrt (r q))) * partialV (regionIIV n c Λ uIn) r q * partialU (regionIIV n c Λ uIn) φ q) (t,p.2) ∧
          |partialV (regionIIV n c Λ uIn) (fun q => Real.sqrt (r q) * partialV (regionIIV n c Λ uIn) φ q) (uC,p.2)| ≤ C2φ * |p.2| ^ ((n:ℝ)-2) ∧
          |Real.sqrt (r p) * partialV (regionIIV n c Λ uIn) (partialV (regionIIV n c Λ uIn) φ) p| ≤ C2φ *
            (|p.2| ^ ((n:ℝ)-2) + |p.1| ^ (2*c^2+5/2)) ∧
          |partialU (regionIIV n c Λ uIn) (partialV (regionIIV n c Λ uIn) (partialV (regionIIV n c Λ uIn) φ)) p| ≤ C2φ *
            (|p.1| ^ (-3/2 : ℝ) * |p.2| ^ ((n:ℝ)-2) + |p.1| ^ (2*c^2+1))) ∧
        Tendsto (fun V : ℝ => partialV ((regionIIV n c Λ uIn))
          (fun q => Real.sqrt (r q) * partialV ((regionIIV n c Λ uIn)) φ q)
            (uCurve c Λ (-|V| ^ (2*n)), V)) (𝓝[<] 0) (𝓝 0) ∧
        ∃ F G : ℝ × ℝ → ℝ,
          ContinuousOn F ((regionIIV n c Λ uIn) ∪ coneC0Minus uIn) ∧ ContinuousOn G ((regionIIV n c Λ uIn) ∪ coneC0Minus uIn) ∧
          EqOn F (partialV (regionIIV n c Λ uIn) (partialV (regionIIV n c Λ uIn) φ)) (regionIIV n c Λ uIn) ∧ EqOn G (partialU (regionIIV n c Λ uIn) (partialV (regionIIV n c Λ uIn) (partialV (regionIIV n c Λ uIn) φ))) (regionIIV n c Λ uIn))

variable (hLapseSecond :
        0 < C2ℓ ∧
        (∀ p ∈ (regionIIV n c Λ uIn),
          let l := fun q => Real.log (Ω2 q)
          let uC := uCurve c Λ (-|p.2| ^ (2*n))
          |partialU (regionIIV n c Λ uIn) (partialV (regionIIV n c Λ uIn) l) p| ≤ C2ℓ *
            (|p.1| ^ (c^2) + |p.2| ^ ((n:ℝ)-1) * |p.1| ^ (-3/2 : ℝ)) ∧
          |partialV (regionIIV n c Λ uIn) (partialV (regionIIV n c Λ uIn) l) (uC,p.2)| ≤ C2ℓ *
            |p.2| ^ ((n:ℝ)-2) * |uC| ^ (-1/2 : ℝ) ∧
          |partialV (regionIIV n c Λ uIn) (partialV (regionIIV n c Λ uIn) l) p| ≤ C2ℓ *
            (|p.1| ^ (2*c^2+2) + |p.2| ^ ((n:ℝ)-2) * |uC| ^ (-1/2 : ℝ))) ∧
        ∃ F G : ℝ × ℝ → ℝ,
          let l := fun q => Real.log (Ω2 q)
          ContinuousOn F ((regionIIV n c Λ uIn) ∪ coneC0Minus uIn) ∧ ContinuousOn G ((regionIIV n c Λ uIn) ∪ coneC0Minus uIn) ∧
          EqOn F (partialU (regionIIV n c Λ uIn) (partialV (regionIIV n c Λ uIn) l)) (regionIIV n c Λ uIn) ∧ EqOn G (partialV (regionIIV n c Λ uIn) (partialV (regionIIV n c Λ uIn) l)) (regionIIV n c Λ uIn))

variable (hDv3Phi :
    0 < C3φ ∧
    (∀ p ∈ regionIIV n c Λ uIn,
      let R := regionIIV n c Λ uIn
      let uC := uCurve c Λ (-|p.2| ^ (2 * n))
      |partialV R (partialV R (fun q => Real.sqrt (r q) * partialV R φ q)) (uC, p.2)| ≤
        C3φ * |p.2| ^ (n - 3) ∧
      |Real.sqrt (r p) * partialV R (partialV R (partialV R φ)) p| ≤
        C3φ * (|p.1| ^ (3 * c ^ 2 + 7 / 2) + |p.2| ^ (n - 3) +
          |p.2| ^ (n - 2) * |uC| ^ (-1 / 2 : ℝ) * |p.1| ^ (c ^ 2 + 3 / 2))) ∧
    ∃ F : ℝ × ℝ → ℝ,
      ContinuousOn F (regionIIV n c Λ uIn ∪ coneC0Minus uIn) ∧
      EqOn F (partialV (regionIIV n c Λ uIn)
        (partialV (regionIIV n c Λ uIn) (partialV (regionIIV n c Λ uIn) φ)))
        (regionIIV n c Λ uIn))

variable (hDv3LapseCancellation :
    0 < C3ℓ ∧
    (∃ F : ℝ × ℝ → ℝ,
      ContinuousOn F (regionIIV n c Λ uIn ∪ coneC0Minus uIn) ∧
      EqOn F (partialV (regionIIV n c Λ uIn)
        (partialV (regionIIV n c Λ uIn)
          (partialV (regionIIV n c Λ uIn) (fun p => Real.log (Ω2 p)))))
        (regionIIV n c Λ uIn)) ∧
    (∀ p ∈ regionIIV n c Λ uIn,
      let R := regionIIV n c Λ uIn
      |partialV R (partialV R (partialV R (fun p => Real.log (Ω2 p)))) p| ≤
        C3ℓ * (|p.1| ^ (3 * c ^ 2 + 3) +
          |p.2| ^ (n - 2) * |uCurve c Λ (-|p.2| ^ (2 * n))| ^ (-1 / 2 : ℝ) +
          |p.2| ^ (n - 3) * |p.1| ^ (-1 / 2 : ℝ))) ∧
    (∀ V ∈ Ico (coordV n (vCurve c Λ uIn)) 0,
      let uC := uCurve c Λ (-|V| ^ (2 * n))
      4 * c ^ 2 * iteratedDerivWithin 3
          (fun W : ℝ => Real.log (1 + |W| ^ n / Real.sqrt |uC|)) (Iio 0) V +
        2 * c * iteratedDerivWithin 3 (GarfEight.chartPhi c n uC) (Iio 0) V = 0) ∧
    (let B : ℝ → ℝ := fun V => 2 * c * iteratedDerivWithin 3
        (GarfEight.chartPhi c n (uCurve c Λ (-|V| ^ (2 * n)))) (Iio 0) V;
      Asymptotics.IsTheta (𝓝[<] 0) B
        (fun V => |V| ^ (n - 3) * |uCurve c Λ (-|V| ^ (2 * n))| ^ (-1 / 2 : ℝ)) ∧
      Asymptotics.IsTheta (𝓝[<] 0)
        (fun V => |V| ^ (n - 3) * |uCurve c Λ (-|V| ^ (2 * n))| ^ (-1 / 2 : ℝ))
        (fun V => |V| ^ ((n : ℝ) - 3 - 2 * (n : ℝ) ^ 2 / (6 * n - 1))) ∧
      (n = 4 → Tendsto (fun V => |B V|) (𝓝[<] 0) atTop)))

variable (hRThird :
    let R := regionIIV n c Λ uIn
    let S := R ∪ coneC0Minus uIn
    0 < C3r ∧
    (∀ p ∈ R,
        |partialU R (partialU R (partialV R r)) p| ≤ C3r * |p.1| ^ (c ^ 2) ∧
        |partialU R (partialV R (partialV R r)) p| ≤
          C3r * (|p.1| ^ (2 * c ^ 2 + 2) + |p.2| ^ (n - 1) *
            |uCurve c Λ (-|p.2| ^ (2 * n))| ^ (-1 / 2 : ℝ) * |p.1| ^ (c ^ 2 + 1)) ∧
        |partialV R (partialV R (partialV R r)) p| ≤
          C3r * (|p.1| ^ (3*c^2+4) + |p.1| ^ (c^2+2) * |p.2| ^ ((n:ℝ)-2) *
            |uCurve c Λ (-|p.2| ^ (2*n))| ^ (-1/2 : ℝ) + |p.2| ^ (2*(n:ℝ)-3))) ∧
      ∃ F G H : ℝ × ℝ → ℝ,
        ContinuousOn F (S) ∧ ContinuousOn G (S) ∧
        ContinuousOn H (S) ∧
        EqOn F (partialU R (partialU R (partialV R r))) R ∧
        EqOn G (partialU R (partialV R (partialV R r))) R ∧
        EqOn H (partialV R (partialV R (partialV R r))) R)

include hn hΛ hc huIn hSolSource hRiiSm hRiiC0B hRiiC0X hLapseV
  hRadiusSecond hScalarFirst hScalarSecond hLapseSecond hRThird hDv3Phi hDv3LapseCancellation

/-- Graph node P:main-proposition-region-ii#dV4-r (arXiv v1 L.1874--1818):
the full fourth-radius bound and continuous extension from complete source
conclusions. The coefficient uses only n, Lambda and predecessor coefficients.
All 48 monomial comparisons are proved, rather than taken as hypotheses. -/
theorem dV4R_of_inputs :
    let K := Classical.choose (regionII_monomial_geometry n hn Λ hΛ)
    let B := max 1 (max |C0| (max |Cv| (max |C2r| (max |C1φ| (max |C2ℓ| (max |C2φ * (C0⁻¹)^(-1/2:ℝ)| (max |C3r| (max |C3φ * (C0⁻¹)^(-1/2:ℝ)| |C3ℓ|))))))))
    let C := 88 * (1+K)^(4*(n:ℝ)) * B^3
    let R := regionIIV n c Λ uIn
    let S := R ∪ coneC0Minus uIn
    0 < C ∧
    (∀ p ∈ R,
      |partialV R (partialV R (partialV R (partialV R r))) p| ≤
        C * (|p.1|^(4*c^2+5) + |p.1|^(c^2+2) * |p.2|^((n:ℝ)-2) *
          |uCurve c Λ (-|p.2|^(2*n))|^(-1/2:ℝ) + |p.2|^((n:ℝ)-3))) ∧
    ∃ H : ℝ × ℝ → ℝ, ContinuousOn H S ∧
      EqOn H (partialV R (partialV R (partialV R (partialV R r)))) R := by
  intro K B C R S
  let D := (fun p : ℝ × ℝ => (p.1, coordV n p.2)) '' (regionI c Λ uIn ∪ regionII c Λ uIn)
  have hK := (Classical.choose_spec (regionII_monomial_geometry n hn Λ hΛ)).1
  have hgeom := (Classical.choose_spec (regionII_monomial_geometry n hn Λ hΛ)).2
  have hB : 1 ≤ B := le_max_left _ _
  have hB0 : 0 < B := lt_of_lt_of_le (by norm_num) hB
  have hC : 0 < C := by
    change 0 < 88 * (1+K)^(4*(n:ℝ)) * B^3
    positivity
  have hsub : R ⊆ D := by
    rintro p ⟨q, hq, rfl⟩
    exact ⟨q, Or.inr hq, rfl⟩
  have hSol := Model2.isDoubleNullSolution_mono
    (solution_all_orders hSolSource hRiiSm 3 (by omega)) hsub
    (RiiOwnerB.regionIIV_calculus hn hc hΛ).1
  have hC0B : C0 ≤ B :=
    (le_abs_self _).trans ((le_max_left _ _).trans (le_max_right _ _))
  have hCvB : Cv ≤ B :=
    (le_abs_self _).trans ((le_trans (le_max_left _ _) (le_max_right _ _)).trans (le_max_right _ _))
  have hC2rB : C2r ≤ B :=
    (le_abs_self _).trans ((le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)).trans (le_max_right _ _))
  have hC1φB : C1φ ≤ B :=
    (le_abs_self _).trans ((le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _)).trans (le_max_right _ _))
  have hC2ℓB : C2ℓ ≤ B :=
    (le_abs_self _).trans ((le_trans (le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _)).trans (le_max_right _ _))
  have hC2φB : C2φ * (C0⁻¹)^(-1/2:ℝ) ≤ B :=
    (le_abs_self _).trans ((le_trans (le_trans (le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _)).trans (le_max_right _ _))
  have hC3rB : C3r ≤ B :=
    (le_abs_self _).trans ((le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _)).trans (le_max_right _ _))
  have hC3φB : C3φ * (C0⁻¹)^(-1/2:ℝ) ≤ B :=
    (le_abs_self _).trans ((le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _)).trans (le_max_right _ _))
  have hC3ℓB : C3ℓ ≤ B :=
    (le_abs_self _).trans ((le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_refl _) (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _)).trans (le_max_right _ _))
  refine ⟨hC, ?_, ?_⟩
  · intro p hp
    obtain ⟨hX, hX1, hY, hm, hmX, hcurve⟩ := hgeom c hc uIn huIn p hp
    let X := |p.1|
    let Y := |p.2|
    let m := |uCurve c Λ (-|p.2| ^ (2*n))|
    have hy1 : Y ^ (n-1) = Y ^ ((n:ℝ)-1) := by
      rw [← Real.rpow_natCast]
      congr 1
      simp only [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    have hy2 : Y^(n-2) = Y^((n:ℝ)-2) := by
      rw [← Real.rpow_natCast]; congr 1
      simp only [Nat.cast_sub (by omega : 2 ≤ n), Nat.cast_ofNat]
    have hy3 : Y^(n-3) = Y^((n:ℝ)-3) := by
      rw [← Real.rpow_natCast]; congr 1
      simp only [Nat.cast_sub (by omega : 3 ≤ n), Nat.cast_ofNat]
    have hrpos : 0 < r p :=
      (mul_pos (inv_pos.2 hRiiC0B.1) hX).trans_le (hRiiC0B.2.1 p hp).1.1
    have hrb : |r p| ≤ B * X := by
      rw [abs_of_pos hrpos]
      exact (hRiiC0B.2.1 p hp).1.2.trans (mul_le_mul_of_nonneg_right hC0B hX.le)
    have hrvb : |partialV R r p| ≤ B * (X^(c^2+2) + Y^(2*(n:ℝ)-1)) := by
      have hb := (hRiiC0B.2.1 p hp).2.2.1
      have hrvpos : 0 < partialV R r p := (mul_pos (inv_pos.2 hRiiC0B.1) (by positivity)).trans_le hb.1
      rw [abs_of_pos hrvpos]
      exact hb.2.trans (mul_le_mul_of_nonneg_right hC0B (by positivity))
    have hrvvb : |partialV R (partialV R r) p| ≤ B *
        (X^(2*c^2+3) + X^(c^2+2)*Y^((n:ℝ)-1)*m^(-1/2:ℝ) + Y^(2*(n:ℝ)-2)) :=
      (hRadiusSecond.2.1 p hp).1.trans (mul_le_mul_of_nonneg_right hC2rB (by positivity))
    have hpvb : |partialV R φ p| ≤ B * (X^(c^2+1) + X^(-1/2:ℝ)*Y^((n:ℝ)-1)) := by
      have hh := (hScalarFirst.2.1 p hp).2.1
      have hi := hh.trans (mul_le_mul_of_nonneg_right hC1φB (by positivity))
      convert hi using 1
      ring
    have hpvvb : |partialV R (partialV R φ) p| ≤ B *
        (X^(2*c^2+2) + X^(-1/2:ℝ)*Y^((n:ℝ)-2)) := by
      have hh := unweight_sqrt_bound hX (inv_pos.2 hRiiC0B.1)
        (hRiiC0B.2.1 p hp).1.1 (hScalarSecond.2.1 p hp).2.2.1
      have he : X^(-1/2:ℝ) * X^(2*c^2+5/2) = X^(2*c^2+2) := by
        rw [← Real.rpow_add hX]
        congr 1
        ring
      have hh' : |partialV R (partialV R φ) p| ≤
          (C2φ*(C0⁻¹)^(-1/2:ℝ)) * (X^(2*c^2+2) + X^(-1/2:ℝ)*Y^((n:ℝ)-2)) := by
        apply hh.trans_eq
        change (C0⁻¹)^(-1/2:ℝ) * X^(-1/2:ℝ) *
          (C2φ * (Y^((n:ℝ)-2) + X^(2*c^2+5/2))) = _
        calc
          _ = (C2φ*(C0⁻¹)^(-1/2:ℝ)) *
              (X^(-1/2:ℝ)*Y^((n:ℝ)-2) + X^(-1/2:ℝ)*X^(2*c^2+5/2)) := by ring
          _ = _ := by rw [he]; ring
      exact hh'.trans (mul_le_mul_of_nonneg_right hC2φB (by positivity))
    have hlvb : |partialV R (fun p => Real.log (Ω2 p)) p| ≤
        B * (X^(c^2+1) + Y^((n:ℝ)-1)*m^(-1/2:ℝ)) := by
      have hh := (hLapseV.2.1 p hp).2
      change |partialV R (fun p => Real.log (Ω2 p)) p| + _ ≤
        Cv * (X^(c^2+1) + Y^(n-1)*m^(-1/2:ℝ)) at hh
      rw [hy1] at hh
      exact ((le_add_of_nonneg_right (abs_nonneg _)).trans hh).trans
        (mul_le_mul_of_nonneg_right hCvB (by positivity))
    have hlvvb : |partialV R (partialV R (fun p => Real.log (Ω2 p))) p| ≤
        B * (X^(2*c^2+2) + Y^((n:ℝ)-2)*m^(-1/2:ℝ)) :=
      (hLapseSecond.2.1 p hp).2.2.trans (mul_le_mul_of_nonneg_right hC2ℓB (by positivity))
    have hrvvvb : |partialV R (partialV R (partialV R r)) p| ≤ B *
        (X^(3*c^2+4) + X^(c^2+2)*Y^((n:ℝ)-2)*m^(-1/2:ℝ) + Y^(2*(n:ℝ)-3)) :=
      (hRThird.2.1 p hp).2.2.trans (mul_le_mul_of_nonneg_right hC3rB (by positivity))
    have hpvvvb : |partialV R (partialV R (partialV R φ)) p| ≤ B *
        (X^(3*c^2+3) + X^(-1/2:ℝ)*Y^((n:ℝ)-3) + X^(c^2+1)*Y^((n:ℝ)-2)*m^(-1/2:ℝ)) := by
      have hb := (hDv3Phi.2.1 p hp).2
      change |Real.sqrt (r p) * partialV R (partialV R (partialV R φ)) p| ≤
        C3φ * (X^(3*c^2+7/2) + Y^(n-3) + Y^(n-2)*m^(-1/2:ℝ)*X^(c^2+3/2)) at hb
      rw [hy2, hy3] at hb
      have hh := unweight_sqrt_bound hX (inv_pos.2 hRiiC0B.1) (hRiiC0B.2.1 p hp).1.1 hb
      have he1 : X^(-1/2:ℝ) * X^(3*c^2+7/2) = X^(3*c^2+3) := by
        rw [← Real.rpow_add hX]; congr 1; ring
      have he2 : X^(-1/2:ℝ) * X^(c^2+3/2) = X^(c^2+1) := by
        rw [← Real.rpow_add hX]; congr 1; ring
      have hh' : |partialV R (partialV R (partialV R φ)) p| ≤ (C3φ*(C0⁻¹)^(-1/2:ℝ)) *
          (X^(3*c^2+3) + X^(-1/2:ℝ)*Y^((n:ℝ)-3) + X^(c^2+1)*Y^((n:ℝ)-2)*m^(-1/2:ℝ)) := by
        apply hh.trans_eq
        change (C0⁻¹)^(-1/2:ℝ) * X^(-1/2:ℝ) *
          (C3φ*(X^(3*c^2+7/2) + Y^((n:ℝ)-3) + Y^((n:ℝ)-2)*m^(-1/2:ℝ)*X^(c^2+3/2))) = _
        calc
          _ = (C3φ*(C0⁻¹)^(-1/2:ℝ)) * (X^(-1/2:ℝ)*X^(3*c^2+7/2) +
              X^(-1/2:ℝ)*Y^((n:ℝ)-3) + (X^(-1/2:ℝ)*X^(c^2+3/2))*Y^((n:ℝ)-2)*m^(-1/2:ℝ)) := by ring
          _ = _ := by rw [he1, he2]
      exact hh'.trans (mul_le_mul_of_nonneg_right hC3φB (by positivity))
    have hlvvvb : |partialV R (partialV R (partialV R (fun p => Real.log (Ω2 p)))) p| ≤ B *
        (X^(3*c^2+3) + Y^((n:ℝ)-2)*m^(-1/2:ℝ) + Y^((n:ℝ)-3)*X^(-1/2:ℝ)) := by
      have hh := hDv3LapseCancellation.2.2.1 p hp
      change |partialV R (partialV R (partialV R (fun p => Real.log (Ω2 p)))) p| ≤ C3ℓ *
        (X^(3*c^2+3) + Y^(n-2)*m^(-1/2:ℝ) + Y^(n-3)*X^(-1/2:ℝ)) at hh
      rw [hy2, hy3] at hh
      exact hh.trans (mul_le_mul_of_nonneg_right hC3ℓB (by positivity))
    rw [radius_vvvv hSol hp]
    have hh := radiusFourth_polynomial_bound hB hX.le
      (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
      (by positivity) (by positivity) (by positivity) (by positivity)
      hrb hrvb hrvvb hrvvvb hpvb hpvvb hpvvvb hlvb hlvvb hlvvvb
    have hw := radiusFourth_weight_product (X:=X) (Y:=Y) (m:=m) (K:=K) (n:ℝ)
      (by exact_mod_cast hn) hX hX1 hY hm hmX hK hcurve
    dsimp only at hw
    simp only [← hc] at hw
    apply hh.trans
    apply (mul_le_mul_of_nonneg_left hw (pow_nonneg hB0.le 3)).trans_eq
    change B^3 * (88*(1+K)^(4*(n:ℝ))*_) = (88*(1+K)^(4*(n:ℝ))*B^3) * _
    ring
  · obtain ⟨r0, _, hrc, _, hre, _⟩ := hRiiC0B.2.2
    obtain ⟨_, _, _, rv0, _, _, _, _, hrvc, _, _, _, hrve, _⟩ := hRiiC0X
    obtain ⟨rvv0, _, hrvvc, _, hrvve, _⟩ := hRadiusSecond.2.2
    obtain ⟨_, _, rvvv0, _, _, hrvvvc, _, _, hrvvve⟩ := hRThird.2.2
    obtain ⟨pv0, _, hpvc, _, hpve, _⟩ := hScalarFirst.2.2
    obtain ⟨pvv0, _, hpvvc, _, hpvve, _⟩ := hScalarSecond.2.2.2
    obtain ⟨pvvv0, hpvvvc, hpvvve⟩ := hDv3Phi.2.2
    obtain ⟨lv0, hlvc, hlve⟩ := hLapseV.2.2.2
    obtain ⟨_, lvv0, _, hlvvc, _, hlvve⟩ := hLapseSecond.2.2
    obtain ⟨lvvv0, hlvvvc, hlvvve⟩ := hDv3LapseCancellation.2.1
    let H := fun p => lvvv0 p * rv0 p + 2*lvv0 p*rvv0 p + lv0 p*rvvv0 p -
      rvv0 p*(pv0 p)^2 - 4*rv0 p*pv0 p*pvv0 p - 2*r0 p*(pvv0 p)^2 - 2*r0 p*pv0 p*pvvv0 p
    refine ⟨H, ?_, ?_⟩
    · exact ((((((hlvvvc.mul hrvc).add (((hlvvc.const_mul 2).mul hrvvc))).add
          (hlvc.mul hrvvvc)).sub (hrvvc.mul (hpvc.pow 2))).sub
          ((((hrvc.const_mul 4).mul hpvc).mul hpvvc))).sub
          ((hrc.const_mul 2).mul (hpvvc.pow 2))).sub
          ((((hrc.const_mul 2).mul hpvc).mul hpvvvc))
    · intro p hp
      dsimp [H]
      rw [hlvvve hp, hrve hp, hlvve hp, hrvve hp, hlve hp, hrvvve hp,
        hpve hp, hpvve hp, hre hp, hpvvve hp, radius_vvvv hSol hp]

omit hRThird in
include hLapseU in
/-- Graph node #dV4-r (arXiv v1 L.1874--1818), composed source export:
the third-radius theorem in this file supplies the full third-radius conclusion.
Only the earlier full source conclusions and the two third-field conclusions
remain as named inputs; no third-radius proof is left to the caller. -/
theorem dV4R_of_sourceInputs :
    let K := Classical.choose (regionII_monomial_geometry n hn Λ hΛ)
    let Cr := Classical.choose (riiR3_of_inputs n hn Λ hΛ C0 Cu Cv)
    let B3 := 1 + |C0| + |Cv| + |C2r| + |C1φ| + |C2ℓ| + |C2φ * (C0⁻¹)^(-1/2:ℝ)|
    let C3r := Cr + 26*(1+K)^(4*(n:ℝ))*B3^3
    let B := max 1 (max |C0| (max |Cv| (max |C2r| (max |C1φ| (max |C2ℓ| (max |C2φ * (C0⁻¹)^(-1/2:ℝ)| (max |C3r| (max |C3φ * (C0⁻¹)^(-1/2:ℝ)| |C3ℓ|))))))))
    let C := 88 * (1+K)^(4*(n:ℝ)) * B^3
    let R := regionIIV n c Λ uIn
    let S := R ∪ coneC0Minus uIn
    0 < C ∧
    (∀ p ∈ R,
      |partialV R (partialV R (partialV R (partialV R r))) p| ≤
        C * (|p.1|^(4*c^2+5) + |p.1|^(c^2+2) * |p.2|^((n:ℝ)-2) *
          |uCurve c Λ (-|p.2|^(2*n))|^(-1/2:ℝ) + |p.2|^((n:ℝ)-3))) ∧
    ∃ H : ℝ × ℝ → ℝ, ContinuousOn H S ∧
      EqOn H (partialV R (partialV R (partialV R (partialV R r)))) R := by
  intro K Cr B3 C3r B C R S
  have ht := rThirdDerivatives_of_inputs
    (n:=n) (hn:=hn) (Λ:=Λ) (hΛ:=hΛ) (C0:=C0) (Cu:=Cu) (Cv:=Cv)
    (C2r:=C2r) (C1φ:=C1φ) (C2φ:=C2φ) (C2ℓ:=C2ℓ)
    (c:=c) (hc:=hc) (uIn:=uIn) (huIn:=huIn) (Ω2:=Ω2) (r:=r) (φ:=φ) (Ω2I:=Ω2I)
    (hSolSource:=hSolSource) (hRiiSm:=hRiiSm) (hRiiC0B:=hRiiC0B) (hRiiC0X:=hRiiC0X)
    (hLapseU:=hLapseU) (hLapseV:=hLapseV) (hRadiusSecond:=hRadiusSecond)
    (hScalarFirst:=hScalarFirst) (hScalarSecond:=hScalarSecond) (hLapseSecond:=hLapseSecond)
  exact dV4R_of_inputs
    (n:=n) (hn:=hn) (Λ:=Λ) (hΛ:=hΛ) (C0:=C0) (Cv:=Cv)
    (C2r:=C2r) (C1φ:=C1φ) (C2φ:=C2φ) (C2ℓ:=C2ℓ) (C3r:=C3r) (C3φ:=C3φ) (C3ℓ:=C3ℓ)
    (c:=c) (hc:=hc) (uIn:=uIn) (huIn:=huIn) (Ω2:=Ω2) (r:=r) (φ:=φ) (Ω2I:=Ω2I)
    (hSolSource:=hSolSource) (hRiiSm:=hRiiSm) (hRiiC0B:=hRiiC0B) (hRiiC0X:=hRiiC0X)
    (hLapseV:=hLapseV) (hRadiusSecond:=hRadiusSecond) (hScalarFirst:=hScalarFirst)
    (hScalarSecond:=hScalarSecond) (hLapseSecond:=hLapseSecond) (hRThird:=ht)
    (hDv3Phi:=hDv3Phi) (hDv3LapseCancellation:=hDv3LapseCancellation)

end SourceContracts

end CriticalCollapse.RiiOwnerC
