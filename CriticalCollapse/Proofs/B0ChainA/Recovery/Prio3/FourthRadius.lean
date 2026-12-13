module

public import CriticalCollapse.Proofs.RiiOwnerC.FourthRadiusSource

@[expose] public section
namespace CriticalCollapse.B0ChainARecovery.Prio3
open Set MeasureTheory Filter Topology RiiOwnerC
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

include hn hΛ hc huIn hSolSource hRiiSm hRiiC0B hRiiC0X hLapseU hLapseV
  hRadiusSecond hScalarFirst hScalarSecond hLapseSecond hDv3Phi hDv3LapseCancellation

/-- Graph node P:main-proposition-region-ii#dV4-r (arXiv v1 L.1874--1818):
the complete fourth-radius bound and extension from the full named source
predecessors. This conditional export retains every unused predecessor clause,
including the scalar curve trace, exact lapse cancellation and borderline
blow-up. It does not claim an unconditional top-derivative proof. -/
theorem dV4R_of_inputs :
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
  exact RiiOwnerC.dV4R_of_sourceInputs
    (n:=n) (hn:=hn) (Λ:=Λ) (hΛ:=hΛ) (C0:=C0) (Cu:=Cu) (Cv:=Cv)
    (C2r:=C2r) (C1φ:=C1φ) (C2φ:=C2φ) (C2ℓ:=C2ℓ) (C3φ:=C3φ) (C3ℓ:=C3ℓ)
    (c:=c) (hc:=hc) (uIn:=uIn) (huIn:=huIn) (Ω2:=Ω2) (r:=r) (φ:=φ) (Ω2I:=Ω2I)
    (hSolSource:=hSolSource) (hRiiSm:=hRiiSm) (hRiiC0B:=hRiiC0B) (hRiiC0X:=hRiiC0X)
    (hLapseU:=hLapseU) (hLapseV:=hLapseV) (hRadiusSecond:=hRadiusSecond)
    (hScalarFirst:=hScalarFirst) (hScalarSecond:=hScalarSecond) (hLapseSecond:=hLapseSecond)
    (hDv3Phi:=hDv3Phi) (hDv3LapseCancellation:=hDv3LapseCancellation)

end SourceContracts
end CriticalCollapse.B0ChainARecovery.Prio3
