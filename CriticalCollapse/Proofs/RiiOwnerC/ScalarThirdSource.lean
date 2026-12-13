module

public import CriticalCollapse.Proofs.RiiOwnerC.ScalarThirdSourceJets
public import CriticalCollapse.Proofs.RiiOwnerC.ScalarThirdExtension
public import CriticalCollapse.Proofs.RiiOwnerC.ScalarThirdIntegralBound
public import CriticalCollapse.Proofs.RiiOwnerC.ScalarThirdMajorant
public import CriticalCollapse.Proofs.RiiOwnerC.TopJets
public import CriticalCollapse.Proofs.Model2.Restrict
public import CriticalCollapse.Proofs.RiiOwnerB.ScalarPointwise
public import CriticalCollapse.Proofs.RiiOwnerB.BoundaryBounds

@[expose] public section

namespace CriticalCollapse.RiiOwnerC

open Set MeasureTheory Filter Topology
open scoped ContDiff

section SourceContracts

variable (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0)
  (C0 Cdu C1φ C2r C2φ C3r : ℝ)
  (c : ℝ) (hc : c^2 = (2*(n:ℝ)-1)/(2*n))
  (uIn : ℝ) (huIn : uIn ∈ Ico (-1:ℝ) 0) (Ω2 r φ : ℝ × ℝ → ℝ)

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

variable (hRadiusThird :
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

variable (hRiiDuphi :
    0 < Cdu ∧
    (∀ p ∈ regionIIV n c Λ uIn,
      |partialU (regionIIV n c Λ uIn) φ p - c/(|p.1|)| ≤ Cdu*|p.1|^(1-alphaC c)) ∧
    ∃ F : ℝ × ℝ → ℝ, ContinuousOn F (regionIIV n c Λ uIn ∪ coneC0Minus uIn) ∧
      EqOn F (partialU (regionIIV n c Λ uIn) φ) (regionIIV n c Λ uIn) ∧
      ∀ p ∈ coneC0Minus uIn, |F p - c/(|p.1|)| ≤ Cdu*|p.1|^(1-alphaC c))

include hn hΛ hc huIn hSolSource hRiiSm hRiiC0B hRiiC0X hRadiusSecond hScalarFirst hScalarSecond hRadiusThird hRiiDuphi

/-- Source adapter for graph node RII-D3PHI (RII-MAIN-GAPS 7.4):
all seven actual jets give the six-group pointwise estimate and a continuous
integrand extension. Every predecessor input retains its complete source
conclusion, including unused quantitative and trace clauses. -/
theorem scalarThird_source_estimate :
    let B := 1 + |C0| + |(C0⁻¹)^(-5/2:ℝ)| + |(C0⁻¹)^(-3/2:ℝ)| + |(C0⁻¹)^(-1/2:ℝ)| + |1+Cdu| + |C1φ| + |C2φ| + |C2r| + |C3r|
    let N := (n:ℝ)
    let q := c^2
    let R := regionIIV n c Λ uIn
    (∀ p ∈ R, let X := |p.1|; let Y := |p.2|;
      let m := |uCurve c Λ (-|p.2|^(2*n))|;
      |partialV R (partialV R (fun q =>
        (1/(2*Real.sqrt (r q))) * partialV R r q * partialU R φ q)) p| ≤ B^5 * (X ^ (-7/2 : ℝ) * (X^(q+2)+Y^(2*N-1))^3 +
        3*X^(-5/2:ℝ)*(X^(q+2)+Y^(2*N-1))*
          (X^(2*q+3)+X^(q+2)*Y^(N-1)*m^(-1/2:ℝ)+Y^(2*N-2)) +
        X^(-3/2:ℝ)*(X^(q+2)+Y^(2*N-1))^2*(X^q+Y^(N-1)*X^(-3/2:ℝ)) +
        X^(-3/2:ℝ)*(X^(3*q+4)+X^(q+2)*Y^(N-2)*m^(-1/2:ℝ)+Y^(2*N-3)) +
        2*X^(-1/2:ℝ)*(X^(2*q+3)+X^(q+2)*Y^(N-1)*m^(-1/2:ℝ)+Y^(2*N-2))*
          (X^q+Y^(N-1)*X^(-3/2:ℝ)) +
        X^(-1/2:ℝ)*(X^(q+2)+Y^(2*N-1))*(X^(2*q+1)+Y^(N-2)*X^(-3/2:ℝ)))) ∧
    ∃ G : ℝ × ℝ → ℝ, ContinuousOn G (R ∪ coneC0Minus uIn) ∧
      EqOn G (partialV R (partialV R (fun q =>
        (1/(2*Real.sqrt (r q))) * partialV R r q * partialU R φ q))) R := by
  intro B N q R
  have hB : 1 ≤ B := by
    dsimp [B]
    linarith only [abs_nonneg C0, abs_nonneg ((C0⁻¹)^(-5/2:ℝ)),
      abs_nonneg ((C0⁻¹)^(-3/2:ℝ)), abs_nonneg ((C0⁻¹)^(-1/2:ℝ)),
      abs_nonneg (1+Cdu), abs_nonneg C1φ, abs_nonneg C2φ, abs_nonneg C2r, abs_nonneg C3r]
  have hnR : (4:ℝ) ≤ n := by exact_mod_cast hn
  have hC0 : 0 < C0 := hRiiC0B.1
  have hB0 : (C0) ≤ B := by
    dsimp [B]
    linarith only [le_abs_self (C0), abs_nonneg ((C0⁻¹)^(-5/2:ℝ)), abs_nonneg ((C0⁻¹)^(-3/2:ℝ)), abs_nonneg ((C0⁻¹)^(-1/2:ℝ)), abs_nonneg (1+Cdu), abs_nonneg (C1φ), abs_nonneg (C2φ), abs_nonneg (C2r), abs_nonneg (C3r)]
  have hB1 : ((C0⁻¹)^(-5/2:ℝ)) ≤ B := by
    dsimp [B]
    linarith only [le_abs_self ((C0⁻¹)^(-5/2:ℝ)), abs_nonneg (C0), abs_nonneg ((C0⁻¹)^(-3/2:ℝ)), abs_nonneg ((C0⁻¹)^(-1/2:ℝ)), abs_nonneg (1+Cdu), abs_nonneg (C1φ), abs_nonneg (C2φ), abs_nonneg (C2r), abs_nonneg (C3r)]
  have hB2 : ((C0⁻¹)^(-3/2:ℝ)) ≤ B := by
    dsimp [B]
    linarith only [le_abs_self ((C0⁻¹)^(-3/2:ℝ)), abs_nonneg (C0), abs_nonneg ((C0⁻¹)^(-5/2:ℝ)), abs_nonneg ((C0⁻¹)^(-1/2:ℝ)), abs_nonneg (1+Cdu), abs_nonneg (C1φ), abs_nonneg (C2φ), abs_nonneg (C2r), abs_nonneg (C3r)]
  have hB3 : ((C0⁻¹)^(-1/2:ℝ)) ≤ B := by
    dsimp [B]
    linarith only [le_abs_self ((C0⁻¹)^(-1/2:ℝ)), abs_nonneg (C0), abs_nonneg ((C0⁻¹)^(-5/2:ℝ)), abs_nonneg ((C0⁻¹)^(-3/2:ℝ)), abs_nonneg (1+Cdu), abs_nonneg (C1φ), abs_nonneg (C2φ), abs_nonneg (C2r), abs_nonneg (C3r)]
  have hB4 : (1+Cdu) ≤ B := by
    dsimp [B]
    linarith only [le_abs_self (1+Cdu), abs_nonneg (C0), abs_nonneg ((C0⁻¹)^(-5/2:ℝ)), abs_nonneg ((C0⁻¹)^(-3/2:ℝ)), abs_nonneg ((C0⁻¹)^(-1/2:ℝ)), abs_nonneg (C1φ), abs_nonneg (C2φ), abs_nonneg (C2r), abs_nonneg (C3r)]
  have hB5 : (C1φ) ≤ B := by
    dsimp [B]
    linarith only [le_abs_self (C1φ), abs_nonneg (C0), abs_nonneg ((C0⁻¹)^(-5/2:ℝ)), abs_nonneg ((C0⁻¹)^(-3/2:ℝ)), abs_nonneg ((C0⁻¹)^(-1/2:ℝ)), abs_nonneg (1+Cdu), abs_nonneg (C2φ), abs_nonneg (C2r), abs_nonneg (C3r)]
  have hB6 : (C2φ) ≤ B := by
    dsimp [B]
    linarith only [le_abs_self (C2φ), abs_nonneg (C0), abs_nonneg ((C0⁻¹)^(-5/2:ℝ)), abs_nonneg ((C0⁻¹)^(-3/2:ℝ)), abs_nonneg ((C0⁻¹)^(-1/2:ℝ)), abs_nonneg (1+Cdu), abs_nonneg (C1φ), abs_nonneg (C2r), abs_nonneg (C3r)]
  have hB7 : (C2r) ≤ B := by
    dsimp [B]
    linarith only [le_abs_self (C2r), abs_nonneg (C0), abs_nonneg ((C0⁻¹)^(-5/2:ℝ)), abs_nonneg ((C0⁻¹)^(-3/2:ℝ)), abs_nonneg ((C0⁻¹)^(-1/2:ℝ)), abs_nonneg (1+Cdu), abs_nonneg (C1φ), abs_nonneg (C2φ), abs_nonneg (C3r)]
  have hB8 : (C3r) ≤ B := by
    dsimp [B]
    linarith only [le_abs_self (C3r), abs_nonneg (C0), abs_nonneg ((C0⁻¹)^(-5/2:ℝ)), abs_nonneg ((C0⁻¹)^(-3/2:ℝ)), abs_nonneg ((C0⁻¹)^(-1/2:ℝ)), abs_nonneg (1+Cdu), abs_nonneg (C1φ), abs_nonneg (C2φ), abs_nonneg (C2r)]
  have hgeom := Classical.choose_spec (regionII_monomial_geometry n hn Λ hΛ)
  have hsub : R ⊆ (fun p : ℝ × ℝ => (p.1, coordV n p.2)) ''
      (regionI c Λ uIn ∪ regionII c Λ uIn) := by
    rintro p ⟨z,hz,rfl⟩
    exact ⟨z,Or.inr hz,rfl⟩
  have hsol := Model2.isDoubleNullSolution_mono
    (solution_all_orders hSolSource hRiiSm 3 (by omega)) hsub
    (RiiOwnerB.regionIIV_calculus hn hc hΛ).1
  have hrpos : ∀ p ∈ R, 0 < r p := by
    intro p hp
    have H := hgeom.2 c hc uIn huIn p hp
    exact (mul_pos (inv_pos.2 hRiiC0B.1) H.1).trans_le (hRiiC0B.2.1 p hp).1.1
  refine ⟨?_, ?_⟩
  · intro p hp X Y m
    obtain ⟨hX,hX1,hY,hm,hmX,_⟩ := hgeom.2 c hc uIn huIn p hp
    have hinv (a : ℝ) (ha : a ≤ 0) (hb : (C0⁻¹)^a ≤ B) : |(r p)^a| ≤ B*X^a := by
      rw [abs_of_nonneg (Real.rpow_nonneg (hrpos p hp).le _)]
      have H := Real.rpow_le_rpow_of_nonpos (mul_pos (inv_pos.2 hRiiC0B.1) hX)
        (hRiiC0B.2.1 p hp).1.1 ha
      rw [Real.mul_rpow (inv_pos.2 hRiiC0B.1).le hX.le] at H
      exact H.trans (mul_le_mul_of_nonneg_right hb (by positivity))
    have hrv : |partialV R r p| ≤ B*(X^(q+2)+Y^(2*N-1)) := by
      have H := (hRiiC0B.2.1 p hp).2.2.1
      have hpos : 0 < partialV R r p := (by positivity :
        0 < C0⁻¹*(X^(q+2)+Y^(2*N-1))).trans_le H.1
      rw [abs_of_pos hpos]
      exact H.2.trans (mul_le_mul_of_nonneg_right hB0 (by positivity))
    have hr2 : |partialV R (partialV R r) p| ≤
        B*(X^(2*q+3)+X^(q+2)*Y^(N-1)*m^(-1/2:ℝ)+Y^(2*N-2)) :=
      (hRadiusSecond.2.1 p hp).1.trans (mul_le_mul_of_nonneg_right hB7 (by positivity))
    have hr3 : |partialV R (partialV R (partialV R r)) p| ≤
        B*(X^(3*q+4)+X^(q+2)*Y^(N-2)*m^(-1/2:ℝ)+Y^(2*N-3)) :=
      (hRadiusThird.2.1 p hp).2.2.trans (mul_le_mul_of_nonneg_right hB8 (by positivity))
    have hcn : |c| ≤ 1 := by
      have H : c^2 < 1 := by rw [hc]; exact (div_lt_one (by positivity)).2 (by linarith)
      exact abs_le.2 ⟨by nlinarith only [H], by nlinarith only [H]⟩
    have hα := SmallB151.two_sub_alphaC_mem n hn c hc
    have hpu : |partialU R φ p| ≤ B*X^(-1:ℝ) :=
      (RiiOwnerB.duPhi_bound_of_asymptotic hX hX1 hcn (by linarith only [hα.1])
        hRiiDuphi.1.le (hRiiDuphi.2.1 p hp)).trans
        (mul_le_mul_of_nonneg_right hB4 (by positivity))
    have hp1 : |partialU R (partialV R φ) p| ≤ B*(X^q+Y^(N-1)*X^(-3/2:ℝ)) := by
      have H := (hScalarFirst.2.1 p hp).2.2.trans (mul_le_mul_of_nonneg_right hB5 (by positivity))
      convert H using 1
      ring
    have hp2 : |partialU R (partialV R (partialV R φ)) p| ≤ B*(X^(2*q+1)+Y^(N-2)*X^(-3/2:ℝ)) := by
      have H := (hScalarSecond.2.1 p hp).2.2.2.trans (mul_le_mul_of_nonneg_right hB6 (by positivity))
      convert H using 1
      ring
    exact scalarThird_source_kernel hn hc hΛ hsol hrpos hp hX hY.le hm.le hB
      (hinv (-5/2) (by norm_num) hB1) (hinv (-3/2) (by norm_num) hB2)
      (hinv (-1/2) (by norm_num) hB3) hrv hr2 hr3 hpu hp1 hp2
  · obtain ⟨r0, ru0, hrc, _, hre, _, hrbd⟩ := hRiiC0B.2.2
    obtain ⟨_, _, γ0, rv0, Ω0, q0, _, _, hrvc, _, _, _, hrve, _⟩ := hRiiC0X
    obtain ⟨rvv0, ruu0, hrvvc, _, hrvve, _⟩ := hRadiusSecond.2.2
    obtain ⟨ruuv0, ruvv0, rvvv0, _, _, hrvvvc, _, _, hrvvve⟩ := hRadiusThird.2.2
    obtain ⟨pu0, hpuc, hpue, _⟩ := hRiiDuphi.2.2
    obtain ⟨pv0, puv0, _, hpuvc, _, hpuve⟩ := hScalarFirst.2.2
    obtain ⟨pvv0, puvv0, _, hpuvvc, _, hpuvve⟩ := hScalarSecond.2.2.2
    have hr0pos : ∀ p ∈ R ∪ coneC0Minus uIn, 0 < r0 p := by
      intro p hp
      rcases hp with hp | hp
      · rw [hre hp]; exact hrpos p hp
      · exact (mul_pos (inv_pos.2 hRiiC0B.1) (abs_pos.2 hp.2.1.ne)).trans_le (hrbd p hp).1.1
    exact scalarThird_integrand_continuous_extension hn hc hΛ hsol hrc hrvc hrvvc hrvvvc
      hpuc hpuvc hpuvvc hr0pos hre hrve hrvve hrvvve hpue hpuve hpuvve

/-- Graph node RII-D3PHI (RII-MAIN-GAPS 7.4, arXiv v1 L.1843): the
literal twice-differentiated scalar transport integral has exactly the three
source powers and a joint continuous extension to C0-minus. The explicit
coefficient uses only n, Lambda and the source predecessor coefficients,
without dependence on either sign of c, the initial time, fields or point.
Every named unproved predecessor retains its entire source conclusion. -/
theorem riiD3Phi_of_inputs :
    let K := Classical.choose (regionII_monomial_geometry n hn Λ hΛ)
    let B := 1 + |C0| + |(C0⁻¹)^(-5/2:ℝ)| + |(C0⁻¹)^(-3/2:ℝ)| + |(C0⁻¹)^(-1/2:ℝ)| + |1+Cdu| + |C1φ| + |C2φ| + |C2r| + |C3r|
    let C := B^5 * 424 * (1+K)^(6*(n:ℝ))
    let R := regionIIV n c Λ uIn
    let g := fun p => partialV R (partialV R (fun q =>
      (1/(2*Real.sqrt (r q))) * partialV R r q * partialU R φ q)) p
    0 < C ∧
    (∀ p ∈ R, let m := |uCurve c Λ (-|p.2|^(2*n))|;
      |∫ t in uCurve c Λ (-|p.2|^(2*n))..p.1, g (t,p.2)| ≤
        C * (|p.1|^(3*c^2+7/2) + |p.2|^(2*(n:ℝ)-3)*m^(-1:ℝ) +
          |p.1|^(c^2+3/2)*|p.2|^((n:ℝ)-2)*m^(-1/2:ℝ))) ∧
    ∃ I : ℝ × ℝ → ℝ, ContinuousOn I (R ∪ coneC0Minus uIn) ∧
      EqOn I (fun p => ∫ t in uCurve c Λ (-|p.2|^(2*n))..p.1, g (t,p.2)) R := by
  intro K B C R g
  have hB : 0 < B := by dsimp [B]; positivity
  have hgeom := Classical.choose_spec (regionII_monomial_geometry n hn Λ hΛ)
  have hK : 0 < K := hgeom.1
  have hnR : (4:ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨hkernel, G, hGc, hGe⟩ := scalarThird_source_estimate n hn Λ hΛ
    C0 Cdu C1φ C2r C2φ C3r c hc uIn huIn Ω2 r φ hSolSource hRiiSm
    hRiiC0B hRiiC0X hRadiusSecond hScalarFirst hScalarSecond hRadiusThird hRiiDuphi
  refine ⟨by dsimp [C]; positivity, ?_, ?_⟩
  · intro p hp m
    have hhor := RiiOwnerB.regionIIV_horizontal hn hc hΛ hp
    obtain ⟨hX,hX1,hY,hm,hmX,hcurve⟩ := hgeom.2 c hc uIn huIn p hp
    have ha : uCurve c Λ (-|p.2|^(2*n)) < 0 := SmallB151.uCurve_neg hΛ.ne
      (neg_neg_of_pos (pow_pos hY _)).ne
    have H := scalarThird_integral_bound (n:ℝ) hnR hhor.1 ha hX1 hY hK
      (show 0 ≤ B^5 by positivity) hcurve (g := fun t => g (t,p.2)) ?_
    · rw [← hc] at H
      exact H
    · intro t ht
      have htneg : t < 0 := ht.2.trans_lt ha
      have H := hkernel (t,p.2) (hhor.2 t ht)
      dsimp only at H ⊢
      rw [hc] at H
      simpa only [abs_of_neg htneg] using H
  · have hbd : ∀ p ∈ R, ‖G p‖ ≤ B^5*53*(1+K)^(6*(n:ℝ)) := by
      intro p hp
      obtain ⟨hX,hX1,hY,hm,hmX,hcurve⟩ := hgeom.2 c hc uIn huIn p hp
      have H := hkernel p hp
      dsimp only at H
      rw [hc] at H
      have HM := scalarThird_kernel_bound (n:ℝ) hnR hX hX1 hY hm hmX hK hcurve
      rw [hGe hp, Real.norm_eq_abs]
      have HH := H.trans (mul_le_mul_of_nonneg_left HM (show 0 ≤ B^5 by positivity))
      simpa only [mul_assoc] using HH
    have hbdQ : ∀ p ∈ R ∪ coneC0Minus uIn, ‖G p‖ ≤ B^5*53*(1+K)^(6*(n:ℝ)) :=
      RiiOwnerB.regionII_boundary_le hn hc hΛ hGc.norm continuousOn_const hbd
    exact scalarThird_integral_continuous_extension hn hc hΛ hGc hGe hbdQ

end SourceContracts

end CriticalCollapse.RiiOwnerC
