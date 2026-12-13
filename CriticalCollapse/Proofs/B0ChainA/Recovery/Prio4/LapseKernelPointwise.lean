module

public import Mathlib

public import CriticalCollapse.Proofs.B0ChainA.Recovery.Prio4.LapseJets
public import CriticalCollapse.Proofs.RiiOwnerC.FourthRadiusSource
public import CriticalCollapse.Proofs.RiiOwnerC.ScalarThirdSource
public import CriticalCollapse.Proofs.B0ChainA.Recovery.Prio3.CombinedPolynomial
public import CriticalCollapse.Proofs.B0ChainA.Recovery.Prio3.CombinedKernel

@[expose] public section
namespace CriticalCollapse.B0ChainARecovery.Prio4
open Set DoubleNull RiiOwnerC Filter Topology
open scoped ContDiff

section SourceJets
variable (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0)
  (C0 Cv C2r C1φ C2φ C2ℓ C3r C3φ Cdu Cs B : ℝ)
  (c : ℝ) (hc : c^2=(2*(n:ℝ)-1)/(2*n))
  (uIn : ℝ) (huIn : uIn ∈ Ico (-1:ℝ) 0) (Ω2 r φ Ω2I : ℝ × ℝ → ℝ)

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

variable (hRiiDuphi :
    0 < Cdu ∧
    (∀ p ∈ regionIIV n c Λ uIn,
      |partialU (regionIIV n c Λ uIn) φ p - c/(|p.1|)| ≤ Cdu*|p.1|^(1-alphaC c)) ∧
    ∃ F : ℝ × ℝ → ℝ, ContinuousOn F (regionIIV n c Λ uIn ∪ coneC0Minus uIn) ∧
      EqOn F (partialU (regionIIV n c Λ uIn) φ) (regionIIV n c Λ uIn) ∧
      ∀ p ∈ coneC0Minus uIn, |F p - c/(|p.1|)| ≤ Cdu*|p.1|^(1-alphaC c))

variable (hSmall : ∀ p ∈ regionIIV n c Λ uIn,
  |partialU (regionIIV n c Λ uIn) φ p+c*partialU (regionIIV n c Λ uIn) r p/r p| ≤
    Cs*|p.1|^(1-alphaC c))
variable (hB : 1 ≤ B)
  (b0 : |Λ/2| ≤ B)
  (b1 : C0 ≤ B)
  (b2 : Cv ≤ B)
  (b3 : C2ℓ ≤ B)
  (b4 : C2r ≤ B)
  (b5 : C1φ ≤ B)
  (b6 : C2φ*(C0⁻¹)^(-1/2:ℝ) ≤ B)
  (b7 : C3φ*(C0⁻¹)^(-1/2:ℝ) ≤ B)
  (b8 : C3r ≤ B)
  (b9 : 1+Cdu ≤ B)
  (b10 : Cs ≤ B)
  (b11 : C2φ ≤ B)

include hn hΛ hc huIn hSolSource hRiiSm hRiiC0B hLapseV hRadiusSecond
  hScalarFirst hScalarSecond hLapseSecond hRThird hDv3Phi hRiiDuphi hSmall hB
  b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11

/-- Analytic actual-jet assembly for the cancelled transport at paper
L.1793--1813. Every named graph input retains its full conclusion; the
small-coefficient inequality is an analytic input supplied internally by the
unconditional source adapter. This helper is not a conditional node export. -/
theorem lapseKernel_pointwise :
    let K := Classical.choose (regionII_monomial_geometry n hn Λ hΛ)
    let P := regionIIV n c Λ uIn
    let g := partialU P ((partialV P)^[3] (fun q => Real.log (Ω2 q)+2*c*φ q))
    ∀ p ∈ P, let X := |p.1|; let Y := |p.2|;
      let m := |uCurve c Λ (-|p.2|^(2*n))|;
      let beta := (6*(n:ℝ)-1)/(4*(n:ℝ)^2);
      |g p| ≤ (B^4*76*(1+K)^(4*(n:ℝ)))*(X^(3*c^2+2)+Y^((n:ℝ)-2)*m^(-1/2:ℝ)+
        X^(-3/2:ℝ)*Y^((n:ℝ)-2)+X^(beta-3/2)*Y^((n:ℝ)-3)) := by
  intro K P g
  have hsub : P ⊆ (fun p : ℝ × ℝ => (p.1,coordV n p.2)) ''
      (regionI c Λ uIn ∪ regionII c Λ uIn) := by
    rintro p ⟨q,hq,rfl⟩
    exact ⟨q,Or.inr hq,rfl⟩
  have hP := Model2.isDoubleNullSolution_mono
    (solution_all_orders hSolSource hRiiSm 4 (by norm_num)) hsub
    (RiiOwnerB.regionIIV_calculus hn hc hΛ).1
  have hcl := (RiiOwnerB.regionIIV_calculus (uIn:=uIn) hn hc hΛ).2
  have hgeom := Classical.choose_spec (regionII_monomial_geometry n hn Λ hΛ)
  have hrpos : ∀ p ∈ P, 0 < r p := by
    intro p hp
    exact (mul_pos (inv_pos.mpr hRiiC0B.1) (hgeom.2 c hc uIn huIn p hp).1).trans_le
      (hRiiC0B.2.1 p hp).1.1
  have he (p : ℝ × ℝ) (hp : p ∈ P) :=
    Prio3.lapseThird_combined_source (c:=c) hP hcl hp (hrpos p hp).ne'
  have hnR : (4:ℝ) ≤ n := by exact_mod_cast hn
  have hcHi : c^2 < 1 := by rw [hc]; exact (div_lt_one (by positivity)).2 (by linarith only [hnR])
  have hcn : |c| ≤ 1 := abs_le.2 ⟨by nlinarith only [hcHi],by nlinarith only [hcHi]⟩
  have hβ : (6*(n:ℝ)-1)/(4*(n:ℝ)^2)=2-alphaC c := by
    simpa only [alphaC] using (Energy2.two_sub_alpha_eq n (by omega : 1 ≤ n) c hc).symm
  intro p hp X Y m beta
  have hC0 : 0 < C0 := hRiiC0B.1
  obtain ⟨hX,hX1,hY,hm,hmX,hcurve⟩ := hgeom.2 c hc uIn huIn p hp
  have liftBound {a w L : ℝ} (hb : L ≤ B) (hw : 0 ≤ w) (h : a ≤ L*w) : a ≤ B*w :=
    h.trans (mul_le_mul_of_nonneg_right hb hw)
  have HC := hRiiC0B.2.1 p hp
  have HF := hScalarFirst.2.1 p hp
  have HS := hScalarSecond.2.1 p hp
  have HL := hLapseSecond.2.1 p hp
  have HR := hRadiusSecond.2.1 p hp
  have HR3 := hRThird.2.1 p hp
  have HP3 := (hDv3Phi.2.1 p hp).2
  have hrv : |partialV P r p| ≤ B*(X^(c^2+2)+Y^(2*(n:ℝ)-1)) := by
    rw [abs_of_pos ((by positivity : 0 < C0⁻¹*(X^(c^2+2)+Y^(2*(n:ℝ)-1))).trans_le HC.2.2.1.1)]
    exact liftBound b1 (by positivity) HC.2.2.1.2
  have hz : |(r p)⁻¹| ≤ B*X^(-1:ℝ) := by
    rw [abs_of_pos (inv_pos.mpr (hrpos p hp)),Real.rpow_neg_one]
    have H := inv_anti₀ (mul_pos (inv_pos.mpr hRiiC0B.1) hX) HC.1.1
    simp only [mul_inv_rev,inv_inv] at H
    exact H.trans (by simpa only [mul_comm] using mul_le_mul_of_nonneg_right b1 (inv_nonneg.mpr hX.le))
  have hpu : |partialU P φ p| ≤ B*X^(-1:ℝ) :=
    liftBound b9 (by positivity) (RiiOwnerB.duPhi_bound_of_asymptotic hX hX1 hcn
      (by linarith [(SmallB151.two_sub_alphaC_mem n hn c hc).1]) hRiiDuphi.1.le (hRiiDuphi.2.1 p hp))
  have hsmall : |partialU P φ p+c*partialU P r p/r p| ≤ B*X^(beta-1) := by
    rw [show beta-1=1-alphaC c by dsimp [beta]; rw [hβ]; ring]
    exact liftBound b10 (by positivity) (hSmall p hp)
  have hpv : |partialV P φ p| ≤ B*(X^(c^2+1)+Y^((n:ℝ)-1)*X^(-1/2:ℝ)) := by
    convert liftBound b5 (by positivity) HF.2.1 using 1 <;> ring
  have hpuv : |partialU P (partialV P φ) p| ≤ B*(X^c^2+Y^((n:ℝ)-1)*X^(-3/2:ℝ)) := by
    convert liftBound b5 (by positivity) HF.2.2 using 1 <;> ring
  have hpuvv : |partialU P (partialV P (partialV P φ)) p| ≤
      B*(X^(2*c^2+1)+Y^((n:ℝ)-2)*X^(-3/2:ℝ)) := by
    convert liftBound b11 (by positivity) HS.2.2.2 using 1 <;> ring
  have hpvv : |partialV P (partialV P φ) p| ≤
      B*(X^(2*c^2+2)+Y^((n:ℝ)-2)*X^(-1/2:ℝ)) := by
    have H := unweight_sqrt_bound hX (inv_pos.mpr hRiiC0B.1) HC.1.1 HS.2.2.1
    have e : X^(-1/2:ℝ)*X^(2*c^2+5/2)=X^(2*c^2+2) := by
      rw [← Real.rpow_add hX]; congr 1; ring
    have H' : |partialV P (partialV P φ) p| ≤
        (C2φ*(C0⁻¹)^(-1/2:ℝ))*(X^(2*c^2+2)+Y^((n:ℝ)-2)*X^(-1/2:ℝ)) := by
      apply H.trans_eq
      calc
        _ = (C2φ*(C0⁻¹)^(-1/2:ℝ))*(X^(-1/2:ℝ)*X^(2*c^2+5/2)+Y^((n:ℝ)-2)*X^(-1/2:ℝ)) := by dsimp only [X,Y,m]; simp only [neg_div,Real.rpow_two]; ring
        _ = _ := by rw [e]
    exact liftBound b6 (by positivity) H'
  have hpvvv : |partialV P (partialV P (partialV P φ)) p| ≤ B*
      (X^(3*c^2+3)+Y^((n:ℝ)-3)*X^(-1/2:ℝ)+Y^((n:ℝ)-2)*m^(-1/2:ℝ)*X^(c^2+1)) := by
    simp only [← Real.rpow_natCast,Nat.cast_sub (by omega : 3 ≤ n),
      Nat.cast_sub (by omega : 2 ≤ n),Nat.cast_ofNat,neg_div] at HP3
    simp only [Real.rpow_natCast,Real.rpow_two] at HP3
    have H := unweight_sqrt_bound hX (inv_pos.mpr hRiiC0B.1) HC.1.1 HP3
    have e : X^(-1/2:ℝ)*X^(3*c^2+7/2)=X^(3*c^2+3) := by
      rw [← Real.rpow_add hX]; congr 1; ring
    have e' : X^(-1/2:ℝ)*X^(c^2+3/2)=X^(c^2+1) := by
      rw [← Real.rpow_add hX]; congr 1; ring
    have H' : |partialV P (partialV P (partialV P φ)) p| ≤
        (C3φ*(C0⁻¹)^(-1/2:ℝ))*(X^(3*c^2+3)+Y^((n:ℝ)-3)*X^(-1/2:ℝ)+Y^((n:ℝ)-2)*m^(-1/2:ℝ)*X^(c^2+1)) := by
      apply H.trans_eq
      calc
        _ = (C3φ*(C0⁻¹)^(-1/2:ℝ))*(X^(-1/2:ℝ)*X^(3*c^2+7/2)+Y^((n:ℝ)-3)*X^(-1/2:ℝ)+
          Y^((n:ℝ)-2)*m^(-1/2:ℝ)*(X^(-1/2:ℝ)*X^(c^2+3/2))) := by dsimp only [X,Y,m]; simp only [neg_div,Real.rpow_two]; ring
        _ = _ := by rw [e,e']
    exact liftBound b7 (by positivity) H'
  have hrvv := liftBound b4 (by positivity) HR.1
  have hrvvv := liftBound b8 (by positivity) HR3.2.2
  have hruv := liftBound b1 (by positivity) HC.2.2.2.2.2
  have hruvv := liftBound b8 (by positivity) HR3.2.1
  simp only [← Real.rpow_natCast,Nat.cast_sub (by omega : 1 ≤ n),Nat.cast_one,neg_div]
    at hruvv
  simp only [Real.rpow_natCast,Real.rpow_two] at hruvv
  have hlv : |partialV P (fun q => Real.log (Ω2 q)) p| ≤
      B*(X^(c^2+1)+Y^((n:ℝ)-1)*m^(-1/2:ℝ)) := by
    have H := (hLapseV.2.1 p hp).2
    simp only [← Real.rpow_natCast,Nat.cast_sub (by omega : 1 ≤ n),Nat.cast_one,neg_div] at H
    simp only [Real.rpow_natCast,Real.rpow_two] at H
    have H' : |partialV P (fun q => Real.log (Ω2 q)) p| +
        |partialV P (fun q => Real.log (Ω2 q)) (uCurve c Λ (-|p.2|^(2*n)),p.2)| ≤
        Cv*(X^(c^2+1)+Y^((n:ℝ)-1)*m^(-1/2:ℝ)) := by
      simpa only [neg_div,Real.rpow_two] using H
    exact liftBound b2 (by positivity) ((le_add_of_nonneg_right (abs_nonneg _)).trans H')
  have hlvv := liftBound b3 (by positivity) HL.2.2
  have ho : |Ω2 p| ≤ B*X^c^2 := by
    rw [abs_of_pos (hP.2.2.2.2.2.1 p hp)]
    exact liftBound b1 (by positivity) HC.2.2.2.1.2
  have hovv : |partialV P (partialV P Ω2) p| ≤ B^3*
      (X^c^2*(X^(2*c^2+2)+Y^((n:ℝ)-2)*m^(-1/2:ℝ)+
        (X^(c^2+1)+Y^((n:ℝ)-1)*m^(-1/2:ℝ))^2)) := by
    rw [lapseSecond_from_log hP.2.1 (hP.2.2.1.of_le (by norm_num))
      (fun q hq => hP.2.2.2.2.2.1 q hq) hp,abs_mul]
    have hb0 : 0 ≤ B := by linarith only [hB]
    have hb23 : B^2 ≤ B^3 := by nlinarith only [mul_nonneg (sq_nonneg B) (sub_nonneg.mpr hB)]
    calc
      _ ≤ (B*X^c^2)*(B*(X^(2*c^2+2)+Y^((n:ℝ)-2)*m^(-1/2:ℝ))+
          (B*(X^(c^2+1)+Y^((n:ℝ)-1)*m^(-1/2:ℝ)))^2) := by
        apply mul_le_mul ho _ (abs_nonneg _) (by positivity)
        apply (abs_add_le _ _).trans
        simp only [abs_sq]
        apply add_le_add hlvv
        simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) (by positivity)).2 hlv
      _ = B^2*(X^c^2*(X^(2*c^2+2)+Y^((n:ℝ)-2)*m^(-1/2:ℝ)))+
        B^3*(X^c^2*(X^(c^2+1)+Y^((n:ℝ)-1)*m^(-1/2:ℝ))^2) := by dsimp only [X,Y,m]; simp only [neg_div,Real.rpow_two]; ring
      _ ≤ B^3*(X^c^2*(X^(2*c^2+2)+Y^((n:ℝ)-2)*m^(-1/2:ℝ)))+
        B^3*(X^c^2*(X^(c^2+1)+Y^((n:ℝ)-1)*m^(-1/2:ℝ))^2) := by gcongr
      _ = _ := by dsimp only [X,Y,m]; simp only [neg_div,Real.rpow_two]; ring
  have hrr2 : |partialV P (partialV P r) p| ≤
      B*(X^(2*c^2+3)+Y^((n:ℝ)-1)*m^(-1/2:ℝ)*X^(c^2+2)+Y^(2*(n:ℝ)-2)) := by
    convert! hrvv using 1 <;> dsimp only [X,Y,m] <;> simp only [neg_div,Real.rpow_two] <;> ring
  have hrr3 : |partialV P (partialV P (partialV P r)) p| ≤
      B*(X^(3*c^2+4)+Y^((n:ℝ)-2)*m^(-1/2:ℝ)*X^(c^2+2)+Y^(2*(n:ℝ)-3)) := by
    convert! hrvvv using 1 <;> dsimp only [X,Y,m] <;> simp only [neg_div,Real.rpow_two] <;> ring
  have hruvN : |partialU P (partialV P r) p| ≤ B*X^(c^2+1) := hruv
  have hruvvN : |partialU P (partialV P (partialV P r)) p| ≤
      B*(X^(2*c^2+2)+Y^((n:ℝ)-1)*m^(-1/2:ℝ)*X^(c^2+1)) := by
    simpa only [neg_div,Real.rpow_two] using hruvv
  have HE := he p hp
  dsimp only at HE
  have HB := Prio3.combinedThird_polynomial_bound hB hcn b0
    (by positivity) (by positivity) (by positivity) (by positivity)
    (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
    (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
    hovv hz hsmall hpu hpv hpvv hpvvv hpuv hpuvv hrv hrr2 hrr3 hruvN hruvvN
  have hK : 0 < K := hgeom.1
  have HK := Prio3.combinedThird_kernel_weights (n:ℝ) (by exact_mod_cast hn) (K:=K)
    hX hX1 hY hm hmX hK hcurve
  simp only [← hc] at HK
  have hpow (a : ℝ) : X^(-1:ℝ)*X^(a+1)=X^a := by
    rw [← Real.rpow_add hX]; congr 1; ring
  have hR2 : X^(-1:ℝ)*(X^(2*c^2+2)+Y^((n:ℝ)-1)*m^(-1/2:ℝ)*X^(c^2+1)) =
      X^(2*c^2+1)+Y^((n:ℝ)-1)*m^(-1/2:ℝ)*X^c^2 := by
    calc
      _ = X^(-1:ℝ)*X^((2*c^2+1)+1)+
        Y^((n:ℝ)-1)*m^(-1/2:ℝ)*(X^(-1:ℝ)*X^(c^2+1)) := by ring
      _ = _ := by rw [hpow,hpow]
  have hR1 : 2*X^(-1:ℝ)*X^(c^2+1)=2*X^c^2 := by
    calc
      _ = 2*(X^(-1:ℝ)*X^(c^2+1)) := by ring
      _ = _ := by rw [hpow]
  have hi2 : X^(-2:ℝ)=X^(-1:ℝ)*X^(-1:ℝ) := by
    rw [← Real.rpow_add hX]; congr 1; ring
  have hSix : X^(-1:ℝ)*(X^(3*c^2+4)+Y^((n:ℝ)-2)*m^(-1/2:ℝ)*X^(c^2+2)+Y^(2*(n:ℝ)-3))*X^(-1:ℝ) =
      (X^(3*c^2+4)+Y^((n:ℝ)-2)*m^(-1/2:ℝ)*X^(c^2+2)+Y^(2*(n:ℝ)-3))*X^(-2:ℝ) := by
    rw [hi2]; ring
  rw [hR2,hR1,hSix] at HB
  change |g p| ≤ _
  dsimp only [g]
  rw [HE]
  apply le_trans (b:=_) (by convert! HB using 1 <;> simp only [div_eq_mul_inv] <;> ring)
  convert! mul_le_mul_of_nonneg_left HK (by positivity : 0 ≤ B^4) using 1 <;>
    dsimp only [X,Y,m,beta,K] <;> simp only [neg_div,Real.rpow_two] <;> ring


include hRiiC0X

/-- Continuous-coefficient assembly for the cancelled lapse transport at
arXiv v1 L.1872. All coefficients are extensions of actual lower jets; no
extended representative is differentiated. -/
theorem lapseKernel_continuous :
    let P := regionIIV n c Λ uIn
    let g := partialU P ((partialV P)^[3] (fun q => Real.log (Ω2 q)+2*c*φ q))
    ∃ G : ℝ × ℝ → ℝ, ContinuousOn G (P ∪ coneC0Minus uIn) ∧ EqOn G g P := by
  intro P g
  have hsub : P ⊆ (fun p : ℝ × ℝ => (p.1,coordV n p.2)) ''
      (regionI c Λ uIn ∪ regionII c Λ uIn) := by
    rintro p ⟨q,hq,rfl⟩
    exact ⟨q,Or.inr hq,rfl⟩
  have hP := Model2.isDoubleNullSolution_mono
    (solution_all_orders hSolSource hRiiSm 4 (by norm_num)) hsub
    (RiiOwnerB.regionIIV_calculus hn hc hΛ).1
  have hcl := (RiiOwnerB.regionIIV_calculus (uIn:=uIn) hn hc hΛ).2
  have hgeom := Classical.choose_spec (regionII_monomial_geometry n hn Λ hΛ)
  have hrpos : ∀ p ∈ P, 0 < r p := by
    intro p hp
    exact (mul_pos (inv_pos.mpr hRiiC0B.1) (hgeom.2 c hc uIn huIn p hp).1).trans_le
      (hRiiC0B.2.1 p hp).1.1
  have he (p : ℝ × ℝ) (hp : p ∈ P) :=
    Prio3.lapseThird_combined_source (c:=c) hP hcl hp (hrpos p hp).ne'
  have hnR : (4:ℝ) ≤ n := by exact_mod_cast hn
  have hcHi : c^2 < 1 := by rw [hc]; exact (div_lt_one (by positivity)).2 (by linarith only [hnR])
  have hcn : |c| ≤ 1 := abs_le.2 ⟨by nlinarith only [hcHi],by nlinarith only [hcHi]⟩
  have hβ : (6*(n:ℝ)-1)/(4*(n:ℝ)^2)=2-alphaC c := by
    simpa only [alphaC] using (Energy2.two_sub_alpha_eq n (by omega : 1 ≤ n) c hc).symm
  obtain ⟨r0,ru0,hrc,hruc,ere,erue,hrbd⟩ := hRiiC0B.2.2
  obtain ⟨_,_,gamma0,rv0,o0,ruv0,_,_,hrvc,hoc,hruvc,_,erve,eoe,eruve,_⟩ := hRiiC0X
  obtain ⟨rvv0,ruu0,hrvvc,_,ervve,_⟩ := hRadiusSecond.2.2
  obtain ⟨ruuv0,ruvv0,rvvv0,_,hruvvc,hrvvvc,_,eruvve,ervvve⟩ := hRThird.2.2
  obtain ⟨pu0,hpuc,epue,_⟩ := hRiiDuphi.2.2
  obtain ⟨pv0,puv0,hpvc,hpuvc,epve,epuve⟩ := hScalarFirst.2.2
  obtain ⟨pvv0,puvv0,hpvvc,hpuvvc,epvve,epuvve⟩ := hScalarSecond.2.2.2
  obtain ⟨pvvv0,hpvvvc,epvvve⟩ := hDv3Phi.2.2
  obtain ⟨lv0,hlvc,elve⟩ := hLapseV.2.2.2
  obtain ⟨luv0,lvv0,_,hlvvc,_,elvve⟩ := hLapseSecond.2.2
  have hr0pos : ∀ p ∈ P ∪ coneC0Minus uIn, 0 < r0 p := by
    intro p hp
    rcases hp with hp | hp
    · rw [ere hp]; exact hrpos p hp
    · exact (mul_pos (inv_pos.mpr hRiiC0B.1) (abs_pos.mpr hp.2.1.ne)).trans_le (hrbd p hp).1.1
  have hzi := hrc.inv₀ (fun p hp => (hr0pos p hp).ne')
  let G := fun p => (Λ/2)*(o0 p*(lvv0 p+(lv0 p)^2))-
    (pu0 p+c*ru0 p*(r0 p)⁻¹)*pvvv0 p-
    (puvv0 p+c*ruvv0 p*(r0 p)⁻¹)*pv0 p-
    (2*puv0 p+2*c*ruv0 p*(r0 p)⁻¹)*pvv0 p-
    5*c*rv0 p*(r0 p)⁻¹*puvv0 p-4*c*rvv0 p*(r0 p)⁻¹*puv0 p-
    c*rvvv0 p*(r0 p)⁻¹*pu0 p
  refine ⟨G,?_,?_⟩
  · dsimp only [G]
    have h0 := (hoc.mul (hlvvc.add (hlvc.pow 2))).const_mul (Λ/2)
    have h1 := (hpuc.add ((hruc.const_mul c).mul hzi)).mul hpvvvc
    have h2 := (hpuvvc.add ((hruvvc.const_mul c).mul hzi)).mul hpvc
    have h3 := ((hpuvc.const_mul 2).add ((hruvc.const_mul (2*c)).mul hzi)).mul hpvvc
    have h4 := ((hrvc.const_mul (5*c)).mul hzi).mul hpuvvc
    have h5 := ((hrvvc.const_mul (4*c)).mul hzi).mul hpuvc
    have h6 := ((hrvvvc.const_mul c).mul hzi).mul hpuc
    exact (((((h0.sub h1).sub h2).sub h3).sub h4).sub h5).sub h6
  · intro p hp
    dsimp only [G]
    rw [ere hp,erue hp,erve hp,eoe hp,eruve hp,ervve hp,eruvve hp,ervvve hp,
      epue hp,epve hp,epuve hp,epvve hp,epuvve hp,epvvve hp,elve hp,elvve hp]
    dsimp only [g]
    rw [he p hp,lapseSecond_from_log hP.2.1 (hP.2.2.1.of_le (by norm_num))
      (fun q hq => hP.2.2.2.2.2.1 q hq) hp]
    ring

end SourceJets
end CriticalCollapse.B0ChainARecovery.Prio4
