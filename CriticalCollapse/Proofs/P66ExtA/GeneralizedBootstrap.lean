module

public import CriticalCollapse.Proofs.P66ExtA.BootstrapClosure

@[expose] public section
namespace CriticalCollapse.P66ExtA
open Set Geom LocRi191 C3xCont212

/-- Graph node P:exterior-region-epsilon-proposition#generalized-aux-bootstrap
(P66-BOOTSTRAP §2.10–2.11): full-natural-width C2 existence, attainment
of the constrained edge data and every P1–P5 pointwise row, conditionally
on the explicit P52P/N and endpoint-jet analytic projections. Constants
CH and CP are fixed before the data instance; W is never decreased.
This consumer does not prove or assume an actual full-width solution. -/
theorem exteriorRegionEpsilonProposition_generalizedAuxBootstrap_of_inputs {a b W Λ CH CP β δ₁ δ₂ : ℝ}
    (hb : b < 0) (hΛ : Λ < 0) (hCH : 0 < CH)
    {XB XL : ℝ → ℝ × ℝ × ℝ}
    (hData : RectangleData 2 a b 0 W XB XL) :
    let K := kR a b 0 W
    let Dev := BackwardDevelopment 2 Λ K (dataR a b 0 W) ∅ (fun _ => 0)
      (fun p => Real.exp (rectangleDatum b XB XL p).2.1)
      (fun p => (rectangleDatum b XB XL p).1)
      (fun p => (rectangleDatum b XB XL p).2.2)
    ∀ (_hP52PN : ∀ d : Dev, IsMaximalBackwardDevelopment d →
        ∀ j, ContinuousOn (exteriorBootstrapQ d.domain d.lapse d.radius d.scalar β δ₁ δ₂ b j) d.domain)
      (_hP52P : ∀ d : Dev, IsMaximalBackwardDevelopment d →
        ∀ G, IsCompact G → IsBPast K G → G ⊆ d.domain →
        (∀ j, ∀ p ∈ G, exteriorBootstrapQ d.domain d.lapse d.radius d.scalar β δ₁ δ₂ b j p ≤ 1) →
        ∀ j, ∀ p ∈ G, exteriorBootstrapQ d.domain d.lapse d.radius d.scalar β δ₁ δ₂ b j p ≤ 1/2)
      (_hP52PPreliminary : ∀ d : Dev, IsMaximalBackwardDevelopment d →
        ∀ G, IsCompact G → IsBPast K G → G ⊆ d.domain →
        (∀ j, ∀ p ∈ G, exteriorBootstrapQ d.domain d.lapse d.radius d.scalar β δ₁ δ₂ b j p ≤ 1) →
        ∀ p ∈ G, (2*CH)⁻¹*|b| ≤ d.radius p ∧ d.lapse p ≤ 2*CH)
      (_hCornerJets : ∀ d : Dev, IsMaximalBackwardDevelopment d →
        (∀ i ≤ 1, |((partialV d.domain)^[i+2] d.radius) (b,0)| ≤
          |b|^(((i : ℝ)+1)*β+1+δ₁)/2) ∧
        (∀ i ≤ 1, |((partialV d.domain)^[i+1] (fun p => Real.log (d.lapse p))) (b,0)| ≤
          |b|^((i : ℝ)*β+δ₂)/2))
      (_hP52PPointwise : ∀ d : Dev, IsMaximalBackwardDevelopment d →
        ∀ G, IsCompact G → IsBPast K G → G ⊆ d.domain →
        (∀ j, ∀ p ∈ G, exteriorBootstrapQ d.domain d.lapse d.radius d.scalar β δ₁ δ₂ b j p ≤ 1) →
        ∀ p ∈ G,
        (2 * CH)⁻¹ * |p.1| ^ ((β-1)+2) ≤ partialV (d.domain) d.radius p ∧
        partialV (d.domain) d.radius p ≤ 2 * CH * |p.1| ^ ((β-1)+2) ∧
        (2 * CH)⁻¹ * |p.1| ≤ d.radius p ∧ d.radius p ≤ 2 * CH * |p.1| ∧
        (2 * CH)⁻¹ ≤ -partialU (d.domain) d.radius p ∧
        -partialU (d.domain) d.radius p ≤ 2 * CH ∧
        (∀ m ∈ Icc (1 : ℕ) 3,
          |((partialV (d.domain))^[m] d.radius) p| ≤
            CP * |p.1| ^ ((m : ℝ)*((β-1)+1)+1)) ∧
        (∀ i ≤ 1,
          |((partialV (d.domain))^[i] d.radius) p -
            ((partialV (d.domain))^[i] d.radius) (p.1,0)| ≤
              CP * p.2 * |p.1| ^ (((i : ℝ)+1)*((β-1)+1)+1)) ∧
        (2 * CH)⁻¹ * |p.1| ^ (β-1) ≤ d.lapse p ∧ d.lapse p ≤ 2 * CH * |p.1| ^ (β-1) ∧
        (∀ j ∈ Icc (1 : ℕ) 2,
          |((partialV (d.domain))^[j] (fun p => Real.log (d.lapse p))) p| ≤
            CP * |p.1| ^ ((j : ℝ)*((β-1)+1))) ∧
        (∀ j ∈ Icc (1 : ℕ) 2,
          |((partialV (d.domain))^[j] d.scalar) p| ≤
            CP * |p.1| ^ ((j : ℝ)*((β-1)+1))) ∧
        |partialU (d.domain) d.scalar p| ≤ CP * |p.1| ^ (-1 : ℝ) ∧
        (∀ i ≤ 1,
          |partialU (d.domain)
              ((partialV (d.domain))^[i] d.scalar) p -
            partialU (d.domain)
              ((partialV (d.domain))^[i] d.scalar) (p.1,0)| ≤
                CP * p.2 * |p.1| ^ (((i : ℝ)+1)*((β-1)+1)-1)) ∧
        (∀ i ≤ 1,
          |partialU (d.domain)
              ((partialV (d.domain))^[i] d.radius) p -
            partialU (d.domain)
              ((partialV (d.domain))^[i] d.radius) (p.1,0)| ≤
                CP * p.2 * |p.1| ^ (((i : ℝ)+1)*((β-1)+1)))),
    ∃ d : Dev, IsMaximalBackwardDevelopment d ∧ d.domain = K ∧
      IsDoubleNullSolution 2 Λ K d.lapse d.radius d.scalar ∧
      (∀ p ∈ K, 0 < d.radius p) ∧
      EqOn d.lapse (fun p => Real.exp (rectangleDatum b XB XL p).2.1) (dataR a b 0 W) ∧
      EqOn d.radius (fun p => (rectangleDatum b XB XL p).1) (dataR a b 0 W) ∧
      EqOn d.scalar (fun p => (rectangleDatum b XB XL p).2.2) (dataR a b 0 W) ∧
      ∀ p ∈ K,
        (2 * CH)⁻¹ * |p.1| ^ ((β-1)+2) ≤ partialV (d.domain) d.radius p ∧
        partialV (d.domain) d.radius p ≤ 2 * CH * |p.1| ^ ((β-1)+2) ∧
        (2 * CH)⁻¹ * |p.1| ≤ d.radius p ∧ d.radius p ≤ 2 * CH * |p.1| ∧
        (2 * CH)⁻¹ ≤ -partialU (d.domain) d.radius p ∧
        -partialU (d.domain) d.radius p ≤ 2 * CH ∧
        (∀ m ∈ Icc (1 : ℕ) 3,
          |((partialV (d.domain))^[m] d.radius) p| ≤
            CP * |p.1| ^ ((m : ℝ)*((β-1)+1)+1)) ∧
        (∀ i ≤ 1,
          |((partialV (d.domain))^[i] d.radius) p -
            ((partialV (d.domain))^[i] d.radius) (p.1,0)| ≤
              CP * p.2 * |p.1| ^ (((i : ℝ)+1)*((β-1)+1)+1)) ∧
        (2 * CH)⁻¹ * |p.1| ^ (β-1) ≤ d.lapse p ∧ d.lapse p ≤ 2 * CH * |p.1| ^ (β-1) ∧
        (∀ j ∈ Icc (1 : ℕ) 2,
          |((partialV (d.domain))^[j] (fun p => Real.log (d.lapse p))) p| ≤
            CP * |p.1| ^ ((j : ℝ)*((β-1)+1))) ∧
        (∀ j ∈ Icc (1 : ℕ) 2,
          |((partialV (d.domain))^[j] d.scalar) p| ≤
            CP * |p.1| ^ ((j : ℝ)*((β-1)+1))) ∧
        |partialU (d.domain) d.scalar p| ≤ CP * |p.1| ^ (-1 : ℝ) ∧
        (∀ i ≤ 1,
          |partialU (d.domain)
              ((partialV (d.domain))^[i] d.scalar) p -
            partialU (d.domain)
              ((partialV (d.domain))^[i] d.scalar) (p.1,0)| ≤
                CP * p.2 * |p.1| ^ (((i : ℝ)+1)*((β-1)+1)-1)) ∧
        (∀ i ≤ 1,
          |partialU (d.domain)
              ((partialV (d.domain))^[i] d.radius) p -
            partialU (d.domain)
              ((partialV (d.domain))^[i] d.radius) (p.1,0)| ≤
                CP * p.2 * |p.1| ^ (((i : ℝ)+1)*((β-1)+1))) := by
  dsimp only
  intro hN hP hPre hCorner hPoints
  obtain ⟨d,hmax,hEq,hsol,hpos,hQ⟩ :=
    exteriorBootstrap_fullWidth_of_inputs hb hΛ hCH hData hN hP hPre hCorner
  refine ⟨d,hmax,hEq,hsol,hpos,d.data.1,d.data.2.1,d.data.2.2,?_⟩
  apply hPoints d hmax (kR a b 0 W) (isCompact_kR a b 0 W)
    ⟨Subset.rfl,by intro p hp z hz _; exact hz⟩ (by rw [hEq])
  intro j p hp
  have hh := hQ j p hp
  have hh' : exteriorBootstrapQ d.domain d.lapse d.radius d.scalar β δ₁ δ₂ b j p ≤ 1/2 := by
    simpa only [hEq] using hh
  exact hh'.trans (by norm_num)

end CriticalCollapse.P66ExtA
