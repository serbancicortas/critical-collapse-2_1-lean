module

public import CriticalCollapse.Proofs.P66ExtA.ApplicationContracts
public import CriticalCollapse.Proofs.P66ExtA.SizeUniform

@[expose] public section
namespace CriticalCollapse.P66ExtA
open Set Geom LocRi191 C3xCont212
set_option autoImplicit false

/-- Graph node P:exterior-region-epsilon-proposition#extra-commutation-c3
(TeX L.2803–2808; P66-BOOTSTRAP §§1.3, 2.12; P66-CLOSE §5.1):
all printed radius, lapse and scalar rows on the full natural width.
The generalized-bootstrap input is its entire direct conclusion from
ApplicationContracts, including maximality, full domain, positivity,
attainment of all three data and every C2 row. P52P-TOP retains class-3
regularity and all four estimates, including its mixed scalar estimate.
P66-B retains B1, both B3 asymptotics and every comparability clause.
The proof projects the analytic rows only after receiving these full
predecessor conclusions. The size constant precedes the cone, data and
epsilon. Actual predecessor instantiations remain explicit obligations. -/
theorem exteriorRegionEpsilonProposition_extraCommutationC3_from_full_contracts
    : ∀ {q Λ CH CP CT CB : ℝ}, 0 < CH → 0 ≤ CP → 0 ≤ CT → 0 ≤ CB →
    ∃ C > 0, ∀ (a ε₀ : ℝ)
      (b W : ℝ → ℝ) (XB XL : ℝ → ℝ → ℝ × ℝ × ℝ),
    let K := fun ε => exteriorRectangle a (b ε) (W ε)
    let Dev := fun ε => BackwardDevelopment 2 Λ (K ε) (dataR a (b ε) 0 (W ε)) ∅ (fun _ => 0)
      (fun p => Real.exp (rectangleDatum (b ε) (XB ε) (XL ε) p).2.1)
      (fun p => (rectangleDatum (b ε) (XB ε) (XL ε) p).1)
      (fun p => (rectangleDatum (b ε) (XB ε) (XL ε) p).2.2)
    0 < ε₀ →
    (∀ ε ∈ Ioo 0 ε₀, W ε ≤ 1) →
    ∀ (_hGeneralizedAuxBootstrap :
    ∀ ε ∈ Ioo 0 ε₀,
      ∃ d : Dev ε,
        IsMaximalBackwardDevelopment d ∧ d.domain = K ε ∧
        IsDoubleNullSolution 2 Λ (K ε) d.lapse d.radius d.scalar ∧
        (∀ p ∈ K ε, 0 < d.radius p) ∧
        EqOn d.lapse
          (fun p => Real.exp (rectangleDatum (b ε) (XB ε) (XL ε) p).2.1)
          (dataR a (b ε) 0 (W ε)) ∧
        EqOn d.radius (fun p => (rectangleDatum (b ε) (XB ε) (XL ε) p).1)
          (dataR a (b ε) 0 (W ε)) ∧
        EqOn d.scalar (fun p => (rectangleDatum (b ε) (XB ε) (XL ε) p).2.2)
          (dataR a (b ε) 0 (W ε)) ∧
        (let K := K ε
         ∀ p ∈ K,
        (2 * CH)⁻¹ * |p.1| ^ (q+2) ≤ partialV (K) d.radius p ∧
        partialV (K) d.radius p ≤ 2 * CH * |p.1| ^ (q+2) ∧
        (2 * CH)⁻¹ * |p.1| ≤ d.radius p ∧ d.radius p ≤ 2 * CH * |p.1| ∧
        (2 * CH)⁻¹ ≤ -partialU (K) d.radius p ∧
        -partialU (K) d.radius p ≤ 2 * CH ∧
        (∀ m ∈ Icc (1 : ℕ) 3,
          |((partialV (K))^[m] d.radius) p| ≤
            CP * |p.1| ^ ((m : ℝ)*(q+1)+1)) ∧
        (∀ i ≤ 1,
          |((partialV (K))^[i] d.radius) p -
            ((partialV (K))^[i] d.radius) (p.1,0)| ≤
              CP * p.2 * |p.1| ^ (((i : ℝ)+1)*(q+1)+1)) ∧
        (2 * CH)⁻¹ * |p.1| ^ q ≤ d.lapse p ∧ d.lapse p ≤ 2 * CH * |p.1| ^ q ∧
        (∀ j ∈ Icc (1 : ℕ) 2,
          |((partialV (K))^[j] (fun p => Real.log (d.lapse p))) p| ≤
            CP * |p.1| ^ ((j : ℝ)*(q+1))) ∧
        (∀ j ∈ Icc (1 : ℕ) 2,
          |((partialV (K))^[j] d.scalar) p| ≤
            CP * |p.1| ^ ((j : ℝ)*(q+1))) ∧
        |partialU (K) d.scalar p| ≤ CP * |p.1| ^ (-1 : ℝ) ∧
        (∀ i ≤ 1,
          |partialU (K)
              ((partialV (K))^[i] d.scalar) p -
            partialU (K)
              ((partialV (K))^[i] d.scalar) (p.1,0)| ≤
                CP * p.2 * |p.1| ^ (((i : ℝ)+1)*(q+1)-1)) ∧
        (∀ i ≤ 1,
          |partialU (K)
              ((partialV (K))^[i] d.radius) p -
            partialU (K)
              ((partialV (K))^[i] d.radius) (p.1,0)| ≤
                CP * p.2 * |p.1| ^ (((i : ℝ)+1)*(q+1)))))
    (_hP52PTop : ∀ ε ∈ Ioo 0 ε₀, ∀ d : Dev ε,
      IsMaximalBackwardDevelopment d → d.domain = K ε →
      IsDoubleNullSolution 3 Λ (K ε) d.lapse d.radius d.scalar ∧
      ∀ p ∈ K ε,
        |((partialV (K ε))^[3] d.scalar) p| ≤ CT * |p.1| ^ (3*(q+1)) ∧
        |((partialV (K ε))^[3] (fun p => Real.log (d.lapse p))) p| ≤
          CT * |p.1| ^ (3*(q+1)) ∧
        |((partialV (K ε))^[4] d.radius) p| ≤ CT * |p.1| ^ (4*(q+1)+1) ∧
        |partialU (K ε)
          ((partialV (K ε))^[2] d.scalar) p| ≤ CT * |p.1| ^ (2*(q+1)-1))
    (_hP66B : ∀ ε ∈ Ioo 0 ε₀, ∀ d : Dev ε,
      IsMaximalBackwardDevelopment d → d.domain = K ε →
      ∀ u ∈ Icc a (b ε),
      |partialU (K ε) d.scalar (u,0)| ≤ CB * |u| ^ (-1 : ℝ) ∧
      |partialU (K ε) d.radius (u,0) + 1/2| ≤ CB * |u| ^ (q+1) ∧
      |d.radius (u,0) + u/2| ≤ CB * |u| ^ (q+2) ∧
      (CB * |a| ^ (q+1) ≤ 1/4 →
        |u|/4 ≤ d.radius (u,0) ∧ d.radius (u,0) ≤ 3*|u|/4 ∧
        1/4 ≤ -partialU (K ε) d.radius (u,0) ∧
        -partialU (K ε) d.radius (u,0) ≤ 3/4)),
    ∀ ε ∈ Ioo 0 ε₀,
      let K := K ε
      ∃ d : Dev ε,
        IsMaximalBackwardDevelopment d ∧ d.domain = K ∧
        (∀ p ∈ K, 0 < d.radius p) ∧
      EqOn d.lapse
        (fun p => Real.exp (rectangleDatum (b ε) (XB ε) (XL ε) p).2.1)
        (dataR a (b ε) 0 (W ε)) ∧
      EqOn d.radius (fun p => (rectangleDatum (b ε) (XB ε) (XL ε) p).1)
        (dataR a (b ε) 0 (W ε)) ∧
      EqOn d.scalar (fun p => (rectangleDatum (b ε) (XB ε) (XL ε) p).2.2)
        (dataR a (b ε) 0 (W ε)) ∧
      IsDoubleNullSolution 3 Λ K d.lapse d.radius d.scalar ∧
      ∀ p ∈ K,
        |d.radius p + p.1/2| ≤ C * |p.1| ^ (q+2) ∧
        |partialU K d.radius p + 1/2| ≤ C * |p.1| ^ (q+1) ∧
        C⁻¹ * |p.1| ^ (q+2) ≤ partialV K d.radius p ∧
        partialV K d.radius p ≤ C * |p.1| ^ (q+2) ∧
        (∀ i ≤ 4, |((partialV K)^[i] d.radius) p| ≤
          C * |p.1| ^ ((i : ℝ)*(q+1)+1)) ∧
        C⁻¹ * |p.1| ^ q ≤ d.lapse p ∧ d.lapse p ≤ C * |p.1| ^ q ∧
        (∀ j ∈ Icc (1 : ℕ) 3,
          |((partialV K)^[j] (fun p => Real.log (d.lapse p))) p| ≤
            C * |p.1| ^ ((j : ℝ)*(q+1))) ∧
        (∀ j ∈ Icc (1 : ℕ) 3,
          |((partialV K)^[j] d.scalar) p| ≤
            C * |p.1| ^ ((j : ℝ)*(q+1))) ∧
        |partialU K d.scalar p| ≤ C * |p.1| ^ (-1 : ℝ) := by
  intro q Λ CH CP CT CB hCH hCP hCT hCB
  obtain ⟨C,hC,hSize⟩ := exteriorSize_uniform_of_inputs (q := q) (Λ := Λ) hCH hCP hCT hCB
  refine ⟨C,hC,?_⟩
  intro a ε₀ b W XB XL
  dsimp only
  intro hε₀ hW hGeneralizedAuxBootstrap hP52PTop hP66B ε hε
  obtain ⟨d,hmax,hEq,hsol,hpos,hΩdata,hrdata,hφdata,hP⟩ :=
    hGeneralizedAuxBootstrap ε hε
  have hT := hP52PTop ε hε d hmax hEq
  have hS := hSize a (b ε) (W ε) (hW ε hε) d.lapse d.radius d.scalar
    ⟨hsol,hP⟩ hT (hP66B ε hε d hmax hEq)
  exact ⟨d,hmax,hEq,hpos,hΩdata,hrdata,hφdata,hS⟩

end CriticalCollapse.P66ExtA
