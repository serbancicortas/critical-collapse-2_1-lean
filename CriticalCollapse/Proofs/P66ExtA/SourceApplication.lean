module

public import CriticalCollapse.Proofs.P66ExtA.ApplicationContracts
public import CriticalCollapse.Proofs.P66ExtA.SizeUniform

@[expose] public section
namespace CriticalCollapse.P66ExtA
open Set Geom LocRi191 C3xCont212
set_option autoImplicit false

/-- Graph nodes P66-APP and
P:exterior-region-epsilon-proposition#extra-commutation-c3
(P66-BOOTSTRAP §§1.3–1.4, 2.12; P66-CLOSE §6): apply the full
P52P E/A/P/BS3/N output and the full P52P-TOP and P66-B conclusions
to the same maximal development. The complete application output,
attained edge data and every printed double-null size row are retained.
The common size constant is chosen before all endpoints, widths, data
and epsilon. Actual TRANS/CORNER/B/STRIP2-G instantiation of P52P and
TOP remains a predecessor obligation; no local improvement projection
is substituted for their full conclusions. -/
theorem p66App_from_full_bootstrap_contracts
    : ∀ {q Λ CH CP CT CB : ℝ}, 0 < CH → 0 ≤ CP → 0 ≤ CT → 0 ≤ CB →
    ∃ C > 0, ∀ (δ₁ δ₂ U a ε₀ : ℝ)
      (b W : ℝ → ℝ) (XB XL : ℝ → ℝ → ℝ × ℝ × ℝ),
    let K := fun ε => exteriorRectangle a (b ε) (W ε)
    let Dev := fun ε => BackwardDevelopment 2 Λ (K ε) (dataR a (b ε) 0 (W ε)) ∅ (fun _ => 0)
      (fun p => Real.exp (rectangleDatum (b ε) (XB ε) (XL ε) p).2.1)
      (fun p => (rectangleDatum (b ε) (XB ε) (XL ε) p).1)
      (fun p => (rectangleDatum (b ε) (XB ε) (XL ε) p).2.2)
    0 < ε₀ →
    (∀ ε ∈ Ioo 0 ε₀, W ε ≤ 1) →
    ∀ (_hP52P :
    0 < U ∧ U ≤ 1 ∧
    ∀ ε ∈ Ioo 0 ε₀,
      let K := K ε
      ∃ d : Dev ε,
        IsMaximalBackwardDevelopment d ∧ d.domain = K ∧
        IsDoubleNullSolution 2 Λ K d.lapse d.radius d.scalar ∧
        (∀ p ∈ K, 0 < d.radius p) ∧
        (∀ j, ∀ p ∈ K,
          exteriorBootstrapQ K d.lapse d.radius d.scalar (q+1) δ₁ δ₂ (b ε) j p ≤ 1/2) ∧
        (∀ p ∈ K,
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
                CP * p.2 * |p.1| ^ (((i : ℝ)+1)*(q+1)))) ∧
        (∀ G, IsCompact G → IsBPast K G → G ⊆ d.domain →
          (∀ j, ∀ p ∈ G,
            exteriorBootstrapQ d.domain d.lapse d.radius d.scalar (q+1) δ₁ δ₂ (b ε) j p ≤ 1) →
          ∀ p ∈ G,
            (2*CH)⁻¹*|b ε| ≤ d.radius p ∧
            (2*CH)⁻¹*|b ε|^(q+2) ≤ partialV d.domain d.radius p ∧ d.lapse p ≤ 2*CH) ∧
        (∀ j, ContinuousOn
          (exteriorBootstrapQ d.domain d.lapse d.radius d.scalar (q+1) δ₁ δ₂ (b ε) j) d.domain) ∧
        (∀ p ∈ d.domain, ∃ M ≥ 0, ∀ z ∈ exteriorRectangle p.1 (b ε) p.2,
          |((partialV d.domain)^[2] (exteriorRenormalized d.domain d.scalar)) z| ≤ M*z.2))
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
    0 < ε₀ ∧ 0 < U ∧ U ≤ 1 ∧
    ∀ ε ∈ Ioo 0 ε₀,
      let K := K ε
      ∃ d : Dev ε,
        IsMaximalBackwardDevelopment d ∧ d.domain = K ∧
        IsDoubleNullSolution 2 Λ K d.lapse d.radius d.scalar ∧
        (∀ p ∈ K, 0 < d.radius p) ∧
        (∀ j, ∀ p ∈ K,
          exteriorBootstrapQ K d.lapse d.radius d.scalar (q+1) δ₁ δ₂ (b ε) j p ≤ 1/2) ∧
        (∀ p ∈ K,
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
                CP * p.2 * |p.1| ^ (((i : ℝ)+1)*(q+1)))) ∧
        (∀ G, IsCompact G → IsBPast K G → G ⊆ d.domain →
          (∀ j, ∀ p ∈ G,
            exteriorBootstrapQ d.domain d.lapse d.radius d.scalar (q+1) δ₁ δ₂ (b ε) j p ≤ 1) →
          ∀ p ∈ G,
            (2*CH)⁻¹*|b ε| ≤ d.radius p ∧
            (2*CH)⁻¹*|b ε|^(q+2) ≤ partialV d.domain d.radius p ∧ d.lapse p ≤ 2*CH) ∧
        (∀ j, ContinuousOn
          (exteriorBootstrapQ d.domain d.lapse d.radius d.scalar (q+1) δ₁ δ₂ (b ε) j) d.domain) ∧
        (∀ p ∈ d.domain, ∃ M ≥ 0, ∀ z ∈ exteriorRectangle p.1 (b ε) p.2,
          |((partialV d.domain)^[2] (exteriorRenormalized d.domain d.scalar)) z| ≤ M*z.2) ∧
        (IsDoubleNullSolution 3 Λ K d.lapse d.radius d.scalar ∧
          ∀ p ∈ K,
            |((partialV K)^[3] d.scalar) p| ≤ CT*|p.1|^(3*(q+1)) ∧
            |((partialV K)^[3] (fun p => Real.log (d.lapse p))) p| ≤ CT*|p.1|^(3*(q+1)) ∧
            |((partialV K)^[4] d.radius) p| ≤ CT*|p.1|^(4*(q+1)+1) ∧
            |partialU K ((partialV K)^[2] d.scalar) p| ≤ CT*|p.1|^(2*(q+1)-1)) ∧
        (∀ p ∈ K,
          |d.radius p+p.1/2| ≤ C*|p.1|^(q+2) ∧
          |partialU K d.radius p+1/2| ≤ C*|p.1|^(q+1)) ∧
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
  intro δ₁ δ₂ U a ε₀ b W XB XL
  dsimp only
  intro hε₀ hW hP52P hTop hB
  refine ⟨hε₀,hP52P.1,hP52P.2.1,?_⟩
  intro ε hε
  obtain ⟨d,hmax,hEq,hsol,hpos,hA,hP,hBS,hN,hRate⟩ := hP52P.2.2 ε hε
  have hT := hTop ε hε d hmax hEq
  have hS := hSize a (b ε) (W ε) (hW ε hε) d.lapse d.radius d.scalar
    ⟨hsol,hP⟩ hT (hB ε hε d hmax hEq)
  exact ⟨d,hmax,hEq,hsol,hpos,hA,hP,hBS,hN,hRate,hT,
    (fun p hp => ⟨(hS.2 p hp).1,(hS.2 p hp).2.1⟩),
    d.data.1,d.data.2.1,d.data.2.2,hS⟩

end CriticalCollapse.P66ExtA
