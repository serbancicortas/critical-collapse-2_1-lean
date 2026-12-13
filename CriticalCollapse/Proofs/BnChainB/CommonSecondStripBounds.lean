module

public import CriticalCollapse.Proofs.BnChainB.CommonLateOutgoingChart
public import CriticalCollapse.Proofs.BnChainB.SecondStripClosedBounds

@[expose] public section
namespace CriticalCollapse.BnChainB
open Set Function B0 B0x287 Elem BnChainA DoubleNull

/-- Graph node BNCD-H5 (LAST6-CLOSE §3.2), chart application.
One constant controls the estimates on the actual common-coordinate image of
the second strip, given the native weighted rows on the closed strip.
The source lapse is transformed using the Jacobian of the native integral. -/
theorem bncdH5_on_common_second_strip_of_weighted_rows {n : ℕ} (hn : 4 ≤ n)
    {Λ uIn V0 κ : ℝ} (hΛ : Λ < 0) (huIn : uIn < 0) (hV0 : 0 < V0)
    {Ω r φ : ℝ × ℝ → ℝ}
    (hB0Sol : IsDoubleNullSolution 3 Λ (b0P n uIn V0) Ω r φ ∧
      (∀ k : ℕ,
        ContDiffOn ℝ k (paperLapse n Ω) (b0D uIn) ∧
        ContDiffOn ℝ k (fun p => r (toUV n p)) (b0D uIn) ∧
        ContDiffOn ℝ k (fun p => φ (toUV n p)) (b0D uIn)) ∧
      ∀ u ∈ Ico uIn 0,
        r (u,b0VGamma n u) = 0 ∧
        hawkingMass Λ (b0P n uIn V0) Ω r (u,b0VGamma n u) = 0 ∧
        φ (u,b0VGamma n u) = -b0c n * Real.log (-u) ∧
        partialV (b0P n uIn V0) r (u,b0VGamma n u) /
          (2*(n:ℝ)*|b0VGamma n u|^(2*(n:ℝ)-1)) = 1/2)
    (hB0Extpos : ∀ p ∈ regionExt uIn V0,
      κ/4*|p.1|^(b0c n^2+2) ≤ partialV (regionExt uIn V0) r p ∧
      0 < κ/4*|p.1|^(b0c n^2+2))
    (huIn1 : -1 < uIn) {εa εb vStar A : ℝ}
    (hεa : 0 < εa) (hvStar : vStar < 0) (hA : 1 ≤ A)
    (hTime : ∀ ε ∈ Icc εa εb, uEps ε ∈ Ioo uIn 0) :
    let a := b0c n ^ (2 : ℕ)
    let H := bnc01CommonCoordinate n vStar
    let g := fun ε V =>
      (2*|uEps ε|^a/
        (Ω (uEps ε,V)/partialV (b0P n uIn V0) r (uEps ε,V)))^(ε*(2-ε))
    let F := fun ε V => ∫ t in (0:ℝ)..V, g ε t
    let t₀ := (2:ℝ)^(-(1/εa))
    ∃ K ≥ (1:ℝ), ∃ B ≥ (1:ℝ),
    let D₁ := A*((1+B^((2*n : ℕ)-1))+
      (1+B^((n : ℕ)-1)*t₀^(-(1/2 : ℝ)))+
      (1+B^((n : ℝ)-1-(n : ℝ)/(a+2))))
    let M := stripConstant A K t₀ a D₁
    1 ≤ M ∧ ∀ ε ∈ Icc εa εb, ∀ Vε ∈ Ico (b0VGamma n (uEps ε)) 0,
      ∀ Ωε rε φε : ℝ × ℝ → ℝ,
      let W := Icc (F ε Vε) 0
      let J := Icc (H Vε) (H 0)
      let I := Icc uIn (uEps ε)
      let D := I ×ˢ W
      let P := I ×ˢ J
      let x := F ε ∘ invFunOn H (Icc (b0VGamma n (uEps ε)) V0)
      let Ωξ := paperChartLapse J x Ωε
      let rξ := paperChartField x rε
      let φξ := paperChartField x φε
      IsDoubleNullSolution 3 Λ D Ωε rε φε →
      (∀ p ∈ D,
        |p.1|^a/A ≤ Ωε p ∧ Ωε p ≤ A*|p.1|^a ∧ 0 ≤ rε p ∧
        |rε p-|p.1|/2| ≤ A*|p.1|^(a+2) ∧
        |partialV D rε p| ≤ A*(|p.1|^(a+2)+|p.2|^((2*n : ℕ)-1)) ∧
        |partialV D φε p| ≤ A*(|p.1|^(a+1)+|p.2|^((n : ℕ)-1)*|p.1|^(-(1/2 : ℝ))) ∧
        |partialV D (fun q => Real.log (Ωε q)) p| ≤
          A*(|p.1|^(a+1)+|p.2|^((n : ℝ)-1-(n : ℝ)/(a+2)))) →
      ∀ p ∈ P,
        M⁻¹ ≤ Ωξ p ∧ Ωξ p ≤ M ∧ 0 ≤ rξ p ∧ rξ p ≤ M ∧
        |partialV P rξ p|+|partialV P φξ p|+
          |partialV P (fun q => Real.log (Ωξ q)) p| ≤ M := by
  intro a H g F t₀
  obtain ⟨K,hK,B,hB,hchart⟩ := bncdH5_negative_outgoing_chart hn hΛ huIn hV0
    hB0Sol hB0Extpos huIn1 hεa hvStar (fun ε hε => ⟨(hTime ε hε).1.le,(hTime ε hε).2⟩)
  refine ⟨K,hK,B,hB,le_max_left _ _,?_⟩
  intro ε hε Vε hVε Ωε rε φε W J I D P x Ωξ rξ φξ hsol hrows
  obtain ⟨hw,hWidth,hEndpoints,hMap,hDeriv⟩ := hchart ε hε Vε hVε
  have ha : 0 < a := (by norm_num : (0 : ℝ) < 7/8).trans_le (b0Par_c_sq_mem n hn).1.1
  exact (bncdH5_closed_strip_of_weighted_rows hn ha hA hK hB hεa hε huIn1
    (hTime ε hε).1 hw hWidth hEndpoints hMap hsol hDeriv hrows).2

end CriticalCollapse.BnChainB
