module

public import CriticalCollapse.Proofs.BnChainB.CommonSecondStripBounds
public import CriticalCollapse.Proofs.BnChainB.SecondStripSeam

@[expose] public section
namespace CriticalCollapse.BnChainB
open Set Function B0 B0x287 Elem BnChainA DoubleNull Rrx294

/-- Graph node BNCD-H5 (LAST6-CLOSE §3.2). The common-coordinate
transfer uses the prescribed physical seam and the cone time of BN-01.
The native strip estimates are the weighted inputs to the transfer. -/
theorem bncdH5_on_prescribed_second_strip_of_weighted_rows
    {n : ℕ} (hn : 4 ≤ n) {Λ : ℝ} (hΛ : Λ < 0) :
    ∃ U > 0, ∀ {uIn V0 κ : ℝ},
    uIn < 0 → |uIn| ≤ U → 0 < V0 →
    ∀ {Ω r φ : ℝ × ℝ → ℝ},
    (IsDoubleNullSolution 3 Λ (b0P n uIn V0) Ω r φ ∧
      (∀ k : ℕ,
        ContDiffOn ℝ k (paperLapse n Ω) (b0D uIn) ∧
        ContDiffOn ℝ k (fun p => r (toUV n p)) (b0D uIn) ∧
        ContDiffOn ℝ k (fun p => φ (toUV n p)) (b0D uIn)) ∧
      ∀ u ∈ Ico uIn 0,
        r (u,b0VGamma n u) = 0 ∧
        hawkingMass Λ (b0P n uIn V0) Ω r (u,b0VGamma n u) = 0 ∧
        φ (u,b0VGamma n u) = -b0c n * Real.log (-u) ∧
        partialV (b0P n uIn V0) r (u,b0VGamma n u) /
          (2*(n:ℝ)*|b0VGamma n u|^(2*(n:ℝ)-1)) = 1/2) →
    (∀ p ∈ regionExt uIn V0,
      κ/4*|p.1|^(b0c n^2+2) ≤ partialV (regionExt uIn V0) r p ∧
      0 < κ/4*|p.1|^(b0c n^2+2)) →
    ∀ {εa εb εfam vStar A : ℝ},
    0 < εa → εb < εfam → εfam ≤ min (1/16 : ℝ) (eps1 uIn) →
    vStar < 0 → 1 ≤ A →
    let a := b0c n ^ (2 : ℕ)
    let H := bnc01CommonCoordinate n vStar
    let g := fun ε V =>
      (2*|uEps ε|^a/
        (Ω (uEps ε,V)/partialV (b0P n uIn V0) r (uEps ε,V)))^(ε*(2-ε))
    let F := fun ε V => ∫ t in (0:ℝ)..V, g ε t
    let Vε := fun ε => epsilonVSeam n (b0c n) Λ ε
    let t₀ := (2:ℝ)^(-(1/εa))
    ∃ K ≥ (1:ℝ), ∃ B ≥ (1:ℝ),
    let D₁ := A*((1+B^((2*n : ℕ)-1))+
      (1+B^((n : ℕ)-1)*t₀^(-(1/2 : ℝ)))+
      (1+B^((n : ℝ)-1-(n : ℝ)/(a+2))))
    let M := stripConstant A K t₀ a D₁
    1 ≤ M ∧ ∀ ε ∈ Icc εa εb,
      ∀ Ωε rε φε : ℝ × ℝ → ℝ,
      let W := Icc (F ε (Vε ε)) 0
      let J := Icc (H (Vε ε)) (H 0)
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
  obtain ⟨U, hU, hUone, seam⟩ := bncdH5_physical_second_strip_seam hn hΛ
  refine ⟨U, hU, ?_⟩
  intro uIn V0 κ hu hSize hV0 Ω r φ hB0Sol hB0Extpos εa εb εfam vStar A
    hεa hεb hFam hvStar hA
  have huOne : -1 < uIn := by
    have habs := hSize.trans_lt hUone
    rw [abs_of_neg hu] at habs
    linarith only [habs]
  have ranges (ε : ℝ) (hε : ε ∈ Icc εa εb) :
      uEps ε ∈ Ioo uIn 0 ∧
      epsilonVSeam n (b0c n) Λ ε ∈ Ioo (b0VGamma n (uEps ε)) 0 := by
    have hεfam := hε.2.trans_lt hεb
    exact seam hu hSize (hεa.trans_le hε.1)
      (hεfam.le.trans (hFam.trans (min_le_left _ _)))
      (hεfam.trans_le (hFam.trans (min_le_right _ _)))
  obtain ⟨K, hK, B, hB, hM, bounds⟩ :=
    bncdH5_on_common_second_strip_of_weighted_rows hn hΛ hu hV0 hB0Sol hB0Extpos
      huOne hεa hvStar hA (fun ε hε => (ranges ε hε).1)
  exact ⟨K, hK, B, hB, hM, fun ε hε =>
    bounds ε hε _ ⟨(ranges ε hε).2.1.le, (ranges ε hε).2.2⟩⟩

end CriticalCollapse.BnChainB
