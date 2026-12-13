module

public import CriticalCollapse.Proofs.BnChainA.AssemblyChartBounds
public import CriticalCollapse.Proofs.Rrx294.ParameterCurve

@[expose] public section
namespace CriticalCollapse.BnChainA
open Set Geom BnChainB Elem Rrx294 NCData

/-- Graph node BNASM-C0, fixed-cone assembly.
The four regional lower bounds, already transferred to the old V
representation of a single radius, cover the whole retained initial cone.
The actual BNC-01 coordinate gives the simultaneous positive bound in ξ.
The four constants stand before epsilon and the perturbed fields. -/
theorem bnasmC0_assemble_retained_cone {n : ℕ} (hn : 1 ≤ n)
    {Λ uIn vStar B εStar cI cS c₂ c₃ : ℝ}
    (hu : uIn ≤ vStar) (hvStar : vStar < 0) (hB : 0 ≤ B)
    (hcI : 0 < cI) (hcS : 0 < cS) (hc₂ : 0 < c₂) (hc₃ : 0 < c₃) :
    let H := bnc01CommonCoordinate n vStar
    let J := Icc (B0.b0VGamma n uIn) B
    ∃ c₀ > 0,
    ∀ ε ∈ Ioo 0 εStar, uIn < uEps ε → uEps ε ≤ vStar →
    let a := B0.b0VGamma n uIn
    let L := GammaCe.inverseOutgoingChart n (vCurveEps (b0c n) Λ ε uIn)
    let M := epsilonVSeam n (b0c n) Λ ε
    let K := kM uIn (uEps ε) (H B)
    let S := bndRetainedOldV n uIn (uEps ε) B
    ∀ Ω r φ : ℝ × ℝ → ℝ,
    IsDoubleNullSolution 3 Λ K Ω r φ →
    (∀ V ∈ Icc a L, cI ≤ partialV S (paperChartField H r) (uIn,V)) →
    (∀ V ∈ Icc L M, cS ≤ partialV S (paperChartField H r) (uIn,V)) →
    (∀ V ∈ Icc M 0, c₂ ≤ partialV S (paperChartField H r) (uIn,V)) →
    (∀ V ∈ Icc 0 B, c₃ ≤ partialV S (paperChartField H r) (uIn,V)) →
    (∀ V ∈ J, c₀ ≤ partialV S (paperChartField H r) (uIn,V)) ∧
    ∀ ξ ∈ Icc uIn (H B), c₀ ≤ partialV K r (uIn,ξ) := by
  intro H J
  let a := B0.b0VGamma n uIn
  have hab : a < B :=
    (B0.b0Vchart_neg (hu.trans_lt hvStar)).trans_le hB
  obtain ⟨C,hC,hfactors⟩ := bnasm_fixed_chart_factors hn hvStar hab
  have ha : H a = uIn := bnc01_common_centre hn hvStar hu
  have hd := (bnc01_common_compact_charts hn hvStar hab).1
  let d := min (min cI cS) (min c₂ c₃)
  have hdpos : 0 < d := lt_min (lt_min hcI hcS) (lt_min hc₂ hc₃)
  refine ⟨min d (d/C),lt_min hdpos (div_pos hdpos hC),?_⟩
  intro ε _ huε hεs a' L M K S Ω r φ hs hI hS h₂ h₃
  have lower : ∀ V ∈ J, d ≤ partialV S (paperChartField H r) (uIn,V) := by
    intro V hV
    by_cases hVL : V ≤ L
    · exact ((min_le_left _ _).trans (min_le_left _ _)).trans (hI V ⟨hV.1,hVL⟩)
    by_cases hVM : V ≤ M
    · exact ((min_le_left _ _).trans (min_le_right _ _)).trans
        (hS V ⟨le_of_not_ge hVL,hVM⟩)
    by_cases hV0 : V ≤ 0
    · exact ((min_le_right _ _).trans (min_le_left _ _)).trans
        (h₂ V ⟨le_of_not_ge hVM,hV0⟩)
    · exact ((min_le_right _ _).trans (min_le_right _ _)).trans
        (h₃ V ⟨le_of_not_ge hV0,hV.2⟩)
  refine ⟨fun V hV => (min_le_left _ _).trans (lower V hV),?_⟩
  intro ξ hξ
  have hξ' : ξ ∈ Icc (H a) (H B) := by rwa [ha]
  let V := Function.invFunOn H J ξ
  have hV : V ∈ J := hd.mapsTo_inv hξ'
  have hImage : H V = ξ := hd.rightInvOn hξ'
  rw [← hImage]
  have hp : (uIn,V) ∈ S := ⟨le_rfl,huε.le,hV.1,hV.2⟩
  obtain ⟨he,hchart⟩ := bndO1_source_chart hn huε hεs hvStar hB
  have hSource := bn05_paper_representation (by rwa [he] : DoubleNull.IsNullReparam 4 id id H
    (Function.invFunOn H J) (Icc uIn (uEps ε)) (Icc uIn (uEps ε)) J (Icc uIn (H B))
    (paperChartDomain (Icc uIn (uEps ε)) J H K) K) hs
  rw [he] at hSource
  have hcov := (DoubleNull.partials_r_of_reparam (k := 3) hchart (by norm_num)
    hSource.2.1 (hSource.2.2.2.1.of_le (by norm_num)) (fun _ _ => rfl) hp).2
  change partialV K r (uIn,H V) =
    derivWithin (Function.invFunOn H J) (Icc uIn (H B)) (H V) *
      partialV S (paperChartField H r) (uIn,V) at hcov
  change bnc01CommonCoordinate n vStar a = uIn at ha
  rw [ha] at hfactors
  have hF := hfactors V hV
  rw [hcov]
  apply (min_le_right _ _).trans
  rw [div_eq_mul_inv, mul_comm d C⁻¹]
  exact mul_le_mul hF.2.2.2.2.2.1 (lower V hV) hdpos.le hF.2.1.le

end CriticalCollapse.BnChainA
