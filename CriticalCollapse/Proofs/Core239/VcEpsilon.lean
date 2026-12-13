module

public import CriticalCollapse.Proofs.Core239.VcConstants
public import CriticalCollapse.Proofs.Core239.VcSmallness

@[expose] public section
namespace CriticalCollapse.Core239
open Set YClass GAb1 ReadyD179 Inv216

/-- The top Holder radius R of the CTX-VC pinned ball, with CY=9+M' supplied by the split Y2 estimate. H denotes
the old second-derivative Holder seminorm; K₂ is the old C² bound. -/
noncomputable def vcRadius (Λ α K₂ H M : ℝ) : ℝ :=
  2 * cA2 α * ((9 + bigM2 Λ (K₂ + 1)) * M + 4 * vcC0 Λ α (K₂ + 1)) + H

/-- The coefficient of ε^β in the datum-dependent contraction term
of CTX-VC, bounded using the whole
allowed width 2η̄ rather than the particular old width 2η₀. -/
noncomputable def vcDatumFactor (Λ α K₂ M : ℝ) : ℝ :=
  ctxAb1CA α * 1344 * M * vcK Λ (K₂ + 1) ^ 4 * (2 * vcEtaBar Λ α (K₂ + 1))

/-- The extension length of CTX-VC with
exact node constant scope (K₂,H,M,gap,α,|Λ|). It is fixed independently
of η₀ and of the functions. The cap ε≤η̄ gives δ≤2η̄ whenever η₀≤η̄. -/
noncomputable def vcEpsilon (Λ α K₂ H M gap : ℝ)
    (hα : 1 / 2 < α ∧ α < 1) (hK₂ : 1 ≤ K₂) (hgap : 0 < gap) : ℝ :=
  Classical.choose (ctxVc_chooseEpsilon
    (β := α - 1 / 2) (η := vcEtaBar Λ α (K₂ + 1)) (K := K₂)
    (R := vcRadius Λ α K₂ H M) (C := vcDatumFactor Λ α K₂ M)
    (ρs := 0) (ρ₁ := gap) (by linarith [hα.1])
    (vc_constants_pos (Λ := Λ) hα (by linarith : 1 ≤ K₂ + 1)).2.2.2.2.2 hgap)

/-- Graph node CTX-VC, extension-length choice:
the selected length is positive, has exactly the required dependencies,
and satisfies both power smallness conditions, the radius gap, and
the lower-order motion bound. -/
theorem ctxVc_epsilonProperties (Λ α K₂ H M gap : ℝ)
    (hα : 1 / 2 < α ∧ α < 1) (hK₂ : 1 ≤ K₂) (hgap : 0 < gap) :
    let ε := vcEpsilon Λ α K₂ H M gap hα hK₂ hgap
    0 < ε ∧ ε ≤ vcEtaBar Λ α (K₂ + 1) ∧
      vcRadius Λ α K₂ H M * ε ^ (α - 1 / 2) ≤ 1 / 2 ∧
      vcDatumFactor Λ α K₂ M * ε ^ (α - 1 / 2) ≤ 1 / 4 ∧
      ε < gap ∧ ε * (K₂ + 1) ≤ 1 / 8 := by
  dsimp only [vcEpsilon]
  simpa only [zero_add] using Classical.choose_spec (ctxVc_chooseEpsilon
    (β := α - 1 / 2) (η := vcEtaBar Λ α (K₂ + 1)) (K := K₂)
    (R := vcRadius Λ α K₂ H M) (C := vcDatumFactor Λ α K₂ M)
    (ρs := 0) (ρ₁ := gap) (by linarith [hα.1])
    (vc_constants_pos (Λ := Λ) hα (by linarith : 1 ≤ K₂ + 1)).2.2.2.2.2 hgap)

end CriticalCollapse.Core239
