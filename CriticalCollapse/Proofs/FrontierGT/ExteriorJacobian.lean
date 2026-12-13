module

public import CriticalCollapse.Proofs.BnChainA.LandedJacobian
public import CriticalCollapse.Proofs.Rrx294.CoordinateBounds

@[expose] public section
namespace CriticalCollapse.FrontierGT

open Set Filter Topology B0 B0x287 BnChainA Elem Rrx294

/-- Graph node GT-CONT-DM6, exterior Jacobian.
The Branch-Zero background constructed by B0-BG has the uniform BN-10(i)
bounds for the same coordinate written using the derivative on the full
physical carrier. The restriction to the closed exterior interval makes
both integral definitions agree, including at V=0. -/
theorem gtContDm6_exteriorJacobian (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0) :
    ∃ U Vstar κ : ℝ, 0 < U ∧ 0 < Vstar ∧ 0 < κ ∧
    ∀ uIn V0 : ℝ, |uIn| ≤ U → uIn < 0 → 0 < V0 → V0 ≤ Vstar →
    ∃ Ω r φ : ℝ × ℝ → ℝ,
      (IsDoubleNullSolution 3 Λ (b0P n uIn V0) Ω r φ ∧
        (∀ k : ℕ,
          ContDiffOn ℝ k (paperLapse n Ω) (b0D uIn) ∧
          ContDiffOn ℝ k (fun p => r (toUV n p)) (b0D uIn) ∧
          ContDiffOn ℝ k (fun p => φ (toUV n p)) (b0D uIn)) ∧
        ∀ u ∈ Ico uIn 0, r (u,b0VGamma n u)=0 ∧
          hawkingMass Λ (b0P n uIn V0) Ω r (u,b0VGamma n u)=0 ∧
          φ (u,b0VGamma n u)=-b0c n*Real.log (-u) ∧
          partialV (b0P n uIn V0) r (u,b0VGamma n u)/
            (2*(n:ℝ)*|b0VGamma n u|^(2*(n:ℝ)-1))=1/2) ∧
      (∀ p ∈ regionExt uIn V0,
        κ/4*|p.1|^(b0c n^2+2) ≤ partialV (regionExt uIn V0) r p ∧
        0 < κ/4*|p.1|^(b0c n^2+2)) ∧
      ∃ εStar > 0, ∃ κ₁ > 0, ∃ κ₂ > 0,
        ∀ eps ∈ Ioo (0:ℝ) εStar,
          let t := uEps eps
          let w := tildeV eps (b0c n^2) |t|
            (fun V => Ω (t,V)/partialV (b0P n uIn V0) r (t,V))
          ∀ V ∈ Icc 0 V0, derivWithin w (Icc 0 V0) V ∈ Icc κ₁ κ₂ := by
  obtain ⟨U,Vstar,κ,_,_,hU,hVstar,hκ,_,_,H⟩ := bn10i_source n hn Λ hΛ
  refine ⟨U,Vstar,κ,hU,hVstar,hκ,?_⟩
  intro uIn V0 hu hu0 hV0 hVstar'
  obtain ⟨Ω,r,φ,hBG,⟨e,he,κ₁,hκ₁,κ₂,hκ₂,hbound⟩,_,_⟩ :=
    H uIn V0 hu hu0 hV0 hVstar'
  have hE : regionExt uIn V0 = Ico uIn 0 ×ˢ Icc 0 V0 := by
    ext p
    simp only [regionExt,mem_ofPred_eq,mem_prod,mem_Ico,mem_Icc]
    tauto
  have hDiff : UniqueDiffOn ℝ (regionExt uIn V0) := by
    rw [hE]
    exact (uniqueDiffOn_Ico uIn 0).prod (uniqueDiffOn_Icc hV0)
  have hSub : regionExt uIn V0 ⊆ b0P n uIn V0 := fun q hq =>
    ⟨hq.1,hq.2.1,(b0Vchart_neg hq.2.1).le.trans hq.2.2.1,hq.2.2.2⟩
  have hU : ∀ᶠ eps : ℝ in 𝓝[>] 0, uIn < uEps eps :=
    bn01_tendsto_zero.eventually (Ioo_mem_nhdsLT hu0) |>.mono (fun _ h => h.1)
  obtain ⟨e',he',hI⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hU
  refine ⟨Ω,r,φ,hBG.1,hBG.2.2.1,min e e',lt_min he he',κ₁,hκ₁,κ₂,hκ₂,?_⟩
  intro eps heps t w V hV
  have ht : t ∈ Ico uIn 0 :=
    ⟨(hI ⟨heps.1,heps.2.trans_le (min_le_right _ _)⟩).le,uEps_neg heps.1⟩
  have hD (W : ℝ) (hW : W ∈ Icc 0 V0) :
      partialV (regionExt uIn V0) r (t,W) = partialV (b0P n uIn V0) r (t,W) := by
    have hp : (t,W) ∈ regionExt uIn V0 := ⟨ht.1,ht.2,hW.1,hW.2⟩
    exact Model2.partialV_subset hSub hDiff hp
      (hBG.1.1.2.2.2.1.differentiableOn (by norm_num) _ (hSub hp))
  have hw : EqOn w (bnTildeV n uIn V0 Ω r eps) (Icc 0 V0) := by
    intro W hW
    dsimp only [w,tildeV,bnTildeV]
    apply intervalIntegral.integral_congr
    intro z hz
    have hz' := uIcc_subset_Icc ⟨le_rfl,hV0.le⟩ hW hz
    change (2*|t|^(b0c n^2)/(Ω (t,z)/partialV (b0P n uIn V0) r (t,z)))^(eps*(2-eps)) =
      (2*|t|^(b0c n^2)/(Ω (t,z)/partialV (regionExt uIn V0) r (t,z)))^(eps*(2-eps))
    rw [hD z hz']
  rw [derivWithin_congr hw (hw hV)]
  exact (hbound eps ⟨heps.1,heps.2.trans_le (min_le_left _ _)⟩ V hV).2

end CriticalCollapse.FrontierGT
