module

public import CriticalCollapse.Proofs.Cxt273.TrackedCover
public import CriticalCollapse.Proofs.CextO3.C3Pasting

@[expose] public section
namespace CriticalCollapse.Cxt273
open Set CentreExt DoubleNull Loc4b CextO3 ZClass
open scoped ENNReal

/-- Graph node C3-UPG#cover, actual source pieces: classical within-domain regularity and both quantitative
jet gluing inequalities on the scheduled next triangle. This applies
to the scalar, radius and log-lapse at their respective orders. -/
theorem c3Upg_cover_sizes {a τ eta l0 α β : ℝ} {n : ℕ} {f : ℝ × ℝ → ℝ}
    (hα : 1/2 < α) (hβ : 0 ≤ β)
    (ha : τ < a) (hη : 0 < eta) (hstep : eta=l0/4) (hητ : eta ≤ τ)
    (hOld : ContDiffOn ℝ n f (centreTriangle 0 τ))
    (hFar : ContDiffOn ℝ n f (c3RestartFarCap a τ eta l0))
    (hRestart : ContDiffOn ℝ n f (centreTriangle (τ-eta) (min a (τ+3*l0/4)))) :
    let A := rhoTDomain (centreTriangle 0 τ)
    let B := rhoTDomain (c3RestartFarCap a τ eta l0)
    let C := rhoTDomain (centreTriangle (τ-eta) (min a (τ+3*l0/4)))
    let K := rhoTDomain (centreTriangle 0 (min a (τ+3*l0/4)))
    ContDiffOn ℝ n f (centreTriangle 0 (min a (τ+3*l0/4))) ∧
    c3xWeightedDerivativeSize n α K (pullbackRhoT f) ≤
      6*max (c3xWeightedDerivativeSize n α A (pullbackRhoT f))
        (max (c3xWeightedDerivativeSize n α B (pullbackRhoT f))
          (c3xWeightedDerivativeSize n α C (pullbackRhoT f))) ∧
    c3xHolderDerivativeSize n β K (pullbackRhoT f) ≤
      3*max (c3xHolderDerivativeSize n β A (pullbackRhoT f))
        (max (c3xHolderDerivativeSize n β B (pullbackRhoT f))
          (c3xHolderDerivativeSize n β C (pullbackRhoT f))) := by
  dsimp only
  let t := min a (τ+3*l0/4)
  let A := centreTriangle 0 τ
  let B := c3RestartFarCap a τ eta l0
  let C := centreTriangle (τ-eta) t
  let K := centreTriangle 0 t
  have hτ : 0 < τ := hη.trans_le hητ
  have hl0 : 0 < l0 := by linarith only [hη,hstep]
  have ht : τ < t := lt_min ha (by linarith only [hl0])
  have hB : UniqueDiffOn ℝ B := by
    dsimp [B]
    rw [c3RestartFarCap_eq_rectangle hη.le hstep]
    exact (uniqueDiffOn_Icc (by linarith only [hη,hητ])).prod
      (uniqueDiffOn_Icc (by linarith only [ht,hη]))
  have hA : UniqueDiffOn ℝ A := uniqueDiffOn_centreTriangle hτ
  have hC : UniqueDiffOn ℝ C := uniqueDiffOn_centreTriangle (by linarith only [ht,hη])
  have hK : UniqueDiffOn ℝ K := uniqueDiffOn_centreTriangle (hτ.trans ht)
  have hcover : K = A ∪ B ∪ C := c3Upg_coverGeometry ha hη hstep hητ
  have hcover' : rhoTDomain K = rhoTDomain A ∪ rhoTDomain B ∪ rhoTDomain C := by
    rw [hcover]
    rfl
  obtain ⟨hAc,hBc,hCc,hAv,hBv,hCv⟩ := c3Upg_coverPieces a τ eta l0
  have hcont : Continuous rhoTInv := by unfold rhoTInv; fun_prop
  have hreg : ContDiffOn ℝ n f K := c3Upg_pasteContDiff ha hη hstep hητ hOld hFar hRestart
  refine ⟨hreg,?_,?_⟩
  · exact weightedSize_union_three hα hcover' (hAc.preimage hcont) (hBc.preimage hcont)
      (hCc.preimage hcont) (GC3.rhoTDomain_convex hAv) (GC3.rhoTDomain_convex hBv)
      (GC3.rhoTDomain_convex hCv) (GC3.rhoTDomain_convex (convex_centreTriangle 0 t))
      (uniqueDiffOn_rhoTDomain hA) (uniqueDiffOn_rhoTDomain hB)
      (uniqueDiffOn_rhoTDomain hC) (uniqueDiffOn_rhoTDomain hK) (contDiffOn_pullbackRhoT hreg)
  · exact holderSize_union_three hβ hcover' (hAc.preimage hcont) (hBc.preimage hcont)
      (hCc.preimage hcont) (GC3.rhoTDomain_convex hAv) (GC3.rhoTDomain_convex hBv)
      (GC3.rhoTDomain_convex hCv) (GC3.rhoTDomain_convex (convex_centreTriangle 0 t))
      (uniqueDiffOn_rhoTDomain hA) (uniqueDiffOn_rhoTDomain hB)
      (uniqueDiffOn_rhoTDomain hC) (uniqueDiffOn_rhoTDomain hK) (contDiffOn_pullbackRhoT hreg)

/-- Graph node C3-UPG#cover: the weighted
tracked quantity is finite on the actual next triangle. -/
theorem c3Upg_cover_weighted_finite {a τ eta l0 α : ℝ} {n : ℕ} {f : ℝ × ℝ → ℝ}
    (hα : 1/2 < α) (ha : τ < a) (hη : 0 < eta) (hstep : eta=l0/4) (hητ : eta ≤ τ)
    (hOld : ContDiffOn ℝ n f (centreTriangle 0 τ))
    (hFar : ContDiffOn ℝ n f (c3RestartFarCap a τ eta l0))
    (hRestart : ContDiffOn ℝ n f (centreTriangle (τ-eta) (min a (τ+3*l0/4))))
    (hA : c3xWeightedDerivativeSize n α (rhoTDomain (centreTriangle 0 τ)) (pullbackRhoT f) < ⊤)
    (hB : c3xWeightedDerivativeSize n α (rhoTDomain (c3RestartFarCap a τ eta l0)) (pullbackRhoT f) < ⊤)
    (hC : c3xWeightedDerivativeSize n α
      (rhoTDomain (centreTriangle (τ-eta) (min a (τ+3*l0/4)))) (pullbackRhoT f) < ⊤) :
    c3xWeightedDerivativeSize n α (rhoTDomain (centreTriangle 0 (min a (τ+3*l0/4))))
      (pullbackRhoT f) < ⊤ := by
  exact (c3Upg_cover_sizes hα (show 0 ≤ (0:ℝ) from le_rfl) ha hη hstep hητ hOld hFar hRestart).2.1.trans_lt
    (ENNReal.mul_lt_top (by norm_num) (max_lt hA (max_lt hB hC)))

/-- Graph node C3-UPG#cover: the unweighted
tracked quantity is finite on the actual next triangle. -/
theorem c3Upg_cover_holder_finite {a τ eta l0 β : ℝ} {n : ℕ} {f : ℝ × ℝ → ℝ}
    (hβ : 0 ≤ β) (ha : τ < a) (hη : 0 < eta) (hstep : eta=l0/4) (hητ : eta ≤ τ)
    (hOld : ContDiffOn ℝ n f (centreTriangle 0 τ))
    (hFar : ContDiffOn ℝ n f (c3RestartFarCap a τ eta l0))
    (hRestart : ContDiffOn ℝ n f (centreTriangle (τ-eta) (min a (τ+3*l0/4))))
    (hA : c3xHolderDerivativeSize n β (rhoTDomain (centreTriangle 0 τ)) (pullbackRhoT f) < ⊤)
    (hB : c3xHolderDerivativeSize n β (rhoTDomain (c3RestartFarCap a τ eta l0)) (pullbackRhoT f) < ⊤)
    (hC : c3xHolderDerivativeSize n β
      (rhoTDomain (centreTriangle (τ-eta) (min a (τ+3*l0/4)))) (pullbackRhoT f) < ⊤) :
    c3xHolderDerivativeSize n β (rhoTDomain (centreTriangle 0 (min a (τ+3*l0/4))))
      (pullbackRhoT f) < ⊤ := by
  exact (c3Upg_cover_sizes (show 1/2 < (3/4:ℝ) by norm_num) hβ ha hη hstep hητ hOld hFar hRestart).2.2.trans_lt
    (ENNReal.mul_lt_top (by norm_num) (max_lt hA (max_lt hB hC)))

end CriticalCollapse.Cxt273
