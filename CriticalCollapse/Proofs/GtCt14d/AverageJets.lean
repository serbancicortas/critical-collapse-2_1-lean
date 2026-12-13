module

public import CriticalCollapse.Proofs.GtCt14d.RegularizedRadius
public import CriticalCollapse.Proofs.GtCt14d.JetBounds

@[expose] public section
namespace CriticalCollapse.GtCt14
open Set Loc4 Loc4b

/-- Graph node GT-CT-14 (proof L.343,356): linearity of the regular radial average. -/
theorem avgI_sub {t₀ δ : ℝ} (a : ℕ) {f g : ℝ × ℝ → ℝ}
    (cf : ContinuousOn f (deltaJ t₀ δ)) (cg : ContinuousOn g (deltaJ t₀ δ)) :
    ∀ p ∈ deltaJ t₀ δ, avgI a f p - avgI a g p = avgI a (fun q => f q - g q) p := by
  intro p hp
  unfold avgI
  dsimp only
  rw [← intervalIntegral.integral_sub (intI (rhoStar_deltaJ t₀ δ) a cf hp)
    (intI (rhoStar_deltaJ t₀ δ) a cg hp)]
  congr 1
  funext s
  ring

/-- Graph node GT-CT-14 (proof L.343,356): radial averaging does not increase any jet distance. -/
theorem jetDist_avgI {t₀ δ : ℝ} (hδ : 0 < δ) :
    ∀ {n : ℕ} {f g : ℝ × ℝ → ℝ} {ε : ℝ},
      ContDiffOn ℝ n f (deltaJ t₀ δ) → ContDiffOn ℝ n g (deltaJ t₀ δ) →
      JetDist n (deltaJ t₀ δ) f g ε → ∀ a : ℕ,
      JetDist n (deltaJ t₀ δ) (avgI a f) (avgI a g) ε
  | 0, f, g, ε, cf, cg, h, a => by
      intro p hp
      rw [avgI_sub a cf.continuousOn cg.continuousOn p hp]
      exact abs_avgI_le (rhoStar_deltaJ t₀ δ) a h hp
  | n + 1, f, g, ε, cf, cg, h, a => by
      have hu := uniqueDiffOn_deltaJ t₀ hδ
      have value : ∀ p ∈ deltaJ t₀ δ, |avgI a f p - avgI a g p| ≤ ε := by
        intro p hp
        rw [avgI_sub a cf.continuousOn cg.continuousOn p hp]
        exact abs_avgI_le (rhoStar_deltaJ t₀ δ) a (fun q hq => h.zero q hq) hp
      have deriv : ∀ d : Bool, JetDist n (deltaJ t₀ δ) (pd (deltaJ t₀ δ) d (avgI a f))
          (pd (deltaJ t₀ δ) d (avgI a g)) ε := by
        intro d
        exact (jetDist_avgI hδ (pd_contDiffOn hu cf d) (pd_contDiffOn hu cg d) (h.pd d)
          (if d then a + 1 else a)).congr
          (fun p hp => (pd_avgI hδ a (cf.of_le (by simp)) d hp).symm)
          (fun p hp => (pd_avgI hδ a (cg.of_le (by simp)) d hp).symm)
      exact ⟨value, deriv true, deriv false⟩

/-- Graph node GT-CT-14 (proof L.343,356): regularizing the radius loses one derivative
and preserves the comparison constant. -/
theorem jetDist_R {t₀ δ ε : ℝ} (hδ : 0 < δ) {r s : ℝ × ℝ → ℝ}
    (cr : ContDiffOn ℝ 3 r (deltaJ t₀ δ)) (cs : ContDiffOn ℝ 3 s (deltaJ t₀ δ))
    (h : JetDist 3 (deltaJ t₀ δ) r s ε) :
    JetDist 2 (deltaJ t₀ δ) (loc4R t₀ δ r) (loc4R t₀ δ s) ε := by
  rw [loc4R_eq_avgI, loc4R_eq_avgI]
  exact jetDist_avgI hδ (pd_contDiffOn (uniqueDiffOn_deltaJ t₀ hδ) cr true)
    (pd_contDiffOn (uniqueDiffOn_deltaJ t₀ hδ) cs true) (h.pd true) 0

end CriticalCollapse.GtCt14
