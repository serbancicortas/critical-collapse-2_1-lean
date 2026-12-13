module

public import CriticalCollapse.Proofs.Upg277.OldTraceBound

@[expose] public section
namespace CriticalCollapse.Upg277
open Set CentreExt DoubleNull Loc4b YClass ZClass BdBondi CextO2
open scoped ENNReal

/-- Graph node C3-UPG(iv), uniform actual old trace input
(619–622): PERS's model-datum estimate supplies
the low C2 cap internally, so the old scheduled Y3 norm has coefficients
using only source low data and eta, and is affine in the tracked scalar
third size. No compact third-order norm enters the bound. -/
theorem c3Upg_oldTrace_y3Norm_uniform {Λ R a α K M τ eta C P : ℝ} {d : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hdev : IsDevelopment 2 Λ R d D Ω r φ) (hd : MemY3 α R d)
    (hNorm : yNorm α R d ≤ M) (hα : 1/2 < α ∧ α < 1)
    (hK : 0 ≤ K) (ha : 0 ≤ a) (hη : 0 < eta) (hητ : eta ≤ τ) (hτa : τ < a)
    (hD : centreTriangle 0 a ⊆ D) (hb : LowerBounds K (lowerRegion a D) D Ω r φ)
    (hC : 0 ≤ C) (hP : 0 ≤ P)
    (hTop : truncatedTopTwo α τ Ω r φ ≤ ENNReal.ofReal C)
    (hφ : ContDiffOn ℝ 3 φ (centreTriangle 0 τ))
    (hp : c3xWeightedDerivativeSize 3 α (rhoTDomain (centreTriangle 0 τ)) (pullbackRhoT φ) ≤ ENNReal.ofReal P) :
    let B := 4*(M+a*K+K+2*C)
    MemY3 α eta (fun x => φ (τ-eta,τ-eta+x)) ∧
      y3Norm α eta (fun x => φ (τ-eta,τ-eta+x)) ≤
        B+2*B/eta+8*P*eta^(α-1/2)+(181/100)*P := by
  have hM : 0 ≤ M := yNorm_nonneg.trans hNorm
  have hτ : 0 < τ := hη.trans_le hητ
  have hsub : centreTriangle 0 τ ⊆ lowerRegion a D := by
    intro p hp
    exact ⟨hp.1,hp.2.1,hp.2.2.trans hτa.le,hD ⟨hp.1,hp.2.1,hp.2.2.trans hτa.le⟩⟩
  have hd2 := gtCtY1_c3_mem hd.1 α hα.2
  obtain ⟨hY,hN⟩ := Pers270.ctxPers_modelDatum hdev hb hd2 hNorm hα hK ha hτ hsub hC hTop
    (show τ-eta ∈ Ico 0 τ from ⟨by linarith,by linarith⟩)
  have hlen : τ-(τ-eta)=eta := by ring
  rw [hlen] at hY hN
  have hLow : ckNorm 2 eta (fun x => φ (τ-eta,τ-eta+x)) ≤ 4*(M+a*K+K+2*C) :=
    (le_add_of_nonneg_right ySemi_nonneg).trans hN
  exact c3Upg_oldTrace_y3Norm_bound hα hη hητ (by positivity) hP hφ hp hLow

end CriticalCollapse.Upg277
