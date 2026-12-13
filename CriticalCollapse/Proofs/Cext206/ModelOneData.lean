module

public import CriticalCollapse.Proofs.Cext206.TopWords
public import CriticalCollapse.Proofs.Ctx202.GaugeData
public import CriticalCollapse.Proofs.CextO2.CentreTrace
public import CriticalCollapse.Proofs.CtxSmall3.CoordinateBounds

@[expose] public section
namespace CriticalCollapse.Cext206
open Set CentreExt CextO2 CtxGs187 Ctx202 Loc4 Loc4b DoubleNull BdBondi
open ReadyD179 ZClass Znorm186 GAb1 CtxSmall3
open _root_.CriticalCollapse.Inv
open scoped ENNReal

/-- Graph node CTX-NEAR, uniform model-cone level-one cap
: initial Y data, (K), and model top₁ on the
actual subtriangle bound its source sum Y¹ cone norm. No second-order
norm enters the bound, and the constant is independent of its vertex. -/
theorem ctxNear_modelCone_one_bound {Λ R a K M c ℓ α P : ℝ} {d : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hα : 1/2 < α) (hM : 0 ≤ M) (hP : 0 ≤ P) (ha : 0 ≤ a)
    (hdev : IsDevelopment 2 Λ R d D Ω r φ)
    (hb : LowerBounds K (lowerRegion a D) D Ω r φ)
    (hd : YClass.MemY α R d) (hNorm : YClass.yNorm α R d ≤ M)
    (hℓ : 0 < ℓ) (hsub : centreTriangle c (c+ℓ) ⊆ lowerRegion a D)
    (hTop : topOne α (rhoTDomain (centreTriangle c (c+ℓ)))
      (pullbackRhoT (fun p => Real.log (Ω p))) (pullbackRhoT r) (pullbackRhoT φ) ≤ ENNReal.ofReal P) :
    sourceY1Norm α ℓ (modelConeData φ c) ≤ 2*(M+a*K+2*K+P) := by
  let Q := centreTriangle c (c+ℓ)
  let E := rhoTDomain Q
  let ψ := pullbackRhoT φ
  have hu := uniqueDiffOn_centreTriangle (by linarith : c < c+ℓ)
  have hQD : Q ⊆ D := fun p hp => (hsub hp).2.2.2
  have hs := hdev.2.2.2.2.2.1
  have hf := hs.2.2.2.2.1.differentiableOn (by norm_num)
  have hsQ := Model2.isDoubleNullSolution_mono hs hQD hu
  have hK : 0 ≤ K := (by linarith [ctxPersStep0_one_le_K hdev ha hb] : 0 ≤ K)
  have hv : ZClass.supNorm E ψ ≤ ENNReal.ofReal (M+a*K) :=
    supNorm_le_ofReal (fun p hp => ctxPers_scalar_value_bound hdev hb hd hNorm (hsub hp))
  have hn : ∀ j : Bool, ∀ p ∈ Q, |pd Q j φ p| ≤ K := by
    intro j p hp
    have h := hb.scalar p (hsub hp)
    cases j
    · change |partialV Q φ p| ≤ K
      rw [Model2.partialV_subset hQD hu hp (hf p (hQD hp))]
      linarith [abs_nonneg (partialU D φ p)]
    · change |partialU Q φ p| ≤ K
      rw [Model2.partialU_subset hQD hu hp (hf p (hQD hp))]
      linarith [abs_nonneg (partialV D φ p)]
  have hf1 := ctxPersStep0_rhoT_first_bound hu (hsQ.2.2.2.2.1.differentiableOn (by norm_num)) hn
  have hc1 : c1Semi E ψ ≤ ENNReal.ofReal (2*K) := by
    apply iSup₂_le
    intro p hp
    exact ENNReal.ofReal_le_ofReal (max_le (hf1 true p hp) (hf1 false p hp))
  have hz : zTop 1 α E ψ ≤ ENNReal.ofReal P := by
    rw [← weightedSize_eq_zTop]
    apply iSup_le
    intro w
    have he : List.ofFn w = [w 0] := by simp [List.ofFn_succ]
    rw [he]
    cases hw : w 0
    · exact (le_max_right _ _).trans ((le_self_add.trans le_self_add).trans hTop)
    · exact (le_max_left _ _).trans ((le_self_add.trans le_self_add).trans hTop)
  have he : E = deltaJ c ℓ := C3Gauge.loc4Gauge_deltaJ c ℓ
  have hreg := (contDiffOn_pullbackRhoT hsQ.2.2.2.2.1).of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
  change ContDiffOn ℝ 1 ψ E at hreg
  rw [he] at hreg
  have hh := Ctx202.trace_one_bound hα hℓ
    (show 0 ≤ M+a*K+2*K+P by positivity) hreg
    (B := M+a*K+2*K+P) (by
      rw [← he]
      apply (add_le_add (add_le_add hv hc1) hz).trans
      rw [← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_add (by positivity) hP])
  have heTrace : outgoingTraceData ψ c = modelConeData φ c := by
    funext x
    dsimp [outgoingTraceData,outgoingTrace,outgoingTracePoint,ψ,pullbackRhoT,rhoTInv,modelConeData]
    congr 1
    ext <;> dsimp <;> ring
  rwa [heTrace] at hh

end CriticalCollapse.Cext206
