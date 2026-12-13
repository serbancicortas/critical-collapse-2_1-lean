module

public import CriticalCollapse.Proofs.Near256.SegmentGeometry
public import CriticalCollapse.Proofs.Cext206.ModelOneData

@[expose] public section
namespace CriticalCollapse.Near256
open Set CentreExt CextO CextO2 CtxGs187 Ctx202 BdBondi ZClass Loc4 Loc4b DoubleNull
open _root_.CriticalCollapse.Inv
open scoped ENNReal

/-- Graph node CTX-NEAR: the vertex-shifted
model scalar datum is the existing affine rho-t outgoing trace. -/
theorem modelConeData_pullback (φ : ℝ × ℝ → ℝ) (u : ℝ) :
    modelConeData φ u = pullbackRhoT φ ∘ traceLine u := by
  funext x
  dsimp [modelConeData,pullbackRhoT,Function.comp_apply,traceLine,rhoTInv]
  congr 1; ext <;> ring

/-- Graph node CTX-NEAR: the model radius
cone restriction is the existing unshifted outgoing trace. -/
theorem modelConeRadius_pullback (r : ℝ × ℝ → ℝ) (u : ℝ) :
    (fun v => r (u,v)) = pullbackRhoT r ∘ outgoingTracePoint u := by
  funext v
  dsimp [pullbackRhoT,Function.comp_apply,outgoingTracePoint,rhoTInv]
  congr 1; ext <;> ring

/-- Graph node CTX-NEAR: shifted trace points
lie in precisely the source cone segment. -/
theorem traceLine_mem_coneSegment {u b x : ℝ} (hx : x ∈ Icc 0 (b-u)) :
    traceLine u x ∈ coneSegment u b := by
  change (rhoTInv (traceLine u x)).1 ∈ ({u}:Set ℝ) ∧
    (rhoTInv (traceLine u x)).2 ∈ Icc u b
  have he : rhoTInv (traceLine u x) = (u,u+x) := by
    ext <;> dsimp [rhoTInv,traceLine] <;> ring
  rw [he]
  exact ⟨rfl,by dsimp; exact ⟨by linarith [hx.1],by linarith [hx.2]⟩⟩

/-- Graph node CTX-NEAR: unshifted trace points
lie in precisely the source cone segment. -/
theorem outgoingTracePoint_mem_coneSegment {u b v : ℝ} (hv : v ∈ Icc u b) :
    outgoingTracePoint u v ∈ coneSegment u b := by
  have he : rhoTInv (outgoingTracePoint u v) = (u,v) := by
    ext <;> dsimp [rhoTInv,outgoingTracePoint] <;> ring
  change rhoTInv (outgoingTracePoint u v) ∈ ({u} ×ˢ Icc u b)
  rw [he]
  exact ⟨rfl,hv⟩

/-- Graph node CTX-NEAR: the whole cone
segment belongs to the ambient old truncated triangle. -/
theorem coneSegment_subset_triangle {u b : ℝ} (hu : 0 ≤ u) :
    coneSegment u b ⊆ rhoTDomain (centreTriangle 0 b) := by
  intro p hp
  have he : (rhoTInv p).1 = u := hp.1
  exact ⟨by rw [he]; exact hu,by rw [he]; exact hp.2.1,hp.2.2⟩

/-- Graph node CTX-NEAR, low cone jets:
initial Y data and (K) give the scalar value and first derivative bounds
independently of every truncated top norm. -/
theorem ctxNear_modelCone_low_jets {Λ R a α K M u ℓ : ℝ} {d : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hdev : IsDevelopment 2 Λ R d D Ω r φ)
    (hb : LowerBounds K (lowerRegion a D) D Ω r φ)
    (hd : YClass.MemY α R d) (hNorm : YClass.yNorm α R d ≤ M)
    (hℓ : 0 < ℓ) (hsub : centreTriangle u (u+ℓ) ⊆ lowerRegion a D) :
    supNorm1 (Icc 0 ℓ) (modelConeData φ u) ≤ ENNReal.ofReal (M+a*K) ∧
    supNorm1 (Icc 0 ℓ) (iteratedDerivWithin 1 (modelConeData φ u) (Icc 0 ℓ)) ≤
      ENNReal.ofReal K := by
  have hs := hdev.2.2.2.2.2.1
  have hmap : ∀ x ∈ Icc (0:ℝ) ℓ, (u,u+x) ∈ lowerRegion a D := by
    intro x hx
    exact hsub ⟨le_rfl,by linarith [hx.1],by linarith [hx.2]⟩
  constructor
  · apply iSup₂_le
    intro x hx
    exact ENNReal.ofReal_le_ofReal (ctxPers_scalar_value_bound hdev hb hd hNorm (hmap x hx))
  · apply iSup₂_le
    intro x hx
    have hline : HasDerivWithinAt (fun x : ℝ => ((u,u+x) : ℝ × ℝ)) (0,1) (Icc 0 ℓ) x := by
      exact ((hasDerivAt_const x u).prodMk ((hasDerivAt_id x).const_add u)).hasDerivWithinAt
    have hc := (hs.2.2.2.2.1.differentiableOn (by norm_num) _ (hmap x hx).2.2.2).hasFDerivWithinAt.comp_hasDerivWithinAt
      x hline (fun y hy => (hmap y hy).2.2.2)
    change ENNReal.ofReal |iteratedDerivWithin 1 (modelConeData φ u) (Icc 0 ℓ) x| ≤ _
    rw [iteratedDerivWithin_one]
    change ENNReal.ofReal |derivWithin (fun x => φ (u,u+x)) (Icc 0 ℓ) x| ≤ _
    change HasDerivWithinAt (fun x => φ (u,u+x)) (partialV D φ (u,u+x)) (Icc 0 ℓ) x at hc
    rw [hc.derivWithin (uniqueDiffOn_Icc hℓ x hx)]
    apply ENNReal.ofReal_le_ofReal
    have hh := hb.scalar _ (hmap x hx)
    change |partialV D φ (u,u+x)| ≤ K
    linarith only [hh,abs_nonneg (partialU D φ (u,u+x))]

end CriticalCollapse.Near256
