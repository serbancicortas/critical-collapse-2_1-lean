module

public import CriticalCollapse.Proofs.Pers270.RadiusNorm
public import CriticalCollapse.Proofs.Pers270.InverseEstimate

@[expose] public section
namespace CriticalCollapse.Pers270
open Set CentreExt CextO CextO2 BdBondi DoubleNull YClass
open _root_.CriticalCollapse.Inv
open scoped ENNReal

/-- Graph nodes CTX-PERS and CTX-PERS-CT, clause (ii) (807): a fixed model top2 cap gives one Y cap for every induced
area-radius datum. The constant precedes the development, cone vertex
and endpoint. Values outside the radius interval are unrestricted. -/
theorem ctxPers_areaDatum_uniform (K M a L α C : ℝ)
    (hK : 1 ≤ K) (hM : 0 ≤ M) (ha : 0 ≤ a)
    (hα : 1/2 < α ∧ α < 1) (hC : 0 ≤ C) :
    ∃ A : ℝ, 0 ≤ A ∧
    ∀ (Λ R : ℝ) (d : ℝ → ℝ) (D : Set (ℝ × ℝ)) (Ω r φ : ℝ × ℝ → ℝ),
      |Λ| = L → IsDevelopment 2 Λ R d D Ω r φ →
      LowerBounds K (lowerRegion a D) D Ω r φ →
      MemY α R d → yNorm α R d ≤ M →
      ∀ b, 0 < b → centreTriangle 0 b ⊆ lowerRegion a D →
      truncatedTopTwo α b Ω r φ ≤ ENNReal.ofReal C →
      ∀ u ∈ Ico 0 b, ∃ F : ℝ → ℝ,
        MemY α (r (u,b)) F ∧ yNorm α (r (u,b)) F ≤ A ∧
        ∀ v ∈ Icc u b, φ (u,v) = F (r (u,v)) := by
  have hK0 : 0 < K := zero_lt_one.trans_le hK
  let H := 1+a*K+K+|geometryBound K a L|+C
  let I := max (H^2) (max (H^4) (H^5+3*H^7))
  let B := 4*(M+a*K+K+2*C)
  let E := max 1 (H^(1-(α-1/2))) * (Centre.y2sCY K⁻¹ K I α+I)
  have hH : 0 < H := by dsimp [H]; positivity
  have hKH : K ≤ H := by dsimp [H]; nlinarith [mul_nonneg ha hK0.le,abs_nonneg (geometryBound K a L)]
  have hI : 0 ≤ I := by dsimp [I]; positivity
  have hCY : 0 ≤ Centre.y2sCY K⁻¹ K I α := by
    unfold Centre.y2sCY
    exact (show 0 ≤ max 1 K^2+(1+3*K)*I by positivity).trans (le_max_left _ _)
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  refine ⟨E*B,mul_nonneg hE hB,?_⟩
  intro Λ R d D Ω r φ hL hdev hb hd hNorm b hb0 hsub hTop u hu
  let ℓ := b-u
  let χ : ℝ → ℝ := fun x => r (u,u+x)
  let f : ℝ → ℝ := fun x => φ (u,u+x)
  have hℓ : 0 < ℓ := sub_pos.mpr hu.2
  have hmap : ∀ x ∈ Icc (0:ℝ) ℓ, (u,u+x) ∈ lowerRegion a D := by
    intro x hx
    exact hsub ⟨hu.1,by linarith [hx.1],by dsimp [ℓ] at hx; linarith [hx.2]⟩
  have hs := hdev.2.2.2.2.2.1
  have hχ : ContDiffOn ℝ 3 χ (Icc 0 ℓ) :=
    hs.2.2.2.1.comp (by fun_prop) (fun x hx => (hmap x hx).2.2.2)
  have hχ0 : χ 0 = 0 := by
    have hp := (hmap 0 ⟨le_rfl,hℓ.le⟩).2.2.2
    simpa only [χ,add_zero] using (hdev.2.2.2.2.2.2.1 (u,u) (by simpa using hp)).2.mpr rfl
  have hχ' : ∀ x ∈ Icc 0 ℓ, K⁻¹ ≤ derivWithin χ (Icc 0 ℓ) x ∧
      derivWithin χ (Icc 0 ℓ) x ≤ K := by
    intro x hx
    have hline : HasDerivWithinAt (fun x : ℝ => ((u,u+x) : ℝ × ℝ)) (0,1) (Icc 0 ℓ) x := by
      simpa using ((hasDerivAt_const x u).prodMk ((hasDerivAt_const x u).add (hasDerivAt_id x))).hasDerivWithinAt
    have hh := (hs.2.2.2.1.differentiableOn (by norm_num) _ (hmap x hx).2.2.2).hasFDerivWithinAt.comp_hasDerivWithinAt
      x hline (fun x hx => (hmap x hx).2.2.2)
    have he : derivWithin χ (Icc 0 ℓ) x = partialV D r (u,u+x) := hh.derivWithin (uniqueDiffOn_Icc hℓ x hx)
    rw [he]
    exact ⟨hb.radiusVLower _ (hmap x hx),hb.radiusVUpper _ (hmap x hx)⟩
  have hχN : ckNorm 3 ℓ χ ≤ H := by
    have hh := ctxPers_radius_norm hdev hb ha hK0.le hb0 hsub hC hTop hu
    rw [hL] at hh
    exact hh.trans (by dsimp [H]; linarith)
  have hf := ctxPers_modelDatum hdev hb hd hNorm hα hK0.le ha hb0 hsub hC hTop hu
  have ht := inverseRadius_yNorm hα hK0 hH hKH hℓ hχ hχ0 hχ' hχN hf.1
  dsimp only at ht
  have hend : χ ℓ = r (u,b) := by dsimp [χ,ℓ]; rw [show u+(b-u)=b by ring]
  let F := f ∘ Function.invFunOn χ (Icc 0 ℓ)
  refine ⟨F,?_,?_,?_⟩
  · simpa only [hend] using ht.1
  · have hn : yNorm α (χ ℓ) F ≤ E*B := ht.2.1.trans (mul_le_mul_of_nonneg_left hf.2 hE)
    simpa only [hend] using hn
  · intro v hv
    have hx : v-u ∈ Icc (0:ℝ) ℓ := ⟨by linarith [hv.1],by dsimp [ℓ]; linarith [hv.2]⟩
    have he := ht.2.2 (v-u) hx
    have heq : u+(v-u)=v := by ring
    simpa only [F,χ,f,heq,Function.comp_apply] using he.symm

end CriticalCollapse.Pers270
