module

public import CriticalCollapse.Proofs.Cxt273.ConeClosure
public import CriticalCollapse.Proofs.Pers270.TraceBounds

@[expose] public section
namespace CriticalCollapse.Upg277
open Set CentreExt BdBondi YClass CextO2 Cxt273

/-- Graph node GT-CT-CEXT#stage2: the old
outgoing scalar datum is in Y on the full closed physical interval,
including its endpoint at v=a. A uniform cap is used internally to
close the endpoint needed by the two-piece datum gluing. -/
theorem gtCtCext_stage2_oldDatum (K M a L α : ℝ) (ha : 0 < a)
    (hα : 1/2 < α ∧ α < 1) :
    ∀ (Λ R : ℝ) (d : ℝ → ℝ) (D : Set (ℝ × ℝ)) (Ω r φ : ℝ × ℝ → ℝ),
      Λ < 0 → |Λ| = L → a ≤ 2*R → IsDevelopment 2 Λ R d D Ω r φ →
      MemY α R d → yNorm α R d ≤ M → (a,a) ∉ D →
      centreTriangle 0 a \ {(a,a)} ⊆ D →
      LowerBounds K (centreTriangle 0 a \ {(a,a)}) D Ω r φ →
      ∀ eta ∈ Ioo 0 a,
        MemY α eta (fun x => φ (a-eta,a-eta+x)) := by
  obtain ⟨P,hP,hTop⟩ := Pers270.ctxPers_top_uniform K M a L α ha hα
  let C := max 0 (4*(M+a*K+K+2*P))
  intro Λ R d D Ω r φ hΛ hL haR hdev hd hNorm ho hfill hb0 eta heta
  have hb := Pers270.lowerBounds_restrict (show lowerRegion a D ⊆ centreTriangle 0 a \ {(a,a)} from
    fun p hp => ⟨⟨hp.1,hp.2.1,hp.2.2.1⟩,fun he => ho (he ▸ hp.2.2.2)⟩) hb0
  have hK : 0 ≤ K := (by norm_num : (0:ℝ) ≤ 1).trans
    (ctxPersStep0_one_le_K hdev ha.le hb)
  have ht := hTop Λ R d D Ω r φ hΛ hL haR hdev hd hNorm hfill hb
  let u := a-eta
  have hu : 0 ≤ u := by dsimp [u]; linarith [heta.2]
  have hseg : ∀ x ∈ Icc (0:ℝ) eta, (u,u+x) ∈ D := by
    intro x hx
    apply hfill
    refine ⟨⟨hu,by linarith [hx.1],by dsimp [u]; linarith [hx.2]⟩,?_⟩
    intro he
    have he' := congrArg Prod.fst he
    dsimp [u] at he'
    linarith [heta.1]
  have hf : ContDiffOn ℝ 2 (fun x => φ (u,u+x)) (Icc 0 eta) :=
    hdev.2.2.2.2.2.1.2.2.2.2.1.comp (by fun_prop) hseg
  refine (memY_of_uniform_restrictions (by linarith [hα.1]) heta.1
    (show 0 ≤ C from le_max_left _ _) hf ?_).1
  intro b hb'
  have hut : u < u+b := by linarith [hb'.1]
  have ht0 : 0 < u+b := by linarith [hu,hb'.1]
  have hta : u+b < a := by dsimp [u]; linarith [hb'.2]
  have hm := Pers270.ctxPers_modelDatum hdev hb hd hNorm hα hK ha.le ht0
    (truncatedTriangle_subset_lowerRegion hdev hfill hta) hP
    (ht (u+b) ⟨ht0,hta⟩).2 ⟨hu,hut⟩
  have he : u+b-u=b := by ring
  rw [he] at hm
  exact ⟨hm.1,hm.2.trans (le_max_right _ _)⟩

end CriticalCollapse.Upg277
