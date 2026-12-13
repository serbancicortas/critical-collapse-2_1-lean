module

public import CriticalCollapse.Proofs.Cxt273.YClosure
public import CriticalCollapse.Proofs.Rs264.Cone
public import CriticalCollapse.Proofs.Pers270.Open

@[expose] public section
namespace CriticalCollapse.Cxt273
open Set CentreExt YClass DoubleNull Rs264 CextO2 BdBondi

/-- Graph node GT-CT-CEXT#stage1, closed restart datum: the uniform area-radius estimates on strict prefixes close at
the last point of a segment already contained in the development. -/
theorem coneDatum_memY_of_uniform_prefixes {Λ R α u l A : ℝ} {d : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hdev : IsDevelopment 2 Λ R d D Ω r φ) (hα : 0 < α)
    (hl : 0 < l) (hA : 0 ≤ A)
    (hS : ∀ v ∈ Icc u (u+l), (u,v) ∈ D)
    (hv : ∀ v ∈ Icc u (u+l), 0 < partialV D r (u,v))
    (hprefix : ∀ b ∈ Ioo u (u+l), ∃ F : ℝ → ℝ,
      MemY α (r (u,b)) F ∧ yNorm α (r (u,b)) F ≤ A ∧
        ∀ v ∈ Icc u b, φ (u,v) = F (r (u,v))) :
    MemY α (r (u,u+l)) (coneDatum r φ u l) ∧
      yNorm α (r (u,u+l)) (coneDatum r φ u l) ≤ 2*A := by
  let χ : ℝ → ℝ := fun v => r (u,v)
  let ψ : ℝ → ℝ := fun v => φ (u,v)
  have hs := hdev.2.2.2.2.2.1
  have hχ : ContDiffOn ℝ 3 χ (Icc u (u+l)) :=
    hs.2.2.2.1.comp (contDiffOn_const.prodMk contDiffOn_id) hS
  have hψ : ContDiffOn ℝ 2 ψ (Icc u (u+l)) :=
    hs.2.2.2.2.1.comp (contDiffOn_const.prodMk contDiffOn_id) hS
  have hχ' : ∀ v ∈ Icc u (u+l), 0 < derivWithin χ (Icc u (u+l)) v := by
    intro v hv'
    have hh := (hs.2.2.2.1.differentiableOn (by norm_num) _ (hS v hv')).hasFDerivWithinAt.comp_hasDerivWithinAt
      v (((hasDerivAt_const v u).prodMk (hasDerivAt_id v)).hasDerivWithinAt)
      hS
    have he : derivWithin χ (Icc u (u+l)) v = partialV D r (u,v) :=
      hh.derivWithin (uniqueDiffOn_Icc (by linarith) v hv')
    rw [he]
    exact hv v hv'
  have hdif := Model2.isIncrDiffeoOn_of_contDiffOn_derivWithin_pos ordConnected_Icc
    (show (Icc u (u+l)).Nontrivial from
      ⟨u,⟨le_rfl,by linarith⟩,u+l,⟨by linarith,le_rfl⟩,by linarith⟩)
    hχ (by norm_num) hχ'
  have hzero : χ u = 0 :=
    (hdev.2.2.2.2.2.2.1 _ (hS u ⟨le_rfl,by linarith⟩)).2.mpr rfl
  have himage : χ '' Icc u (u+l) = Icc 0 (χ (u+l)) := by
    simpa only [hzero] using hχ.continuousOn.image_Icc_of_monotoneOn
      (by linarith : u ≤ u+l) hdif.strictMonoOn.monotoneOn
  have hdif' : IsIncrDiffeoOn 3 χ (Function.invFunOn χ (Icc u (u+l)))
      (Icc u (u+l)) (Icc 0 (χ (u+l))) := by simpa only [himage] using hdif
  have hρ : 0 < χ (u+l) := by
    have hh := hdif.strictMonoOn (show u ∈ Icc u (u+l) from ⟨le_rfl,by linarith⟩)
      (show u+l ∈ Icc u (u+l) from ⟨by linarith,le_rfl⟩) (by linarith)
    rwa [hzero] at hh
  have hfull : ContDiffOn ℝ 2 (coneDatum r φ u l) (Icc 0 (χ (u+l))) :=
    hψ.comp (hdif'.contDiffOn_inv.of_le (by norm_num)) hdif'.mapsTo_inv
  have hcanonical := (gtCtRs_coneChart hdev hl hS hv).2.2.2.2
  apply memY_of_uniform_restrictions hα hρ hA hfull
  intro s hs'
  have hz : (s+χ (u+l))/2 ∈ Icc 0 (χ (u+l)) := by
    constructor <;> linarith only [hs'.1,hs'.2]
  rw [← himage] at hz
  obtain ⟨b,hb,hbval⟩ := hz
  have hub : u < b := by
    by_contra hn
    have he : b = u := le_antisymm (le_of_not_gt hn) hb.1
    rw [he,hzero] at hbval
    linarith only [hbval,hs'.1,hρ]
  have hbl : b < u+l := by
    by_contra hn
    have he : b = u+l := le_antisymm hb.2 (le_of_not_gt hn)
    rw [he] at hbval
    linarith only [hbval,hs'.2]
  obtain ⟨F,hF,hFN,hdata⟩ := hprefix b ⟨hub,hbl⟩
  have hsχ : s ≤ χ b := by rw [hbval]; linarith only [hs'.2]
  have hsub : Icc u b ⊆ Icc u (u+l) := Icc_subset_Icc le_rfl hb.2
  have himgb : χ '' Icc u b = Icc 0 (χ b) := by
    simpa only [hzero] using (hχ.continuousOn.mono hsub).image_Icc_of_monotoneOn
      hub.le (hdif.strictMonoOn.monotoneOn.mono hsub)
  have heq : EqOn (coneDatum r φ u l) F (Icc 0 (χ b)) := by
    intro x hx
    rw [← himgb] at hx
    obtain ⟨v,hv',rfl⟩ := hx
    exact (hcanonical v (hsub hv')).trans (hdata v hv')
  have hfres := memY_restrict hF hs'.1 hsχ
  have hes := heq.mono (Icc_subset_Icc le_rfl hsχ)
  exact ⟨Pers259.memY_congr hfres.1 hes,by
    rw [Pers270.yNorm_congr hes]
    exact hfres.2.trans hFN⟩

/-- Graph node GT-CT-CEXT#stage1, datum bound:
one area-radius Y cap, fixed before the fields and eta, holds on every
closed restart segment ending at the missing centre time. -/
theorem gtCtCext_stage1_data (K M a L α : ℝ) (ha : 0 < a)
    (hα : 1/2 < α ∧ α < 1) :
    ∃ A : ℝ, 0 ≤ A ∧
    ∀ (Λ R : ℝ) (d : ℝ → ℝ) (D : Set (ℝ × ℝ)) (Ω r φ : ℝ × ℝ → ℝ),
      Λ < 0 → |Λ| = L → a ≤ 2*R → IsDevelopment 2 Λ R d D Ω r φ →
      MemY α R d → yNorm α R d ≤ M →
      (a,a) ∉ D → centreTriangle 0 a \ {(a,a)} ⊆ D →
      LowerBounds K (centreTriangle 0 a \ {(a,a)}) D Ω r φ →
      ∀ eta ∈ Ioo 0 a,
        MemY α (r (a-eta,a)) (coneDatum r φ (a-eta) eta) ∧
        yNorm α (r (a-eta,a)) (coneDatum r φ (a-eta) eta) ≤ A ∧
        (∀ v ∈ Icc (a-eta) a, K⁻¹ ≤ partialV D r (a-eta,v)) := by
  by_cases hKM : 1 ≤ K ∧ 0 ≤ M
  · have hK0 : 0 < K := zero_lt_one.trans_le hKM.1
    obtain ⟨P,hP,hTop⟩ := Pers270.ctxPers_top_uniform K M a L α ha hα
    obtain ⟨B,hB,hArea⟩ := Pers270.ctxPers_areaDatum_uniform K M a L α P
      hKM.1 hKM.2 ha.le hα hP
    refine ⟨2*B,by positivity,?_⟩
    intro Λ R d D Ω r φ hΛ hL haR hdev hd hNorm ho hfill hb0 eta heta
    have hb := Pers270.lowerBounds_restrict (show lowerRegion a D ⊆ centreTriangle 0 a \ {(a,a)} from
      fun p hp => ⟨⟨hp.1,hp.2.1,hp.2.2.1⟩,fun he => ho (he ▸ hp.2.2.2)⟩) hb0
    have htop := hTop Λ R d D Ω r φ hΛ hL haR hdev hd hNorm hfill hb
    have hS : ∀ v ∈ Icc (a-eta) (a-eta+eta), (a-eta,v) ∈ D := by
      intro v hv'
      apply hfill
      refine ⟨⟨by linarith [heta.2],hv'.1,by linarith [hv'.2]⟩,?_⟩
      intro he
      have he' := congrArg Prod.fst he
      dsimp at he'
      linarith only [he',heta.1]
    have hseg (v : ℝ) (hv' : v ∈ Icc (a-eta) a) :
        (a-eta,v) ∈ centreTriangle 0 a \ {(a,a)} := by
      refine ⟨⟨by linarith [heta.2],hv'.1,hv'.2⟩,?_⟩
      intro he
      have he' := congrArg Prod.fst he
      dsimp at he'
      linarith only [he',heta.1]
    have hpos : ∀ v ∈ Icc (a-eta) (a-eta+eta), 0 < partialV D r (a-eta,v) := by
      intro v hv'
      exact (inv_pos.mpr hK0).trans_le (hb0.radiusVLower _ (hseg v (by simpa using hv')))
    have hc := coneDatum_memY_of_uniform_prefixes hdev (by linarith only [hα.1]) heta.1 hB hS hpos (by
      intro b hb'
      have hb0' : 0 < b := by linarith only [heta.2,hb'.1]
      have hba : b < a := by linarith only [hb'.2]
      have hsub := truncatedTriangle_subset_lowerRegion hdev hfill hba
      exact hArea Λ R d D Ω r φ hL hdev hb hd hNorm b hb0' hsub
        (htop b ⟨hb0',hba⟩).2 (a-eta) ⟨by linarith only [heta.2],hb'.1⟩)
    simpa only [sub_add_cancel] using
      (show MemY α (r (a-eta,a-eta+eta)) (coneDatum r φ (a-eta) eta) ∧
        yNorm α (r (a-eta,a-eta+eta)) (coneDatum r φ (a-eta) eta) ≤ 2*B ∧
        (∀ v ∈ Icc (a-eta) a, K⁻¹ ≤ partialV D r (a-eta,v)) from
          ⟨hc.1,hc.2,fun v hv' => hb0.radiusVLower _ (hseg v hv')⟩)
  · refine ⟨0,le_rfl,?_⟩
    intro Λ R d D Ω r φ _ _ _ hdev _ hNorm ho _ hb0
    have hb := Pers270.lowerBounds_restrict (show lowerRegion a D ⊆ centreTriangle 0 a \ {(a,a)} from
      fun p hp => ⟨⟨hp.1,hp.2.1,hp.2.2.1⟩,fun he => ho (he ▸ hp.2.2.2)⟩) hb0
    exact (hKM ⟨ctxPersStep0_one_le_K hdev ha.le hb,yNorm_nonneg.trans hNorm⟩).elim

end CriticalCollapse.Cxt273
