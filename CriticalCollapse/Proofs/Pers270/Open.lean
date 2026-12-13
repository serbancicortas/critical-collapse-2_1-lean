module

public import CriticalCollapse.Proofs.Pers270.Tops
public import CriticalCollapse.Proofs.Pers270.AreaDatum
public import CriticalCollapse.Proofs.Pers270.HalfOpenArea

@[expose] public section
namespace CriticalCollapse.Pers270
open Set CentreExt CextO CextO2 BdBondi DoubleNull YClass
open scoped ENNReal

/-- Graph node CTX-PERS, source-region bookkeeping: the source (K) bounds restrict to every smaller carrier. -/
theorem lowerBounds_restrict {K : ℝ} {S T D : Set (ℝ × ℝ)}
    {Ω r φ : ℝ × ℝ → ℝ} (h : S ⊆ T) (hb : LowerBounds K T D Ω r φ) :
    LowerBounds K S D Ω r φ :=
  ⟨fun p hp => hb.scalar p (h hp),fun p hp => hb.lapseLower p (h hp),
    fun p hp => hb.lapseUpper p (h hp),fun p hp => hb.radiusVLower p (h hp),
    fun p hp => hb.radiusVUpper p (h hp),fun p hp => hb.radiusULower p (h hp),
    fun p hp => hb.radiusUUpper p (h hp)⟩

/-- Graph node CTX-PERS, full consumed form:
(i) both model tracked levels are uniformly bounded; (ii) each induced
datum on the entire half-open cone has Y norm at most 4C in v and at
most C in area radius. The final persistence constant is enlarged to
include the area-radius factor. It is chosen before all developments.
The half-open Y carrier is the compact-exhaustion form of the source norm. -/
theorem ctxPers (K M a R L α : ℝ) (ha : 0 < a) (hα : 1/2 < α ∧ α < 1) :
    ∃ C : ℝ, 0 ≤ C ∧
    ∀ (Λ : ℝ) (d : ℝ → ℝ) (D : Set (ℝ × ℝ)) (Ω r φ : ℝ × ℝ → ℝ),
      Λ < 0 → |Λ| = L → a ≤ 2*R → IsDevelopment 2 Λ R d D Ω r φ →
      MemY α R d → yNorm α R d ≤ M →
      (a,a) ∉ D → centreTriangle 0 a \ {(a,a)} ⊆ D →
      LowerBounds K (centreTriangle 0 a \ {(a,a)}) D Ω r φ →
      (∀ τ ∈ Ioo 0 a,
        truncatedTopOne α τ Ω r φ ≤ ENNReal.ofReal C ∧
        truncatedTopTwo α τ Ω r φ ≤ ENNReal.ofReal C) ∧
      (∀ u ∈ Ico 0 a,
        MemYOpen α (a-u) (fun x => φ (u,u+x)) ∧
        yOpenNorm α (a-u) (fun x => φ (u,u+x)) ≤ 4*C ∧
        ∃ q : ℝ, 0 < q ∧ (fun v => r (u,v)) '' Ico u a = Ico 0 q ∧
          ∃ F : ℝ → ℝ, MemYOpen α q F ∧ yOpenNorm α q F ≤ C ∧
            ∀ v ∈ Ico u a, φ (u,v) = F (r (u,v))) := by
  by_cases hv : 1 ≤ K ∧ 0 ≤ M
  · have hK0 : 0 < K := zero_lt_one.trans_le hv.1
    obtain ⟨P,hP,hT⟩ := ctxPers_top_uniform K M a L α ha hα
    obtain ⟨A,hA,hArea⟩ := ctxPers_areaDatum_uniform K M a L α P hv.1 hv.2 ha.le hα hP
    let B := M+a*K+K+2*P
    let C := max P (max B A)
    have hPC : P ≤ C := le_max_left _ _
    have hBC : B ≤ C := (le_max_left _ _).trans (le_max_right _ _)
    have hAC : A ≤ C := (le_max_right _ _).trans (le_max_right _ _)
    have hC : 0 ≤ C := hP.trans hPC
    refine ⟨C,hC,?_⟩
    intro Λ d D Ω r φ hΛ hL haR hdev hd hNorm ho hfill hb0
    have hsub : lowerRegion a D ⊆ centreTriangle 0 a \ {(a,a)} := by
      intro p hp
      exact ⟨⟨hp.1,hp.2.1,hp.2.2.1⟩,fun he => ho (he ▸ hp.2.2.2)⟩
    have hb := lowerBounds_restrict hsub hb0
    have htop := hT Λ R d D Ω r φ hΛ hL haR hdev hd hNorm hfill hb
    have htri (b : ℝ) (hb : b < a) := truncatedTriangle_subset_lowerRegion hdev hfill hb
    refine ⟨fun τ hτ => ⟨(htop τ hτ).1.trans (ENNReal.ofReal_le_ofReal hPC),
      (htop τ hτ).2.trans (ENNReal.ofReal_le_ofReal hPC)⟩,?_⟩
    intro u hu
    have hlocal : ∀ t ∈ Ioo 0 (a-u),
        MemY α t (fun x => φ (u,u+x)) ∧ yNorm α t (fun x => φ (u,u+x)) ≤ 4*C := by
      intro t ht
      have hba : u+t < a := by linarith only [ht.2]
      have hb0 : 0 < u+t := by linarith only [hu.1,ht.1]
      have hd' := ctxPers_modelDatum hdev hb hd hNorm hα hK0.le ha.le hb0 (htri (u+t) hba)
        hP (htop (u+t) ⟨hb0,hba⟩).2 (show u ∈ Ico 0 (u+t) from ⟨hu.1,by linarith only [ht.1]⟩)
      simp only [add_sub_cancel_left] at hd'
      exact ⟨hd'.1,hd'.2.trans (mul_le_mul_of_nonneg_left hBC (by norm_num))⟩
    have hmodel := memYOpen_of_uniform (by positivity : 0 ≤ 4*C) hlocal
    refine ⟨hmodel.1,hmodel.2,?_⟩
    have hmap : ∀ v ∈ Ico u a, (u,v) ∈ lowerRegion a D :=
      fun v hv => htri v hv.2 ⟨hu.1,hv.1,le_rfl⟩
    have hc : ContinuousOn (fun v => r (u,v)) (Ico u a) :=
      hdev.2.2.2.2.2.1.2.2.2.1.continuousOn.comp
        (continuous_const.prodMk continuous_id).continuousOn (fun v hv => (hmap v hv).2.2.2)
    have hm : StrictMonoOn (fun v => r (u,v)) (Ico u a) := by
      intro x hx y hy hxy
      have hs : ∀ v ∈ Icc u y, (u,v) ∈ lowerRegion a D :=
        fun v hv => hmap v ⟨hv.1,hv.2.trans_lt hy.2⟩
      exact Pers251.gtCtPersL_jOpen_coneRadius_strictMono hK0 hdev hb hs
        ⟨hx.1,hxy.le⟩ ⟨hy.1,le_rfl⟩ hxy
    have hz : r (u,u) = 0 :=
      (hdev.2.2.2.2.2.2.1 (u,u) (hmap u ⟨le_rfl,hu.2⟩).2.2.2).2.mpr rfl
    have hbdd : BddAbove ((fun v => r (u,v)) '' Ico u a) := by
      refine ⟨a*K,?_⟩
      rintro _ ⟨v,hv,rfl⟩
      exact (le_abs_self _).trans (ctxPersP1_radius_bound hdev hb (hmap v hv))
    apply halfOpen_areaDatum hu.2 hC hc hm hz hbdd
    intro b hb'
    obtain ⟨F,hF,hFN,hdata⟩ := hArea Λ R d D Ω r φ hL hdev hb hd hNorm b
      (hu.1.trans_lt hb'.1) (htri b hb'.2) (htop b ⟨hu.1.trans_lt hb'.1,hb'.2⟩).2 u ⟨hu.1,hb'.1⟩
    exact ⟨F,hF,hFN.trans hAC,hdata⟩
  · refine ⟨0,le_rfl,?_⟩
    intro Λ d D Ω r φ _ _ _ hdev _ hNorm ho _ hb0
    have hb := lowerBounds_restrict (show lowerRegion a D ⊆ centreTriangle 0 a \ {(a,a)} from
      fun p hp => ⟨⟨hp.1,hp.2.1,hp.2.2.1⟩,fun he => ho (he ▸ hp.2.2.2)⟩) hb0
    exact (hv ⟨ctxPersStep0_one_le_K hdev ha.le hb,yNorm_nonneg.trans hNorm⟩).elim

end CriticalCollapse.Pers270
