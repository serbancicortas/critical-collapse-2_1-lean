module

public import CriticalCollapse.Proofs.Pers270.AreaDatum
public import CriticalCollapse.Proofs.Pers270.Holder

@[expose] public section
namespace CriticalCollapse.Pers270
open Set CentreExt CextO CextO2 BdBondi DoubleNull YClass Loc4b
open scoped ENNReal

/-- Graph node CTX-PERS-CT, uniform form after the compactness choice of K
: one persistence constant, chosen before the fields,
controls both levels, all induced v and area-radius data, and finiteness of
all Holder norms on the closed triangle. Conclusions are stated directly. -/
theorem ctxPersCt_uniform (K M a R L α : ℝ) (ha : 0 < a) (hα : 1/2 < α ∧ α < 1) :
    ∃ C : ℝ, 0 ≤ C ∧
    ∀ (Λ : ℝ) (d : ℝ → ℝ) (D : Set (ℝ × ℝ)) (Ω r φ : ℝ × ℝ → ℝ),
      Λ < 0 → |Λ| = L → a ≤ 2*R → IsDevelopment 2 Λ R d D Ω r φ →
      MemY α R d → yNorm α R d ≤ M →
      centreTriangle 0 a ⊆ D → LowerBounds K (lowerRegion a D) D Ω r φ →
      (∀ τ ∈ Ioc 0 a,
        truncatedTopOne α τ Ω r φ ≤ ENNReal.ofReal C ∧
        truncatedTopTwo α τ Ω r φ ≤ ENNReal.ofReal C) ∧
      (∀ u ∈ Ico 0 a,
        MemY α (a-u) (fun x => φ (u,u+x)) ∧
        yNorm α (a-u) (fun x => φ (u,u+x)) ≤ 4*C ∧
        ∃ F : ℝ → ℝ, MemY α (r (u,a)) F ∧ yNorm α (r (u,a)) F ≤ C ∧
          ∀ v ∈ Icc u a, φ (u,v) = F (r (u,v))) ∧
      (∀ j ≤ 2, c3xHolderDerivativeSize j (α-1/2) (rhoTDomain (centreTriangle 0 a)) (pullbackRhoT φ) < ⊤) ∧
      (∀ j ≤ 2, c3xHolderDerivativeSize j (α-1/2) (rhoTDomain (centreTriangle 0 a))
        (pullbackRhoT (fun p => Real.log (Ω p))) < ⊤) ∧
      (∀ j ≤ 3, c3xHolderDerivativeSize j (α-1/2) (rhoTDomain (centreTriangle 0 a)) (pullbackRhoT r) < ⊤) := by
  by_cases hv : 1 ≤ K ∧ 0 ≤ M
  · have hK0 : 0 < K := zero_lt_one.trans_le hv.1
    obtain ⟨P,hP,hT⟩ := ctxPers_top_uniform K M a L α ha hα
    obtain ⟨Q,hQ,hTwo⟩ := ctxPersCt_topTwo_uniform K M a L α ha hα
    obtain ⟨A,hA,hArea⟩ := ctxPers_areaDatum_uniform K M a L α Q hv.1 hv.2 ha.le hα hQ
    let B := M+a*K+K+2*Q
    let C := max (4*P) (max Q (max B A))
    have hPC : 4*P ≤ C := le_max_left _ _
    have hQC : Q ≤ C := (le_max_left _ _).trans (le_max_right _ _)
    have hBC : B ≤ C := ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
    have hAC : A ≤ C := ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
    have hC : 0 ≤ C := (by positivity : 0 ≤ 4*P).trans hPC
    refine ⟨C,hC,?_⟩
    intro Λ d D Ω r φ hΛ hL haR hdev hd hNorm hD hb
    have hfill : centreTriangle 0 a \ {(a,a)} ⊆ D := fun p hp => hD hp.1
    have htop := hT Λ R d D Ω r φ hΛ hL haR hdev hd hNorm hfill hb
    have htwo := hTwo Λ R d D Ω r φ hΛ hL haR hdev hd hNorm hD hb
    have hsub : centreTriangle 0 a ⊆ lowerRegion a D := fun p hp => ⟨hp.1,hp.2.1,hp.2.2,hD hp⟩
    refine ⟨?_,?_,ctxPersCt_holder_finite hdev hD ha hα
      ((htwo a ⟨ha,le_rfl⟩).trans_lt ENNReal.ofReal_lt_top)⟩
    · intro τ hτ
      have hDτ : centreTriangle 0 τ ⊆ D :=
        fun p hp => hD ⟨hp.1,hp.2.1,hp.2.2.trans hτ.2⟩
      have hone := ctxPersCt_topOne_endpoint hdev hDτ hτ.1 hα.1 hP
        (fun s hs => (htop s ⟨hs.1,hs.2.trans_le hτ.2⟩).1)
      exact ⟨hone.trans (ENNReal.ofReal_le_ofReal hPC),
        (htwo τ hτ).trans (ENNReal.ofReal_le_ofReal hQC)⟩
    · intro u hu
      have hm := ctxPers_modelDatum hdev hb hd hNorm hα hK0.le ha.le ha hsub
        hQ (htwo a ⟨ha,le_rfl⟩) hu
      obtain ⟨F,hF,hFN,hdata⟩ := hArea Λ R d D Ω r φ hL hdev hb hd hNorm a ha hsub
        (htwo a ⟨ha,le_rfl⟩) u hu
      exact ⟨hm.1,hm.2.trans (mul_le_mul_of_nonneg_left hBC (by norm_num)),F,hF,hFN.trans hAC,hdata⟩
  · refine ⟨0,le_rfl,?_⟩
    intro Λ d D Ω r φ _ _ _ hdev _ hNorm _ hb
    exact (hv ⟨ctxPersStep0_one_le_K hdev ha.le hb,yNorm_nonneg.trans hNorm⟩).elim

/-- Graph node CTX-PERS-CT, source hypotheses:
compactness supplies K, and the uniform theorem supplies the common finite
persistence cap. Every closed outgoing datum is uniformly in Y in both
parameters, and every classical-order beta Holder norm is finite. -/
theorem ctxPersCt {Λ R a α : ℝ} {d : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (hα : 1/2 < α ∧ α < 1) (ha : 0 < a) (haR : a ≤ 2*R)
    (hdev : IsDevelopment 2 Λ R d D Ω r φ) (hd : MemY α R d)
    (hD : centreTriangle 0 a ⊆ D)
    (hv : ∀ p ∈ centreTriangle 0 a, 0 < partialV D r p) :
    ∃ C : ℝ, 0 ≤ C ∧
      (∀ τ ∈ Ioc 0 a,
        truncatedTopOne α τ Ω r φ ≤ ENNReal.ofReal C ∧
        truncatedTopTwo α τ Ω r φ ≤ ENNReal.ofReal C) ∧
      (∀ u ∈ Ico 0 a,
        MemY α (a-u) (fun x => φ (u,u+x)) ∧
        yNorm α (a-u) (fun x => φ (u,u+x)) ≤ 4*C ∧
        ∃ F : ℝ → ℝ, MemY α (r (u,a)) F ∧ yNorm α (r (u,a)) F ≤ C ∧
          ∀ v ∈ Icc u a, φ (u,v) = F (r (u,v))) ∧
      (∀ j ≤ 2, c3xHolderDerivativeSize j (α-1/2) (rhoTDomain (centreTriangle 0 a)) (pullbackRhoT φ) < ⊤) ∧
      (∀ j ≤ 2, c3xHolderDerivativeSize j (α-1/2) (rhoTDomain (centreTriangle 0 a))
        (pullbackRhoT (fun p => Real.log (Ω p))) < ⊤) ∧
      (∀ j ≤ 3, c3xHolderDerivativeSize j (α-1/2) (rhoTDomain (centreTriangle 0 a)) (pullbackRhoT r) < ⊤) := by
  obtain ⟨K,_,hb⟩ := ctxPersCt_lowerBounds hdev hΛ hD hv
  obtain ⟨C,hC,h⟩ := ctxPersCt_uniform K (yNorm α R d) a R |Λ| α ha hα
  exact ⟨C,hC,h Λ d D Ω r φ hΛ rfl haR hdev hd le_rfl hD hb⟩

end CriticalCollapse.Pers270
