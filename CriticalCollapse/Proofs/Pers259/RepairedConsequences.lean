module

public import CriticalCollapse.Proofs.Pers259.RepairedClosedPersistence
public import CriticalCollapse.Proofs.Rho254.Main

@[expose] public section
namespace CriticalCollapse.Pers259.Repaired
open Set CentreExt CextO CextO2 BdBondi
open Pers259
open scoped ENNReal

/-- Graph node GT-CT-PERS-L#J-nonempty, exact MAIN
threshold, open setting. The stronger global finiteness theorem uses only the independent
qualitative CORE seed; thus this corollary introduces no circular use of this threshold. -/
theorem gtCtPersL_jNonempty {Λ R a α K M : ℝ} {d : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (ha : 0 < a) (hdev : IsDevelopment 2 Λ R d D Ω r φ)
    (hfill : centreTriangle 0 a \ {(a,a)} ⊆ D)
    (hb : LowerBounds K (lowerRegion a D) D Ω r φ)
    (hd : YClass.MemY α R d) (hNorm : YClass.yNorm α R d ≤ M)
    (hα : 1/2 < α ∧ α < 1) (haR : a ≤ 2*R) :
    ∀ τ ∈ Ioo 0 a, τ ≤ Rho254.vStar Λ α M (min R 1)/2 →
      truncatedTopTwo α τ Ω r φ < ⊤ := by
  intro τ hτ _
  exact gtCtPersL_topTwo_finite hΛ ha hdev hfill hb hd hNorm hα haR τ hτ

/-- Graph node GT-CT-PERS-L#J-nonempty, P-closed setting (L.775).
The MAIN threshold is unchanged, and the top endpoint is included. -/
theorem gtCtPersL_jNonempty_closed {Λ R a α K M : ℝ} {d : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (ha : 0 < a) (hdev : IsDevelopment 2 Λ R d D Ω r φ)
    (hD : centreTriangle 0 a ⊆ D)
    (hb : LowerBounds K (lowerRegion a D) D Ω r φ)
    (hd : YClass.MemY α R d) (hNorm : YClass.yNorm α R d ≤ M)
    (hα : 1/2 < α ∧ α < 1) (haR : a ≤ 2*R) :
    ∀ τ ∈ Ioc 0 a, τ ≤ Rho254.vStar Λ α M (min R 1)/2 →
      truncatedTopTwo α τ Ω r φ < ⊤ := by
  obtain ⟨C,_,h⟩ := gtCtPersL_jArgument_closed K M a |Λ| α ha hα
  intro τ hτ _
  exact ((h Λ R d D Ω r φ hΛ rfl haR hdev hd hNorm hD hb).2 τ hτ).trans_lt
    ENNReal.ofReal_lt_top

/-- Graph node GT-CT-PERS-L#J-closed: restriction
monotonicity on the P-closed interval, using only within-domain C3/C2 derivatives
supplied by the source development. -/
theorem gtCtPersL_truncatedTopTwo_mono_closed {Λ R a α : ℝ} {d : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hdev : IsDevelopment 2 Λ R d D Ω r φ) (hfull : centreTriangle 0 a ⊆ D) :
    MonotoneOn (fun τ => truncatedTopTwo α τ Ω r φ) (Ioc 0 a) := by
  intro s hs t ht hst
  have hsub : centreTriangle 0 t ⊆ D := fun p hp =>
    hfull ⟨hp.1,hp.2.1,hp.2.2.trans ht.2⟩
  have hsol := hdev.2.2.2.2.2.1
  apply topTwo_mono (Q := rhoTDomain (centreTriangle 0 s)) (D := rhoTDomain (centreTriangle 0 t))
    (fun q hq => ⟨hq.1,hq.2.1,hq.2.2.trans hst⟩)
    (uniqueDiffOn_rhoTDomain (uniqueDiffOn_centreTriangle hs.1))
    (uniqueDiffOn_rhoTDomain (uniqueDiffOn_centreTriangle ht.1))
  · exact contDiffOn_pullbackRhoT ((hsol.2.2.1.log
      (fun p hp => (hsol.2.2.2.2.2.1 p hp).ne')).mono hsub)
  · exact contDiffOn_pullbackRhoT (hsol.2.2.2.1.mono hsub)
  · exact contDiffOn_pullbackRhoT (hsol.2.2.2.2.1.mono hsub)

/-- Graph node GT-CT-PERS-L#J-closed, with the
uniform constant chosen before fields: initial-segment monotonicity, the uniform estimate
on J, and membership of its supremum whenever that supremum lies in the source interval. -/
theorem gtCtPersL_jClosed (K M a L α : ℝ) (ha : 0 < a) (hα : 1/2 < α ∧ α < 1) :
    ∃ C : ℝ, 0 ≤ C ∧
    ∀ (Λ R : ℝ) (d : ℝ → ℝ) (D : Set (ℝ × ℝ)) (Ω r φ : ℝ × ℝ → ℝ),
      Λ < 0 → |Λ| = L → a ≤ 2*R → IsDevelopment 2 Λ R d D Ω r φ →
      YClass.MemY α R d → YClass.yNorm α R d ≤ M →
      centreTriangle 0 a \ {(a,a)} ⊆ D → LowerBounds K (lowerRegion a D) D Ω r φ →
      MonotoneOn (fun τ => truncatedTopTwo α τ Ω r φ) (Ioo 0 a) ∧
      (∀ τ ∈ Ioo 0 a, truncatedTopTwo α τ Ω r φ < ⊤ →
        truncatedTopTwo α τ Ω r φ ≤ ENNReal.ofReal C) ∧
      (sSup {τ | τ ∈ Ioo 0 a ∧ truncatedTopTwo α τ Ω r φ < ⊤} ∈ Ioo 0 a →
        sSup {τ | τ ∈ Ioo 0 a ∧ truncatedTopTwo α τ Ω r φ < ⊤} ∈
          {τ | τ ∈ Ioo 0 a ∧ truncatedTopTwo α τ Ω r φ < ⊤} ∧
        truncatedTopTwo α (sSup {τ | τ ∈ Ioo 0 a ∧ truncatedTopTwo α τ Ω r φ < ⊤}) Ω r φ ≤
          ENNReal.ofReal C) := by
  obtain ⟨C,hC,hall⟩ := gtCtPersL_jArgument K M a L α ha hα
  refine ⟨C,hC,?_⟩
  intro Λ R d D Ω r φ hΛ hL haR hdev hd hNorm hfill hb
  have hbound := (hall Λ R d D Ω r φ hΛ hL haR hdev hd hNorm hfill hb).2
  have h := gtCtPersL_jClosed_of_uniformBound hdev hfill hα.1 hC (fun τ hτ _ => hbound τ hτ)
  exact ⟨h.1,h.2.1,fun hs => ⟨⟨hs,(h.2.2 hs).1⟩,(h.2.2 hs).2⟩⟩

/-- Graph node GT-CT-PERS-L#J-closed, P-closed setting (L.776–778): the
same constant controls J and its supremum, including a when the closed triangle is in D. -/
theorem gtCtPersL_jClosed_closed (K M a L α : ℝ) (ha : 0 < a) (hα : 1/2 < α ∧ α < 1) :
    ∃ C : ℝ, 0 ≤ C ∧
    ∀ (Λ R : ℝ) (d : ℝ → ℝ) (D : Set (ℝ × ℝ)) (Ω r φ : ℝ × ℝ → ℝ),
      Λ < 0 → |Λ| = L → a ≤ 2*R → IsDevelopment 2 Λ R d D Ω r φ →
      YClass.MemY α R d → YClass.yNorm α R d ≤ M →
      centreTriangle 0 a ⊆ D → LowerBounds K (lowerRegion a D) D Ω r φ →
      MonotoneOn (fun τ => truncatedTopTwo α τ Ω r φ) (Ioc 0 a) ∧
      (∀ τ ∈ Ioc 0 a, truncatedTopTwo α τ Ω r φ < ⊤ →
        truncatedTopTwo α τ Ω r φ ≤ ENNReal.ofReal C) ∧
      (sSup {τ | τ ∈ Ioc 0 a ∧ truncatedTopTwo α τ Ω r φ < ⊤} ∈ Ioc 0 a →
        sSup {τ | τ ∈ Ioc 0 a ∧ truncatedTopTwo α τ Ω r φ < ⊤} ∈
          {τ | τ ∈ Ioc 0 a ∧ truncatedTopTwo α τ Ω r φ < ⊤} ∧
        truncatedTopTwo α (sSup {τ | τ ∈ Ioc 0 a ∧ truncatedTopTwo α τ Ω r φ < ⊤}) Ω r φ ≤
          ENNReal.ofReal C) := by
  obtain ⟨C,hC,hall⟩ := gtCtPersL_jArgument_closed K M a L α ha hα
  refine ⟨C,hC,?_⟩
  intro Λ R d D Ω r φ hΛ hL haR hdev hd hNorm hfull hb
  have hbound := (hall Λ R d D Ω r φ hΛ hL haR hdev hd hNorm hfull hb).2
  refine ⟨gtCtPersL_truncatedTopTwo_mono_closed hdev hfull,fun τ hτ _ => hbound τ hτ,?_⟩
  intro hs
  exact ⟨⟨hs,(hbound _ hs).trans_lt ENNReal.ofReal_lt_top⟩,hbound _ hs⟩

end CriticalCollapse.Pers259.Repaired
