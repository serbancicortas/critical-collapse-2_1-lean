module

public import CriticalCollapse.Proofs.Upg277.ConeSecond
public import CriticalCollapse.Proofs.Upg277.HolCompact
public import CriticalCollapse.Proofs.Pers270.Open
public import CriticalCollapse.Proofs.CextO2.EdgeData
public import CriticalCollapse.Proofs.Pers259.FarDatum

@[expose] public section
namespace CriticalCollapse.Upg277
open Set CentreExt DoubleNull BdBondi CextO CextO2 CtxHol ZClass
open scoped ENNReal

/-- Graph node GT-CT-CEXT#stage2, characteristic HOL inputs
: the actual bottom edge lies in an old PERS
triangle and the left edge lies on the original cone. All six second-order
Holder inputs follow from the source hypotheses. -/
theorem gtCtCext_stage2_edges {Λ R a eta eps0 α K M : ℝ} {d : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (hdev : IsDevelopment 2 Λ R d D Ω r φ)
    (hd : YClass.MemY α R d) (hNorm : YClass.yNorm α R d ≤ M)
    (hα : 1/2 < α ∧ α < 1) (haR : a+eps0 ≤ 2*R)
    (ho : (a,a) ∉ D) (hfill : centreTriangle 0 a \ {(a,a)} ⊆ D)
    (hb0 : LowerBounds K (centreTriangle 0 a \ {(a,a)}) D Ω r φ)
    (heta : eta ∈ Ioo 0 a) (heps : 0 < eps0) :
    edgeTwo α 0 (a-eta) (a-eta/2) (a+eps0) Ω r φ < ⊤ := by
  have hη : 0 < eta := heta.1
  have ha : 0 < a := heta.1.trans heta.2
  have hu : 0 < a-eta := by linarith [heta.2]
  have hv : a-eta/2 < a+eps0 := by linarith [heta.1]
  have hb := Pers270.lowerBounds_restrict (show lowerRegion a D ⊆ centreTriangle 0 a \ {(a,a)} from
    fun p hp => ⟨⟨hp.1,hp.2.1,hp.2.2.1⟩,fun he => ho (he ▸ hp.2.2.2)⟩) hb0
  obtain ⟨P,hP,hTop⟩ := Pers270.ctxPers_top_uniform K M a |Λ| α ha hα
  have hta : a ≤ 2*R := by linarith
  have ht := hTop Λ R d D Ω r φ hΛ rfl hta hdev hd hNorm hfill hb
  let τ := a-eta/4
  have hτ : τ ∈ Ioo 0 a := by dsimp [τ]; constructor <;> linarith [heta.1,heta.2]
  have hbottomφ := ctxStrip_oldScalarEdge (v := a-eta/2) hdev hfill hτ (by linarith [hα.1])
    hα.2.le (show 0 < eta/4 by positivity) hP le_rfl hu (by linarith [heta.1])
    (by dsimp [τ]; linarith [heta.1]) (ht τ hτ).2
  have hbottomω := ctxStrip_oldLogLapseEdge (v := a-eta/2) hdev hfill hτ hα.1.le hP le_rfl hu
    (by linarith [heta.1]) (by dsimp [τ]; linarith [heta.1]) (ht τ hτ).2
  have hbottomr := ctxStrip_oldRadiusEdge (v := a-eta/2) hdev hfill hτ hα.1.le hP le_rfl hu
    (by linarith [heta.1]) (by dsimp [τ]; linarith [heta.1]) (ht τ hτ).2
  have hcone := gtCtCext_stage2_cone hdev hd hα (show 0 < a-eta/2 by linarith [heta.2]) hv haR
  unfold edgeTwo
  exact ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr
    ⟨ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr
      ⟨hbottomφ.trans_lt ENNReal.ofReal_lt_top,hcone.1⟩,
      hbottomω.trans_lt ENNReal.ofReal_lt_top⟩,hcone.2.1⟩,
      hbottomr.trans_lt ENNReal.ofReal_lt_top⟩,hcone.2.2⟩

end CriticalCollapse.Upg277
