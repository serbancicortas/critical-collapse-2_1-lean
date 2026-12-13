module

public import CriticalCollapse.Proofs.GtMisc.RadiusBounds
public import CriticalCollapse.Proofs.GtMisc.SliceBounds

@[expose] public section
namespace CriticalCollapse.GtMisc
open Set DoubleNull

/--: the union of the two characteristic data edges. -/
def dataEdges (u₁ u₂ v₁ v₂ : ℝ) : Set (ℝ × ℝ) :=
  leftEdge u₁ v₁ v₂ ∪ bottomEdge u₁ u₂ v₁

/-- Graph node GT-22#first-order-bounds:
every continuous field or jet on the development has a finite positive sup
bound on its compact data edges, including transversal derivatives. -/
theorem gt22_edgeBound {D S : Set (ℝ × ℝ)} {u₁ u₂ v₁ v₂ : ℝ}
    (H : RectanglePast D S u₁ u₂ v₁ v₂) {f : ℝ × ℝ → ℝ}
    (hf : ContinuousOn f D) : ∃ A > 0, ∀ q ∈ dataEdges u₁ u₂ v₁ v₂, |f q| ≤ A := by
  have hcomp : IsCompact (dataEdges u₁ u₂ v₁ v₂) :=
    (isCompact_singleton.prod isCompact_Icc).union (isCompact_Icc.prod isCompact_singleton)
  have hsub : dataEdges u₁ u₂ v₁ v₂ ⊆ D := by
    intro q hq
    rcases hq with hq | hq
    · exact (H.subset (H.left hq)).2
    · exact (H.subset (H.bottom hq)).2
  obtain ⟨M,hM⟩ := hcomp.exists_bound_of_continuousOn (hf.mono hsub)
  exact ⟨|M| + 1,by positivity,fun q hq => (hM q hq).trans (by linarith [le_abs_self M])⟩

/-- Graph node GT-22#first-order-bounds:
all geometric bounds in steps A–C, derived on an arbitrary past subset from
compact data-edge bounds, the wave equation, Raychaudhuri and Gronwall.
The constants are constructed from the edge radius maximum, K_L, the edge
radius first-jet sups, |Lambda| and the two rectangle lengths. -/
theorem gt22_geometryBounds {k : ℕ} {Λ rIn u₁ u₂ v₁ v₂ : ℝ} {φd : ℝ → ℝ}
    {D S : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hdev : IsDevelopment k Λ rIn φd D Ω2 r φ) (hΛ : Λ < 0)
    (H : RectanglePast D S u₁ u₂ v₁ v₂) (hu : u₁ ≤ u₂) (hv : v₁ ≤ v₂) :
    ∃ C > 0, ∀ p ∈ S, r p ≤ C ∧ |partialU D r p| ≤ C ∧ |partialV D r p| ≤ C ∧ Ω2 p ≤ C := by
  have hs := hdev.2.2.2.2.2.1
  have hr2 : ContDiffOn ℝ 2 r D := hs.2.2.2.1.of_le (by
    have hk := hs.1; norm_cast at hk ⊢; omega)
  obtain ⟨R₁,c_B,C_L,hc,⟨a,ha,hRa⟩,hRmax,_hCL,_hCLmax,hAB⟩ := gt22_firstOrderAB_uniform hdev hΛ H hu hv
  have hR : 0 ≤ R₁ := by
    rw [← hRa]
    exact (hdev.2.2.2.2.2.2.1 a (H.subset (H.left ha)).2).1
  have hrad : ∀ p ∈ S, r p ≤ R₁ := fun p hp => (hAB p hp).1
  obtain ⟨K_L,hK,_hKL,hΩratio⟩ := gt22_lapseRatio_uniform hdev hΛ H
  have hdu := (contDiffOn_partialU (n := 1) hr2 hs.2.1).continuousOn
  have hdv := (contDiffOn_partialV (n := 1) hr2 hs.2.1).continuousOn
  obtain ⟨A,hA,hAb⟩ := gt22_edgeBound H hdu
  obtain ⟨V,hV,hVb⟩ := gt22_edgeBound H hdv
  let Cdu := A*Real.exp ((|Λ| / 2*R₁*K_L)*(v₂-v₁))
  have hCdu : 0 < Cdu := by dsimp [Cdu]; positivity
  have hduBound : ∀ p ∈ S, |partialU D r p| ≤ Cdu :=
    gt22_incomingBound_of_ratio hdev hΛ H hA.le hR hK.le
      (fun q hq => hAb q (Or.inr hq)) hrad hΩratio
  let CΩ := K_L*Cdu
  have hCΩ : 0 < CΩ := mul_pos hK hCdu
  have hΩBound : ∀ p ∈ S, Ω2 p ≤ CΩ := by
    intro p hp
    refine (hΩratio p hp).trans (mul_le_mul_of_nonneg_left ?_ hK.le)
    exact (neg_le_abs _).trans (hduBound p hp)
  let B := |Λ| / 2*CΩ*R₁
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hmix : ∀ p ∈ S, |partialU D (partialV D r) p| ≤ B := by
    intro p hp
    have hpD := (H.subset hp).2
    rw [(BpMon4.gt08_radiusMixedEquation hdev hΛ hpD).1,abs_div,abs_mul,abs_mul,
      abs_of_pos (hs.2.2.2.2.2.1 p hpD),abs_of_nonneg (hdev.2.2.2.2.2.2.1 p hpD).1]
    norm_num only [abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    calc |Λ| * Ω2 p*r p/2 ≤ |Λ| * CΩ*R₁/2 := by
           gcongr
           · exact (hdev.2.2.2.2.2.2.1 p hpD).1
           · exact hΩBound p hp
           · exact hrad p hp
      _ = B := by dsimp [B]; ring
  have hdvBound : ∀ p ∈ S, |partialV D r p| ≤ V+(u₂-u₁)*B := by
    intro p hp
    have hpR := (H.subset hp).1
    have hh := gt22_partialV_bound hdev H hr2 hB hmix hp
    exact hh.trans (add_le_add (hVb _ (Or.inl ⟨rfl,hpR.2⟩)) le_rfl)
  let C := 1+R₁+Cdu+CΩ+V+(u₂-u₁)*B
  have hlen : 0 ≤ (u₂-u₁)*B := mul_nonneg (sub_nonneg.mpr hu) hB
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C,hC,?_⟩
  intro p hp
  have h1 := hrad p hp
  have h2 := hduBound p hp
  have h3 := hdvBound p hp
  have h4 := hΩBound p hp
  dsimp only [C] at *
  exact ⟨by linarith,by linarith,by linarith,by linarith⟩

end CriticalCollapse.GtMisc
