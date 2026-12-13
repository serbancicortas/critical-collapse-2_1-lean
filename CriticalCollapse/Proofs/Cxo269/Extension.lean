module

public import CriticalCollapse.Proofs.Near256.PersistenceNear
public import CriticalCollapse.Proofs.Cxo269.Restart
public import CriticalCollapse.Proofs.Cxo269.Initial
public import CriticalCollapse.Proofs.Cext206.Extension

@[expose] public section
namespace CriticalCollapse.Cxo269
open Set CentreExt CextO CextO2 CextO3 BdBondi Pers259
open Near256
open scoped ENNReal

/-- Graph node GT-CT-CEXT-O, : the initial finite interval selects a small
iteration width, while the NEAR estimate holds at every such width. The
repaired J-open producer supplies the restart, the repaired J-nonempty
export supplies the base, and finite iteration extends the development
across the top vertex. -/
theorem gtCtCextO (Λ R α M K : ℝ) (d : ℝ → ℝ)
    (D : Set (ℝ × ℝ)) (Ω r φ : ℝ × ℝ → ℝ)
    (hΛ : Λ < 0) (hα : 1/2 < α ∧ α < 1) (hR : 0 < R) (hM : 0 ≤ M)
    (hd : YClass.MemY α R d) (hdNorm : YClass.yNorm α R d ≤ M)
    (hdev : IsDevelopment 2 Λ R d D Ω r φ)
    (ho : topVertex R ∉ D) (hfill : puncturedTriangle R ⊆ D)
    (hK : ∀ p ∈ puncturedTriangle R,
      |partialU D φ p|+|partialV D φ p| ≤ K ∧
      K⁻¹ ≤ Ω p ∧ Ω p ≤ K ∧
      K⁻¹ ≤ partialV D r p ∧ partialV D r p ≤ K ∧
      K⁻¹ ≤ -partialU D r p ∧ -partialU D r p ≤ K) :
    ∃ Ω' r' φ' : ℝ × ℝ → ℝ,
      EqOn Ω' Ω D ∧ EqOn r' r D ∧ EqOn φ' φ D ∧
      IsDevelopment 2 Λ R d (domainOfDependence R) Ω' r' φ' ∧
      domainOfDependence R = D ∪ {topVertex R} ∧
      r' (topVertex R) = 0 ∧
      hawkingMass Λ (domainOfDependence R) Ω' r' (topVertex R) = 0 := by
  have hK1 : 1 ≤ K := cextO_sourceOneLeK hdev ho hK
  have hbnd := cextO_sourceLowerBounds hdev ho hK
  have hfill' : centreTriangle 0 (2*R) \ {(2*R,2*R)} ⊆ D := hfill
  obtain ⟨δ,C_T,hδ,hCT,hnearAll⟩ :=
    ctxNear_for_persistence_anyWidth K M (2*R) |Λ| α hK1 hM (by linarith only [hR]) hα
  obtain ⟨s,hs,hfs⟩ := Cxo269.gtCtPersL_jNonempty_qualitative hΛ (by linarith only [hR])
    hdev hfill' hbnd hd hdNorm hα le_rfl
  have hfs' : truncatedTopTwo α s Ω r φ < ⊤ := hfs s ⟨hs.1,le_rfl⟩
  let ε := min (δ/2) (s/6)
  have hε : 0 < ε := by
    dsimp [ε]
    exact lt_min (div_pos hδ (by norm_num)) (div_pos hs.1 (by norm_num))
  have hεδ : ε ≤ δ := by
    have hh := min_le_left (δ/2) (s/6)
    dsimp [ε]
    linarith only [hh,hδ]
  have h3εs : 3*ε ≤ s := by
    have hh := min_le_right (δ/2) (s/6)
    dsimp [ε]
    linarith only [hh,hs.1]
  have hnear := hnearAll ε hε hεδ
  have hrestart := Cxo269.ctxNear_restart_of_jOpen hΛ (by linarith only [hR]) hdev
    hfill' hbnd hd hdNorm hα le_rfl
  let b := (truncatedTopTwo α s Ω r φ).toReal
  have hb : 0 ≤ b := ENNReal.toReal_nonneg
  have hbase : ∀ τ ∈ Ioo 0 (2*R), τ ≤ 3*ε →
      truncatedTopTwo α τ Ω r φ ≤ ENNReal.ofReal b := by
    intro τ hτ hτε
    have hτs : τ ≤ s := hτε.trans h3εs
    have hmono : truncatedTopTwo α τ Ω r φ ≤ truncatedTopTwo α s Ω r φ :=
      gtCtPersL_truncatedTopTwo_mono (α := α) hdev hfill' hτ hs hτs
    exact hmono.trans (le_of_eq (ENNReal.ofReal_toReal hfs'.ne).symm)
  exact Cext206.gtCtCextO_of_base_near_restart K M R α |Λ| ε C_T b hR hM hα hε
    hCT.le hb hnear Λ hΛ d D Ω r φ rfl hd hdNorm hdev ho hfill hK hbase hrestart

end CriticalCollapse.Cxo269
