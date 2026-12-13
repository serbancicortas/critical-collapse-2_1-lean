module

public import CriticalCollapse.Proofs.Upg277.BoundedGeometry
public import CriticalCollapse.Proofs.Upg277.FarLowEdges
public import CriticalCollapse.Proofs.Upg277.FarLowJetCore
public import CriticalCollapse.Proofs.CextO2.CentreTrace

@[expose] public section
namespace CriticalCollapse.Upg277
open Set CentreExt CextO2 CextO3 BdBondi CtxHol GtCt14
open scoped ENNReal

/-- Graph node C3-UPG(iv), actual low-only far constants
(619–622): on every scheduled actual rectangle,
source K, the original Y cap and the uniform old T2 cap produce the
C3-radius/C2-scalar/C2-log-lapse and C2-lapse jet caps required by the
affine far estimate. Constants are fixed before fields and restart time. -/
theorem c3Upg_far_low_jets_boundedScale (K M s L α eta C : ℝ)
    (hK : 1 ≤ K) (hM : 0 ≤ M) (hs : 0 < s) (hL0 : 0 ≤ L) (hα : 1/2 < α ∧ α < 1)
    (hη : 0 < eta) (hC : 0 ≤ C) :
    ∃ B J : ℝ, 0 ≤ B ∧ 0 ≤ J ∧
    ∀ (a : ℝ), 0 < a → a ≤ s →
    ∀ (Λ R τ l0 : ℝ) (d : ℝ → ℝ) (D : Set (ℝ × ℝ)) (Ω r φ : ℝ × ℝ → ℝ),
      |Λ| = L → eta ≤ τ → τ < a → eta=l0/4 → a ≤ 2*R →
      IsDevelopment 2 Λ R d D Ω r φ → YClass.MemY α R d → YClass.yNorm α R d ≤ M →
      centreTriangle 0 a ⊆ D → LowerBounds K (lowerRegion a D) D Ω r φ →
      truncatedTopTwo α τ Ω r φ ≤ ENNReal.ofReal C →
      let Q := c3RestartFar a τ eta l0
      |Λ| ≤ B ∧ JetDist 2 Q Ω (fun _ => 0) J ∧ JetDist 3 Q r (fun _ => 0) B ∧
      JetDist 2 Q φ (fun _ => 0) B ∧ JetDist 2 Q (fun p => Real.log (Ω p)) (fun _ => 0) B := by
  let k := holBaseSize K s L
  let S := 3*C+M/4+(K^2+s*K*M/2)
  have hK0 : 0 < K := zero_lt_one.trans_le hK
  have hk : 0 ≤ k := by unfold k holBaseSize; positivity
  have hS : 0 ≤ S := by dsimp [S]; positivity
  have hV : 0 ≤ M+s*K := by positivity
  obtain ⟨B,J,hB,hJ,hall⟩ := c3Upg_low_jets_of_base ((eta/4)/K) k (s+1) S (M+s*K)
    (by positivity) hk (by linarith) hS hV
  refine ⟨B,J,hB,hJ,?_⟩
  intro a ha has Λ R τ l0 d D Ω r φ hL hητ hτa hstep haR hdev hd hNorm hD hb hTop
  dsimp only
  let uB := τ-eta+eta/4
  let vB := τ-eta/2
  let vT := min a (τ-eta+2*l0)
  let Q := c3RestartFar a τ eta l0
  have hu : 0 < uB := by dsimp [uB]; linarith
  have hv : vB < vT := by dsimp [vB,vT]; apply lt_min <;> linarith
  have hul : uB-0 ≤ a+1 := by dsimp [uB]; linarith
  have hvl : vT-vB ≤ a+1 := by dsimp [vT,vB]; linarith [min_le_left a (τ-eta+2*l0)]
  have hQ : UniqueDiffOn ℝ Q := (uniqueDiffOn_Icc hu).prod (uniqueDiffOn_Icc hv)
  have hQD : Q ⊆ lowerRegion a D := by
    intro p hp
    exact ⟨hp.1.1,by linarith [c3RestartFar_separation hp],hp.2.2.trans (min_le_left _ _),
      c3RestartFar_subset_development hD hη.le hp⟩
  have hs := Model2.isDoubleNullSolution_mono hdev.2.2.2.2.2.1
    (fun p hp => (hQD hp).2.2.2) hQ
  have hbase := ctxPersStep0_holBaseBounds hdev hb hQD hQ (fun _ hp => c3RestartFar_separation hp)
  rw [hL] at hbase
  have hedges := c3Upg_far_low_edges_le hdev hD hb hd hNorm hα hM hC hη hητ hτa hstep haR hTop
  have hkm := c3Upg_holBaseSize_mono hK0.le hL0 ha.le has
  have hbase' := c3Upg_baseBounds_mono hbase hkm
  have hedges' : edgeTwoSup 0 uB vB vT Ω r φ ≤ ENNReal.ofReal S := by
    apply hedges.trans (ENNReal.ofReal_le_ofReal ?_)
    dsimp [S]
    gcongr
  have hval : ∀ p ∈ Q, |φ p| ≤ M+s*K := by
    intro p hp
    apply (ctxPers_scalar_value_bound hdev hb hd hNorm (hQD hp)).trans
    gcongr
  exact hall Λ 0 uB vB vT hu hv (hul.trans (by linarith)) (hvl.trans (by linarith))
    Ω r φ hs hbase' hedges' hval

end CriticalCollapse.Upg277
