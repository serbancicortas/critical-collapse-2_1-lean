module

public import CriticalCollapse.Proofs.CondP_main_noncollapsing_proposition.LowerSeamMargin
public import CriticalCollapse.Proofs.CondP_main_noncollapsing_proposition.LowerChart
public import CriticalCollapse.Proofs.EpsChainB.FirstStripContinuationBoundary

@[expose] public section

namespace CriticalCollapse.Cond

open Set B0 DoubleNull Elem NCData Rrx294 Geom

/-- Geometry and nondegeneracy of the joint lower carrier at the uniform
cutoffs used for the first-strip estimates (Proposition 6.2, L.2493–2495). -/
theorem mainNoncollapsing_lowerCut {n : ℕ} (hn : 4 ≤ n) {Λ : ℝ} (hΛ : Λ < 0) :
    ∃ U > 0, ∀ a ∈ Ico (-U) 0, ∀ ε ∈ Ioo (0:ℝ) (1/16),
      let c := b0c n
      let t := uEpsVal ε
      let v := vCurve ((1-ε)*c) Λ t
      a < t → t < v ∧ v < 0 ∧
        regionIEpsSet c Λ a ε ∪ regionIIEpsS1Set c Λ a ε = kM a t v := by
  obtain ⟨U,hU,geometry⟩ := EpsChainB.firstStrip_continuationBoundary hΛ
  refine ⟨U,hU,?_⟩
  intro a ha ε hε c t v hat
  have ht : t < 0 := uEps_neg hε.1
  obtain ⟨hcl,hch⟩ := (b0Par_c_sq_mem n hn).1
  have hd : 3/4 ≤ (cEps c ε)^2 := by
    change 3/4 ≤ ((1-ε)*c)^2
    rw [mul_pow]
    exact (by norm_num : (3/4:ℝ) ≤ (15/16:ℝ)^2*(7/8)).trans
      (mul_le_mul (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 15/16) (by linarith [hε.2]) 2)
        hcl (by norm_num) (sq_nonneg _))
  have hdn : cEps c ε ≠ 0 := sq_pos_iff.mp ((by norm_num : (0:ℝ) < 3/4).trans_le hd)
  have hCurve := Eps290.vCurveEps_eq_vCurve c Λ ε
  have hEnd : vCurveEps c Λ ε t = v := congrFun hCurve t
  have hv : v < 0 := hEnd ▸ vCurveEps_neg c Λ ε t hΛ hdn ht
  have hAbove := (geometry c ε hε.1 hd a ha hat).2
  have hStr (p : ℝ × ℝ) (hp : p ∈ regionIIEpsS1Set c Λ a ε) : p.1 < p.2 := by
    apply hAbove p
    exact ⟨⟨hp.1,hp.2.1,by rw [hCurve]; exact hp.2.2.1,hp.2.2.2.trans hv.le⟩, by change p.2 ≤ vCurveEps c Λ ε t; rw [hEnd]; exact hp.2.2.2⟩
  refine ⟨hStr (t,v) ⟨hat.le,le_rfl,le_rfl,le_rfl⟩,hv,?_⟩
  ext p
  constructor
  · rintro (hp | hp)
    · have hm := (RrChainC.rr64bW_curveStrictMono hΛ hdn).monotoneOn
        (hp.2.1.trans ht.le) ht.le hp.2.1
      rw [hCurve] at hm
      exact ⟨hp.1,hp.2.1,hp.2.2.1,hp.2.2.2.trans hm⟩
    · exact ⟨hp.1,hp.2.1,(hStr p hp).le,hp.2.2.2⟩
  · intro hp
    rcases le_total p.2 (vCurve ((1-ε)*c) Λ p.1) with h|h
    · exact Or.inl ⟨hp.1,hp.2.1,hp.2.2.1,h⟩
    · exact Or.inr ⟨hp.1,hp.2.1,h,hp.2.2.2⟩

/-- With the normalized centre, strict outgoing slope and chart agreement of
M1, the only incoming radius to test for the lower M4 clause is its last one. -/
theorem mainNoncollapsing_lowerCutPartners {n : ℕ} (hn : 1 ≤ n)
    {a t v V₀ Λ : ℝ} (hat : a < t) (htv : t < v) (hv : v < 0) (hV : 0 ≤ V₀)
    {Ωb rb φb Ω R Φ r : ℝ × ℝ → ℝ} {f : ℝ → ℝ}
    (hs : IsDoubleNullSolution 3 Λ (b0P n a V₀) Ωb rb φb)
    (hslope : ∀ p ∈ b0P n a V₀, 0 < partialV (b0P n a V₀) rb p)
    (hPaper : EqOn (rb ∘ toUV n) r (b0D a)) (h0 : r (a,a) = 0)
    (hSol : IsDoubleNullSolution 3 Λ (kM a t v) Ω R Φ)
    (hCentre : HasCenterData (kM a t v) f Ω R Φ)
    (hSlope : ∀ p ∈ kM a t v, 0 < partialV (kM a t v) R p) :
    (∀ w, (a,w) ∈ kM a t v → ∃ w', (a,w') ∈ b0D a ∧ R (a,w) = r (a,w')) ↔
      R (a,v) < rb (a,0) := by
  have hMap : MapsTo (fun w : ℝ => (a,w)) (Icc a v) (kM a t v) :=
    fun _ hw => ⟨le_rfl,hat.le,hw.1,hw.2⟩
  have hAt := hMap (left_mem_Icc.mpr (hat.trans htv).le)
  have hR0 := (hCentre.1 _ hAt).2.mpr rfl
  have hDer (w : ℝ) (hw : w ∈ Icc a v) :=
    Bnc181.hasDerivWithinAt_slice_v (hSol.2.2.2.1.differentiableOn (by norm_num) _ (hMap hw)) hMap
  have hMono : StrictMonoOn (fun w => R (a,w)) (Icc a v) :=
    strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc _ _)
      (fun w hw => (hDer w hw).continuousWithinAt)
      (fun w hw => (hDer w (interior_subset hw)).mono interior_subset)
      (fun w hw => hSlope _ (hMap (interior_subset hw)))
  rw [← mainNoncollapsing_incomingPaperPartners_iff hn (hat.trans (htv.trans hv))
    (hat.trans htv).le hV hs hslope hPaper h0 hR0 hMono.monotoneOn]
  exact ⟨fun h w hw => h w (hMap hw), fun h w hw => h w hw.2.2⟩

end CriticalCollapse.Cond
