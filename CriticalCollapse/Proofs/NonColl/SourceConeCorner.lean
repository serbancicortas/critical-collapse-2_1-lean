module

public import CriticalCollapse.Proofs.NonColl.SourceCornerExport

@[expose] public section
namespace CriticalCollapse.NonColl
open Set CentreExt Loc4 Loc4b
open scoped ContDiff

/-- Graph nodes P:non-collapsing-data-definition and
P:non-collapsing-data-definition#local-existence-near-corner
(arXiv v1 L.2439--2383): the actual vertex conditions and COMPLETE BN-07
solution/centre/cone/C2-uniqueness conclusion for the full source cone.
Only the source interior prescription is used to construct the corner;
no corner existence, vertex compatibility or shortened predecessor is
an input. The full cone radius regularity compares within-domain jets. -/
theorem nonCollapsingDataDefinition_sourceConeCorner
    {a t b Λ c ε : ℝ} {Ω r φ : ℝ × ℝ → ℝ} {w : ℝ → ℝ}
    (hat : a < t) (htb : t < b) (hb : b < 0) (hΛ : Λ < 0)
    (hc : c ≠ 0) (hε : 0 < ε) (hε2 : ε < 2)
    (hs : ∀ k : ℕ, 2 ≤ k → IsDoubleNullSolution k Λ (centreTriangle a b) Ω r φ)
    (hcs : HasCenterData (centreTriangle a b) (phiCenterLog c) Ω r φ)
    (hw : ContDiffOn ℝ 3 w (Icc t b))
    (hwp : ∀ v ∈ Icc t b, 0 < w v) (hw0 : w t = 1)
    (hODE : ∀ v ∈ Icc t b,
      HasDerivWithinAt (fun s => Real.log ((w s)^2))
        ((derivWithin (derivWithin (fun s => r (t,s)) (Icc t b)) (Icc t b) v +
          r (t,v)*((1-ε)*derivWithin (fun s => φ (t,s)) (Icc t b) v)^2) /
            derivWithin (fun s => r (t,s)) (Icc t b) v) (Icc t b) v)
    {X₂ : ℝ} {XL : ℝ → ℝ × ℝ × ℝ} (hbX : b ≤ X₂)
    (hrXL : ContDiffOn ℝ 4 (fun v => (XL v).1) (Icc t X₂))
    (hInterior : ∀ v ∈ Icc t b, XL v =
      (r (t,v),Real.log ((w v)^2),(1-ε)*φ (t,v))) :
    ((XL t).1 = 0 ∧
      derivWithin (fun v => (XL v).1) (Icc t X₂) t = 1/2 ∧ (XL t).2.1 = 0) ∧
    (∃ δ > 0, ∃ W R F : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 3 Λ (Geom.kM (t-δ) t (t+δ)) W R F ∧
      HasCenterData (Geom.kM (t-δ) t (t+δ)) (phiCenterLog ((1-ε)*c)) W R F ∧
      (∀ v ∈ Icc t (t+δ), (R (t,v),Real.log (W (t,v)),F (t,v)) = XL v) ∧
      (∀ W' R' F' : ℝ × ℝ → ℝ,
        IsDoubleNullSolution 2 Λ (Geom.kM (t-δ) t (t+δ)) W' R' F' →
        HasCenterData (Geom.kM (t-δ) t (t+δ)) (phiCenterLog ((1-ε)*c)) W' R' F' →
        (∀ v ∈ Icc t (t+δ), (R' (t,v),Real.log (W' (t,v)),F' (t,v)) = XL v) →
        EqOn W' W (Geom.kM (t-δ) t (t+δ)) ∧
        EqOn R' R (Geom.kM (t-δ) t (t+δ)) ∧
        EqOn F' F (Geom.kM (t-δ) t (t+δ)))) := by
  obtain ⟨δ,hδ,W,R,F,sol,data,cone,uniq⟩ :=
    nonCollapsingDataDefinition_sourceCornerExport hat htb hb hΛ hc hε hε2
      hs hcs hw hwp hw0 hODE
  have hbnd : t+δ ≤ b := by linarith [hδ.2.trans (min_le_right _ _)]
  have hsource : ∃ δ > 0, ∃ W R F : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 3 Λ (Geom.kM (t-δ) t (t+δ)) W R F ∧
      HasCenterData (Geom.kM (t-δ) t (t+δ)) (phiCenterLog ((1-ε)*c)) W R F ∧
      (∀ v ∈ Icc t (t+δ), (R (t,v),Real.log (W (t,v)),F (t,v)) = XL v) ∧
      (∀ W' R' F' : ℝ × ℝ → ℝ,
        IsDoubleNullSolution 2 Λ (Geom.kM (t-δ) t (t+δ)) W' R' F' →
        HasCenterData (Geom.kM (t-δ) t (t+δ)) (phiCenterLog ((1-ε)*c)) W' R' F' →
        (∀ v ∈ Icc t (t+δ), (R' (t,v),Real.log (W' (t,v)),F' (t,v)) = XL v) →
        EqOn W' W (Geom.kM (t-δ) t (t+δ)) ∧
        EqOn R' R (Geom.kM (t-δ) t (t+δ)) ∧
        EqOn F' F (Geom.kM (t-δ) t (t+δ))) := by
    refine ⟨δ,hδ.1,W,R,F,sol,data,?_,?_⟩
    · intro v hv
      exact (cone v hv).trans (hInterior v ⟨hv.1,hv.2.trans hbnd⟩).symm
    · intro W' R' F' sol' data' cone'
      exact uniq W' R' F' sol' data' (fun v hv =>
        (cone' v hv).trans (hInterior v ⟨hv.1,hv.2.trans hbnd⟩))
  have htB : t ∈ Icc t b := left_mem_Icc.mpr htb.le
  have hpB : (t,t) ∈ centreTriangle a b := ⟨hat.le,le_rfl,htb.le⟩
  have heR : EqOn (fun v => (XL v).1) (fun v => r (t,v)) (Icc t b) :=
    fun v hv => congrArg Prod.fst (hInterior v hv)
  have hline : MapsTo (fun v : ℝ => (t,v)) (Icc t b) (centreTriangle a b) :=
    fun v hv => ⟨hat.le,hv.1,hv.2⟩
  have htrace := nonCollapsingData_affineTraceJets (hs 3 (by norm_num)).2.1
    (uniqueDiffOn_Icc htb) (t,0) (0,1)
    (by simpa [MapsTo] using hline) 1
    ((hs 3 (by norm_num)).2.2.2.1.of_le (by norm_num)) t htB
  have hdR : derivWithin (fun v => (XL v).1) (Icc t X₂) t = 1/2 := by
    rw [← derivWithin_subset (Icc_subset_Icc le_rfl hbX)
      (uniqueDiffOn_Icc htb t htB)
      (hrXL.differentiableOn (by norm_num) t (left_mem_Icc.mpr (htb.le.trans hbX))),
      derivWithin_congr heR (heR htB)]
    have HH : derivWithin (fun v => r (t,v)) (Icc t b) t =
        partialV (centreTriangle a b) r (t,t) := by
      simpa [← partialV_eq_dirD,iteratedDerivWithin_one] using htrace
    exact HH.trans (hcs.2 (t,t) hpB rfl).1
  have vertex : (XL t).1 = 0 ∧
      derivWithin (fun v => (XL v).1) (Icc t X₂) t = 1/2 ∧ (XL t).2.1 = 0 := by
    refine ⟨(heR htB).trans ((hcs.1 (t,t) hpB).2.mpr rfl),hdR,?_⟩
    have H := congrArg (fun z : ℝ × ℝ × ℝ => z.2.1) (hInterior t htB)
    simpa only [hw0,one_pow,Real.log_one] using H
  exact ⟨vertex,hsource⟩

end CriticalCollapse.NonColl
