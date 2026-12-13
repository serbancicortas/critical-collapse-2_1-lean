module

public import CriticalCollapse.Proofs.NonColl.SourceMixedCorner
public import CriticalCollapse.Proofs.NonColl.CornerLimits
public import CriticalCollapse.Proofs.NonColl.CornerIncompatibility
public import CriticalCollapse.Proofs.NonColl.CornerCollar

@[expose] public section

namespace CriticalCollapse.NonColl

open Set Filter CentreExt Loc4 Loc4b Gcc258 LocRi191
open scoped Topology ContDiff

/-- Graph node P:non-collapsing-data-definition#jet-compatibility
(arXiv v1 L.2439--2382 and footnote): the actual Definition 6.1 cone
prescription and logarithmic centre datum have all the stated matching
mixed corner limits, and fail C4 compatibility. The classical mixed
solution is constructed from the source data by the landed BN-07 theorem;
neither existence nor any transverse compatibility is a premise.
The physical lapse is the square root of the frozen squared lapse.
Every derivative and limit uses its indicated closed source domain. -/
theorem nonCollapsingDataDefinition_jetCompatibility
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
            derivWithin (fun s => r (t,s)) (Icc t b) v) (Icc t b) v) :
    ∃ δ ∈ Ioc (0:ℝ) (min (t-a) (b-t)), ∃ W R F : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 3 Λ (Geom.kM (t-δ) t (t+δ)) W R F ∧
      HasCenterData (Geom.kM (t-δ) t (t+δ))
        (fun s => (1-ε)*phiCenterLog c s) W R F ∧
      (∀ v ∈ Icc t (t+δ), W (t,v) = (w v)^2 ∧
        R (t,v) = r (t,v) ∧ F (t,v) = (1-ε)*φ (t,v)) ∧
      (∀ i j, i+j ≤ 3 →
        Tendsto (fun v => ((partialU (Geom.kM (t-δ) t (t+δ)))^[i]
          ((partialV (Geom.kM (t-δ) t (t+δ)))^[j] F)) (t,v))
          (𝓝[Icc t (t+δ)] t)
          (𝓝 (((partialU (Geom.kM (t-δ) t (t+δ)))^[i]
            ((partialV (Geom.kM (t-δ) t (t+δ)))^[j] F)) (t,t))) ∧
        Tendsto (fun u => ((partialU (Geom.kM (t-δ) t (t+δ)))^[i]
          ((partialV (Geom.kM (t-δ) t (t+δ)))^[j] F)) (u,u))
          (𝓝[Icc (t-δ) t] t)
          (𝓝 (((partialU (Geom.kM (t-δ) t (t+δ)))^[i]
            ((partialV (Geom.kM (t-δ) t (t+δ)))^[j] F)) (t,t)))) ∧
      (∀ i j, i+j ≤ 3 →
        Tendsto (fun v => ((partialU (Geom.kM (t-δ) t (t+δ)))^[i]
          ((partialV (Geom.kM (t-δ) t (t+δ)))^[j] (fun p => Real.sqrt (W p)))) (t,v))
          (𝓝[Icc t (t+δ)] t)
          (𝓝 (((partialU (Geom.kM (t-δ) t (t+δ)))^[i]
            ((partialV (Geom.kM (t-δ) t (t+δ)))^[j] (fun p => Real.sqrt (W p)))) (t,t))) ∧
        Tendsto (fun u => ((partialU (Geom.kM (t-δ) t (t+δ)))^[i]
          ((partialV (Geom.kM (t-δ) t (t+δ)))^[j] (fun p => Real.sqrt (W p)))) (u,u))
          (𝓝[Icc (t-δ) t] t)
          (𝓝 (((partialU (Geom.kM (t-δ) t (t+δ)))^[i]
            ((partialV (Geom.kM (t-δ) t (t+δ)))^[j] (fun p => Real.sqrt (W p)))) (t,t)))) ∧
      (∀ i j, i+j ≤ 4 →
        Tendsto (fun v => ((partialU (Geom.kM (t-δ) t (t+δ)))^[i]
          ((partialV (Geom.kM (t-δ) t (t+δ)))^[j] R)) (t,v))
          (𝓝[Icc t (t+δ)] t)
          (𝓝 (((partialU (Geom.kM (t-δ) t (t+δ)))^[i]
            ((partialV (Geom.kM (t-δ) t (t+δ)))^[j] R)) (t,t))) ∧
        Tendsto (fun u => ((partialU (Geom.kM (t-δ) t (t+δ)))^[i]
          ((partialV (Geom.kM (t-δ) t (t+δ)))^[j] R)) (u,u))
          (𝓝[Icc (t-δ) t] t)
          (𝓝 (((partialU (Geom.kM (t-δ) t (t+δ)))^[i]
            ((partialV (Geom.kM (t-δ) t (t+δ)))^[j] R)) (t,t)))) ∧
      (∀ η ∈ Ioc (0:ℝ) δ, ¬ ∃ W' R' F' : ℝ × ℝ → ℝ,
        IsDoubleNullSolution 4 Λ (Geom.kM (t-η) t (t+η)) W' R' F' ∧
        HasCenterData (Geom.kM (t-η) t (t+η))
          (fun s => (1-ε)*phiCenterLog c s) W' R' F' ∧
        (∀ v ∈ Icc t (t+η), R' (t,v) = r (t,v))) := by
  obtain ⟨d,hd,W,R,F,sol,data,cone,_⟩ :=
    nonCollapsingDataDefinition_sourceMixedCorner hat htb hb hΛ hc hε hε2
      hs hcs hw hwp hw0 hODE
  obtain ⟨e,he,bad⟩ := nonCollapsingDataDefinition_noC4Corner
    hat htb hb hΛ hc hε hε2 hs hcs
  let δ := min d e
  have hδ : 0 < δ := lt_min hd.1 he.1
  have hδd : δ ≤ d := min_le_left _ _
  have hδe : δ ≤ e := min_le_right _ _
  have hQ : UniqueDiffOn ℝ (Geom.kM (t-δ) t (t+δ)) :=
    gtContU_uniqueDiff_kM (by linarith) (by linarith)
  have hsub : Geom.kM (t-δ) t (t+δ) ⊆ Geom.kM (t-d) t (t+d) := by
    intro p hp
    exact ⟨by linarith [hp.1],hp.2.1,hp.2.2.1,by linarith [hp.2.2.2]⟩
  have sol' := Model2.isDoubleNullSolution_mono sol hsub hQ
  have data' := nonCollapsingData_centerRestrict sol data hsub hQ
  have limits := nonCollapsingDataDefinition_actualCornerLimits sol'
    (by linarith : t-δ ≤ t) (by linarith : t ≤ t+δ)
    (fun u hu => ⟨hu.1,hu.2,le_rfl,by linarith [hu.2]⟩)
    (fun v hv => ⟨by linarith,le_rfl,hv.1,hv.2⟩)
  refine ⟨δ,⟨hδ,hδd.trans hd.2⟩,W,R,F,sol',data',?_,
    limits.1,limits.2.1,limits.2.2,?_⟩
  · intro v hv
    have H := cone (v-t) ⟨by linarith [hv.1],by linarith [hv.2]⟩
    simpa only [add_sub_cancel] using H
  · intro η hη
    exact bad η ⟨hη.1,hη.2.trans hδe⟩

end CriticalCollapse.NonColl
