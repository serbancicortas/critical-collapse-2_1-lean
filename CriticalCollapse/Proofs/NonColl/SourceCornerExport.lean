module

public import CriticalCollapse.Proofs.NonColl.SourceMixedCorner
public import CriticalCollapse.Proofs.NonColl.LocalSource

@[expose] public section
namespace CriticalCollapse.NonColl
open Set CentreExt Loc4 Loc4b
open scoped ContDiff

/-- Graph node P:non-collapsing-data-definition#local-existence-near-corner
(arXiv v1 L.2442, BN-07): export the COMPLETE constructed mixed-corner
conclusion in the source chart and logarithmic cone tuple. This removes
the named BN-07 hypothesis used by the earlier collar and maximal-union
assemblies. C2 uniqueness and every prescribed field are retained. -/
theorem nonCollapsingDataDefinition_sourceCornerExport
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
      HasCenterData (Geom.kM (t-δ) t (t+δ)) (phiCenterLog ((1-ε)*c)) W R F ∧
      (∀ v ∈ Icc t (t+δ), (R (t,v),Real.log (W (t,v)),F (t,v)) =
        (r (t,v),Real.log ((w v)^2),(1-ε)*φ (t,v))) ∧
      (∀ W' R' F' : ℝ × ℝ → ℝ,
        IsDoubleNullSolution 2 Λ (Geom.kM (t-δ) t (t+δ)) W' R' F' →
        HasCenterData (Geom.kM (t-δ) t (t+δ)) (phiCenterLog ((1-ε)*c)) W' R' F' →
        (∀ v ∈ Icc t (t+δ), (R' (t,v),Real.log (W' (t,v)),F' (t,v)) =
          (r (t,v),Real.log ((w v)^2),(1-ε)*φ (t,v))) →
        EqOn W' W (Geom.kM (t-δ) t (t+δ)) ∧
        EqOn R' R (Geom.kM (t-δ) t (t+δ)) ∧
        EqOn F' F (Geom.kM (t-δ) t (t+δ))) := by
  obtain ⟨δ,hδ,W,R,F,sol,data,cone,uniq⟩ :=
    nonCollapsingDataDefinition_sourceMixedCorner hat htb hb hΛ hc hε hε2
      hs hcs hw hwp hw0 hODE
  have hdatum : (fun s => (1-ε)*phiCenterLog c s) = phiCenterLog ((1-ε)*c) := by
    funext s
    unfold phiCenterLog
    ring
  refine ⟨δ,hδ,W,R,F,sol,hdatum ▸ data,?_,?_⟩
  · intro v hv
    have H := cone (v-t) ⟨by linarith [hv.1],by linarith [hv.2]⟩
    simp only [add_sub_cancel] at H
    exact Prod.ext H.2.1 (Prod.ext (congrArg Real.log H.1) H.2.2)
  · intro W' R' F' sol' data' cone'
    apply uniq W' R' F' sol' (hdatum.symm ▸ data')
    intro y hy
    have hv : t+y ∈ Icc t (t+δ) := ⟨by linarith [hy.1],by linarith [hy.2]⟩
    have H := cone' (t+y) hv
    have hlog := congrArg (fun z : ℝ × ℝ × ℝ => z.2.1) H
    change Real.log (W' (t,t+y)) = Real.log ((w (t+y))^2) at hlog
    have hp : (t,t+y) ∈ Geom.kM (t-δ) t (t+δ) :=
      ⟨by linarith [hδ.1],le_rfl,hv.1,hv.2⟩
    have hwp' : 0 < (w (t+y))^2 :=
      sq_pos_of_pos (hwp _ ⟨hv.1,by linarith [hv.2,hδ.2.trans (min_le_right _ _)]⟩)
    refine ⟨?_,congrArg Prod.fst H,congrArg (fun z : ℝ × ℝ × ℝ => z.2.2) H⟩
    rw [← Real.exp_log (sol'.2.2.2.2.2.1 _ hp),hlog,Real.exp_log hwp']

end CriticalCollapse.NonColl
