module

public import CriticalCollapse.Proofs.NonColl.SourceMixedCorner
public import CriticalCollapse.Proofs.Eps290.ExteriorLapse

@[expose] public section

namespace CriticalCollapse.NonColl

open Set CentreExt Loc4b
open scoped ContDiff

/-- Graph node P:non-collapsing-data-definition#jet-compatibility
(Definition 6.1, arXiv v1 L.2370--2317; BN-06): the smooth normalized
background constructs the positive physical cone lapse on a closed
vertex segment. Its defining Ray equation, normalization and complete
uniqueness are conclusions, rather than compatibility premises.
All tangential derivatives are taken within the source interval. -/
theorem nonCollapsingDataDefinition_sourceLapse
    {a t b Λ ε : ℝ} {Ω r φ : ℝ × ℝ → ℝ} {f : ℝ → ℝ}
    (hat : a < t) (htb : t < b) (hΛ : Λ < 0)
    (hs : ∀ k : ℕ, 2 ≤ k → IsDoubleNullSolution k Λ (centreTriangle a b) Ω r φ)
    (hcs : HasCenterData (centreTriangle a b) f Ω r φ) :
    ∃ w : ℝ → ℝ, ContDiffOn ℝ 3 w (Icc t b) ∧
      (∀ v ∈ Icc t b, 0 < w v) ∧ w t = 1 ∧
      (∀ v ∈ Icc t b,
        HasDerivWithinAt (fun s => Real.log ((w s)^2))
          ((derivWithin (derivWithin (fun s => r (t,s)) (Icc t b)) (Icc t b) v +
            r (t,v)*((1-ε)*derivWithin (fun s => φ (t,s)) (Icc t b) v)^2) /
              derivWithin (fun s => r (t,s)) (Icc t b) v) (Icc t b) v) ∧
      (∀ other : ℝ → ℝ, (∀ v ∈ Icc t b, 0 < other v) → other t = 1 →
        (∀ v ∈ Icc t b,
          HasDerivWithinAt (fun s => Real.log ((other s)^2))
            ((derivWithin (derivWithin (fun s => r (t,s)) (Icc t b)) (Icc t b) v +
              r (t,v)*((1-ε)*derivWithin (fun s => φ (t,s)) (Icc t b) v)^2) /
                derivWithin (fun s => r (t,s)) (Icc t b) v) (Icc t b) v) →
        EqOn other w (Icc t b)) := by
  have hm : MapsTo (fun v : ℝ => (t,v)) (Icc t b) (centreTriangle a b) :=
    fun v hv => ⟨hat.le,hv.1,hv.2⟩
  have hline : ContDiffOn ℝ ∞ (fun v : ℝ => (t,v)) (Icc t b) :=
    contDiffOn_const.prodMk contDiffOn_id
  obtain ⟨hr,_,hφ⟩ := nonCollapsingData_smoothFields hs
  have hrC : ContDiffOn ℝ 4 (fun v => r (t,v)) (Icc t b) :=
    (hr.comp hline hm).of_le (by simp)
  have hφC : ContDiffOn ℝ 3 (fun v => φ (t,v)) (Icc t b) :=
    (hφ.comp hline hm).of_le (by simp)
  have bg := hs 3 (by norm_num)
  have lower := LocPos.locexPos (bg.2.2.2.1.of_le (by norm_num)) hΛ.le
    bg.2.2.1.continuousOn (fun p hp => (bg.2.2.2.2.2.1 p hp).le)
    (fun p hp => (bg.2.2.2.2.2.2 p hp).2.1)
    (fun v hv => (hcs.1 (v,v) ⟨hv.1,le_rfl,hv.2⟩).2.mpr rfl)
    (fun v hv => (hcs.2 (v,v) ⟨hv.1,le_rfl,hv.2⟩ rfl).1)
  have hrv : ∀ v ∈ Icc t b, 0 < derivWithin (fun s => r (t,s)) (Icc t b) v := by
    intro v hv
    have H := nonCollapsingData_affineTraceJets bg.2.1 (uniqueDiffOn_Icc htb)
      (t,0) (0,1) (by simpa [MapsTo] using hm) 1
      (bg.2.2.2.1.of_le (by norm_num)) v hv
    have HH : derivWithin (fun s => r (t,s)) (Icc t b) v =
        partialV (centreTriangle a b) r (t,v) := by
      simpa [← partialV_eq_dirD,iteratedDerivWithin_one] using H
    rw [HH]
    linarith [(lower (t,v) (hm hv)).2.2.1]
  obtain ⟨w,hw,hwp,hw0,hODE,huniq⟩ := Eps290.lapseOdeExterior_positiveLapse
    htb (by norm_num : (0:ℝ)<1)
    (Eps290.exteriorLapseCoefficient_regular htb ε hrC hφC hrv)
  have hw1 : w t = 1 := by
    have hp := hwp t (left_mem_Icc.mpr htb.le)
    nlinarith
  refine ⟨w,hw,hwp,hw1,hODE,?_⟩
  intro other hp ho hd
  exact huniq other hp (by rw [ho]; norm_num) hd

end CriticalCollapse.NonColl
