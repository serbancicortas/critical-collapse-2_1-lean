module

public import CriticalCollapse.Proofs.Ri211.BndPos
public import CriticalCollapse.Proofs.GammaCe.GammaFormula

@[expose] public section

namespace CriticalCollapse.FrontierS5

open Set Geom GammaCe DoubleNull

/-- Graph node SEAM-C3-S1 (RR64B-CLOSE §2.4, identification of the
common development). Positive outgoing derivative on the cone and
the normalized centre imply positive radius everywhere off the
centre of the compact mixed domain. -/
theorem positiveRadiusOfCone {a t X Λ : ℝ} {Ω r φ : ℝ × ℝ → ℝ}
    (hΛ : Λ ≤ 0)
    (hs : IsDoubleNullSolution 2 Λ (kM a t X) Ω r φ)
    (hcentre : ∀ u ∈ Icc a t, r (u,u) = 0 ∧ partialV (kM a t X) r (u,u) = 1/2)
    (hcone : ∀ v ∈ Icc t X, 0 < partialV (kM a t X) r (t,v)) :
    ∀ p ∈ kM a t X, p.1 < p.2 → 0 < r p := by
  let K := kM a t X
  let rv := partialV K r
  have hr₂ : ContDiffOn ℝ 2 r K := hs.2.2.2.1.of_le (by norm_num)
  have hrv := (contDiffOn_partialV (n := 1) hr₂ hs.2.1).continuousOn
  have lowerRadius (p : ℝ × ℝ) (hp : p ∈ K)
      (h : ∀ v ∈ Ioo p.1 p.2, 0 < rv (p.1,v)) :
      0 ≤ r p ∧ (p.1 < p.2 → 0 < r p) := by
    have hseg : ∀ v ∈ Icc p.1 p.2, (p.1,v) ∈ K :=
      fun v hv => ⟨hp.1,hp.2.1,hv.1,hv.2.trans hp.2.2.2⟩
    have hd (v : ℝ) (hv : v ∈ Icc p.1 p.2) :
        HasDerivWithinAt (fun w => r (p.1,w)) (rv (p.1,v)) (Icc p.1 p.2) v :=
      trace_hasDerivWithinAt hseg (hr₂.differentiableOn (by norm_num) _ (hseg v hv))
    have hc := (hcentre p.1 ⟨hp.1,hp.2.1⟩).1
    rcases hp.2.2.1.lt_or_eq with hlt | heq
    · have hmono : StrictMonoOn (fun v => r (p.1,v)) (Icc p.1 p.2) :=
        strictMonoOn_of_deriv_pos (convex_Icc _ _)
          (fun v hv => (hd v hv).continuousWithinAt) (by
            rw [interior_Icc]
            intro v hv
            have hv' := Ioo_subset_Icc_self hv
            have hd' := (hd v hv').hasDerivAt (Icc_mem_nhds hv.1 hv.2)
            rw [hd'.deriv]
            exact h v hv)
      have hpos := hmono (left_mem_Icc.mpr hlt.le) (right_mem_Icc.mpr hlt.le) hlt
      change r (p.1,p.1) < r p at hpos
      rw [hc] at hpos
      exact ⟨hpos.le,fun _ => hpos⟩
    · have hpEq : p = (p.1,p.1) := Prod.ext rfl heq.symm
      have hz : r p = 0 := (congrArg r hpEq).trans hc
      exact ⟨hz.ge, fun hlt => (hlt.ne heq).elim⟩
  have hRV : ∀ p ∈ K, 0 < rv p := by
    intro p hp
    by_contra! hbad
    let bad := K ∩ rv ⁻¹' Iic 0
    have hb : IsCompact bad := (isCompact_kM a t X).of_isClosed_subset
      (hrv.preimage_isClosed_of_isClosed (isClosed_kM a t X) isClosed_Iic) inter_subset_left
    obtain ⟨q,hq,hmin⟩ := hb.exists_isMinOn ⟨p,hp,hbad⟩ continuous_snd.continuousOn
    have hqK : q ∈ K := hq.1
    have hbelow (x : ℝ × ℝ) (hx : x ∈ K) (hlt : x.2 < q.2) : 0 < rv x :=
      lt_of_not_ge (fun hb' => (not_le_of_gt hlt) (hmin (show x ∈ bad from ⟨hx,hb'⟩)))
    have hrNonneg (x : ℝ × ℝ) (hx : x ∈ K) (htop : x.2 ≤ q.2) : 0 ≤ r x :=
      (lowerRadius x hx (fun v hv => hbelow (x.1,v)
        ⟨hx.1,hx.2.1,hv.1.le,hv.2.le.trans hx.2.2.2⟩ (hv.2.trans_le htop))).1
    let w := min t q.2
    have hqw : q.1 ≤ w := le_min hqK.2.1 hqK.2.2.1
    have hseg (u : ℝ) (hu : u ∈ Icc q.1 w) : (u,q.2) ∈ K :=
      ⟨hqK.1.trans hu.1,hu.2.trans (min_le_left _ _),
        hu.2.trans (min_le_right _ _),hqK.2.2.2⟩
    have hseed : 0 < rv (w,q.2) := by
      by_cases hqt : q.2 ≤ t
      · have hwq : w = q.2 := min_eq_right hqt
        change 0 < partialV K r (w,q.2)
        rw [hwq,(hcentre q.2 ⟨hqK.1.trans hqK.2.2.1,hqt⟩).2]
        norm_num
      · rw [show w = t from min_eq_left (le_of_not_ge hqt)]
        exact hcone q.2 ⟨le_of_not_ge hqt,hqK.2.2.2⟩
    have hcmp := Ri211.bndPos_segment hs hΛ hqw hseg
      (fun u hu => hrNonneg _ (hseg u hu) le_rfl)
    exact (not_lt_of_ge (show rv q ≤ 0 from hq.2)) (hseed.trans_le hcmp)
  intro p hp hlt
  exact (lowerRadius p hp (fun v hv => hRV (p.1,v)
    ⟨hp.1,hp.2.1,hv.1.le,hv.2.le.trans hp.2.2.2⟩)).2 hlt

end CriticalCollapse.FrontierS5
