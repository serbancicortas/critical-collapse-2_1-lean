module

public import CriticalCollapse.Proofs.RiEps.CentreGeometry
public import CriticalCollapse.Proofs.RiEps.ScalarPureThirdWeights
public import CriticalCollapse.Proofs.RiEps.LapsePureThirdWeights

@[expose] public section
namespace CriticalCollapse.RiEps
open Set DoubleNull

/-- Graph node RIE-HU ( §2): every point
strictly between the centre and the upper graph lies in a closed
rectangle contained in the original graph strip. Its horizontal
interval is nondegenerate even at the initial and final u endpoints;
the outgoing coordinate lies in the interior of the vertical interval. -/
theorem graphStrip_closed_rectangle {a b u t : ℝ} {h : ℝ → ℝ}
    (hab : a < b) (hh : Continuous h) (hu : u ∈ Icc a b)
    (hut : u < t) (hth : t < h u) :
    ∃ I J : Set ℝ, I.OrdConnected ∧ J.OrdConnected ∧ I.Nontrivial ∧
      u ∈ I ∧ t ∈ interior J ∧
      I ×ˢ J ⊆ {p : ℝ × ℝ | a ≤ p.1 ∧ p.1 ≤ b ∧ p.1 ≤ p.2 ∧ p.2 ≤ h p.1} ∧
      ∀ p ∈ I ×ˢ J, p.1 < p.2 := by
  let S : Set (ℝ × ℝ) := {p | p.1 < p.2 ∧ p.2 < h p.1}
  have hopen : IsOpen S := (isOpen_lt continuous_fst continuous_snd).inter
    (isOpen_lt continuous_snd (hh.comp continuous_fst))
  have hpoint : (u,t) ∈ S := ⟨hut,hth⟩
  obtain ⟨delta,hd,hball⟩ := Metric.mem_nhds_iff.mp (hopen.mem_nhds hpoint)
  let e := delta/4
  have he : 0 < e := div_pos hd (by norm_num)
  have hed : e < delta := by dsimp [e]; linarith only [hd]
  let l := max a (u-e)
  let r := min b (u+e)
  have hlr : l < r := lt_min
    (max_lt hab (by linarith only [hu.2,he]))
    (max_lt (by linarith only [hu.1,he]) (by linarith only [he]))
  have hul : l ≤ u := max_le hu.1 (by linarith only [he])
  have hur : u ≤ r := le_min hu.2 (by linarith only [he])
  have hST : ∀ p ∈ Icc l r ×ˢ Icc (t-e) (t+e), p ∈ S := by
    rintro ⟨s,z⟩ ⟨hs,hz⟩
    apply hball
    rw [Metric.mem_ball,Prod.dist_eq,Real.dist_eq,Real.dist_eq]
    apply max_lt
    · apply (abs_le.mpr (show -e ≤ s-u ∧ s-u ≤ e from ⟨?_,?_⟩)).trans_lt hed
      · have H := (le_max_right a (u-e)).trans hs.1
        linarith only [H]
      · have H := hs.2.trans (min_le_right b (u+e))
        linarith only [H]
    · exact (abs_le.mpr (show -e ≤ z-t ∧ z-t ≤ e from
        ⟨by linarith only [hz.1],by linarith only [hz.2]⟩)).trans_lt hed
  refine ⟨Icc l r,Icc (t-e) (t+e),ordConnected_Icc,ordConnected_Icc,
    ⟨l,left_mem_Icc.mpr hlr.le,r,right_mem_Icc.mpr hlr.le,hlr.ne⟩,
    ⟨hul,hur⟩,?_,?_,?_⟩
  · rw [interior_Icc]
    exact ⟨by linarith only [he],by linarith only [he]⟩
  · intro p hp
    exact ⟨(le_max_left a (u-e)).trans hp.1.1,
      hp.1.2.trans (min_le_left b (u+e)),(hST p hp).1.le,(hST p hp).2.le⟩
  · intro p hp
    exact (hST p hp).1

/-- Graph node RIE-HU (RIEOPEN-CLOSE §§3.7–3.8): all points of
an outgoing segment except its two endpoints have closed rectangles
in the epsilon domain, including when u is an endpoint of its interval.
Centre data imply the radius is nonzero throughout each rectangle. -/
theorem epsilonRegion_transport_rectangles
    {uIn uE c Lambda eps : ℝ} (hu : uIn < uE)
    {r O phi : ℝ × ℝ → ℝ} {phiG : ℝ → ℝ}
    (hd : HasCenterData (NCData.regionIEps uIn uE c Lambda eps) phiG O r phi)
    {u v : ℝ} (hp : (u,v) ∈ NCData.regionIEps uIn uE c Lambda eps) :
    ∀ t ∈ Ioo u v, ∃ I J : Set ℝ,
      I.OrdConnected ∧ J.OrdConnected ∧ I.Nontrivial ∧
      u ∈ I ∧ t ∈ interior J ∧ I ×ˢ J ⊆ NCData.regionIEps uIn uE c Lambda eps ∧
      ∀ q ∈ I ×ˢ J, r q ≠ 0 := by
  have hq : 0 ≤ 1+NCData.alphaEps c eps/(NCData.cEps c eps)^2 := by
    unfold NCData.alphaEps
    positivity
  have hcurve : Continuous (NCData.vCurveEps c Lambda eps) := by
    unfold NCData.vCurveEps
    exact continuous_const.mul (continuous_abs.rpow_const (fun _ => Or.inr hq))
  intro t ht
  obtain ⟨I,J,hI,hJ,hIn,huI,htJ,hsub,hsep⟩ :=
    graphStrip_closed_rectangle hu hcurve ⟨hp.1,hp.2.1⟩ ht.1 (ht.2.trans_le hp.2.2.2)
  refine ⟨I,J,hI,hJ,hIn,huI,htJ,hsub,?_⟩
  intro q hq hr
  have hc : q.1 = q.2 := (hd.1 q (hsub hq)).2.mp hr
  exact (hsep q hq).ne hc

end CriticalCollapse.RiEps
