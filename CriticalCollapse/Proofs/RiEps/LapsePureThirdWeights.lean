module

public import CriticalCollapse.Proofs.RiEps.LapsePureThird

@[expose] public section
namespace CriticalCollapse.RiEps
open Set DoubleNull

/-- Graph node RIE-HU (RIEOPEN-CLOSE §3.8, U8): the four terms
in the third-u lapse transport source have weight U^-4 X squared,
with W the square-root X scale. -/
theorem lapse_pureThird_source_bound
    {B U W pu pv puu puv puuu puuv lam Ouu : ℝ}
    (hB : 0 ≤ B) (hU : 0 < U) (hU1 : U ≤ 1) (hW : 1 ≤ W)
    (hpu : |pu| ≤ B/U) (hpv : |pv| ≤ B/U*W)
    (hpuu : |puu| ≤ B/U^2*W) (hpuv : |puv| ≤ B/U^2*W)
    (hpuuu : |puuu| ≤ B/U^3*W^3) (hpuuv : |puuv| ≤ B/U^3*W^3)
    (hlam : |lam| ≤ B) (hOuu : |Ouu| ≤ B/U^2*W^4) :
    |-puuu*pv-2*puu*puv-pu*puuv+lam*Ouu| ≤ 5*B^2/U^4*W^4 := by
  have hW0 : 0 ≤ W := le_trans (by norm_num) hW
  have hW2 : W^2 ≤ W^4 := by
    nlinarith only [mul_nonneg (sq_nonneg W) (sub_nonneg.mpr (show 1 ≤ W^2 from one_le_pow₀ hW))]
  have hW3 : W^3 ≤ W^4 := by
    nlinarith only [mul_nonneg (pow_nonneg hW0 3) (sub_nonneg.mpr hW)]
  have hU2 : U^2 ≤ 1 := by nlinarith only [mul_nonneg (sub_nonneg.mpr hU1) (by positivity : 0 ≤ 1+U)]
  have hscale : 1/U^2 ≤ 1/U^4 := by
    apply (div_le_div_iff₀ (pow_pos hU 2) (pow_pos hU 4)).2
    nlinarith only [mul_le_mul_of_nonneg_left hU2 (sq_nonneg U)]
  calc
    _ ≤ |puuu| *|pv|+2*|puu| *|puv|+|pu| *|puuv|+|lam| *|Ouu| := by
      have h1 := abs_sub (-puuu*pv) (2*puu*puv)
      have h2 := abs_sub (-puuu*pv-2*puu*puv) (pu*puuv)
      have h3 := abs_add_le (-puuu*pv-2*puu*puv-pu*puuv) (lam*Ouu)
      simp only [abs_mul,abs_neg,show |(2:ℝ)| = 2 by norm_num] at h1 h2 h3
      linarith only [h1,h2,h3]
    _ ≤ (B/U^3*W^3)*(B/U*W)+2*(B/U^2*W)*(B/U^2*W)+
        (B/U)*(B/U^3*W^3)+B*(B/U^2*W^4) := by gcongr
    _ = B^2/U^4*W^4+2*B^2/U^4*W^2+B^2/U^4*W^3+B^2*W^4*(1/U^2) := by ring
    _ ≤ B^2/U^4*W^4+2*B^2/U^4*W^4+B^2/U^4*W^4+B^2*W^4*(1/U^4) := by gcongr
    _ = _ := by ring

/-- Graph node RIE-HU (RIEOPEN-CLOSE §3.8, U8): integrating the
actual third-u lapse source from its centre jet gives U^-3 X, with
C(B) fixed before fields and cones. Finite C3 supplies the outgoing
highest-jet derivative on closed-side rectangles; no fourth-order
lapse or scalar regularity is assumed. -/
theorem lapse_thirdU_weighted (B : ℝ) (hB : 0 ≤ B) :
    ∃ C > 0, ∀ {D : Set (ℝ × ℝ)} {O r phi : ℝ × ℝ → ℝ} {Lambda : ℝ},
      IsDoubleNullSolution 3 Lambda D O r phi → D ⊆ closure (interior D) →
      |Lambda/2| ≤ B → ∀ {u v : ℝ}, u ≤ v → v < 0 → -u ≤ 1 →
      (∀ t ∈ Icc u v, (u,t) ∈ D) →
      (∀ t ∈ Ioo u v, ∃ I J : Set ℝ,
        I.OrdConnected ∧ J.OrdConnected ∧ I.Nontrivial ∧
        u ∈ I ∧ t ∈ interior J ∧ I ×ˢ J ⊆ D) →
      let U := -u
      let L := fun q => Real.log (O q)
      |partialU D (partialU D (partialU D L)) (u,u)| ≤ B/U^3 →
      (∀ t ∈ Icc u v,
        let X := U/(-t)
        |partialU D phi (u,t)| ≤ B/U ∧
        |partialV D phi (u,t)| ≤ B/U*X^(1/2 : ℝ) ∧
        |partialU D (partialU D phi) (u,t)| ≤ B/U^2*X^(1/2 : ℝ) ∧
        |partialU D (partialV D phi) (u,t)| ≤ B/U^2*X^(1/2 : ℝ) ∧
        |partialU D (partialU D (partialU D phi)) (u,t)| ≤ B/U^3*X^(3/2 : ℝ) ∧
        |partialU D (partialU D (partialV D phi)) (u,t)| ≤ B/U^3*X^(3/2 : ℝ) ∧
        |partialU D (partialU D O) (u,t)| ≤ B/U^2*X^2) →
      |partialU D (partialU D (partialU D L)) (u,v)| ≤ C/U^3*(U/(-v)) := by
  let K := 5*B^2
  let C := 1+B+K
  have hK : 0 ≤ K := by dsimp [K]; positivity
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  intro D O r phi Lambda hs hclosure hlam u v huv hv hU1 hsegment hrect U L hcentre hrows
  have hU : 0 < U := neg_pos.mpr (huv.trans_lt hv)
  have hV : 0 < -v := neg_pos.mpr hv
  let Y := partialU D (partialU D (partialU D L))
  let F := fun q => -partialU D (partialU D (partialU D phi)) q*partialV D phi q-
    2*partialU D (partialU D phi) q*partialU D (partialV D phi) q-
    partialU D phi q*partialU D (partialU D (partialV D phi)) q+
    (Lambda/2)*partialU D (partialU D O) q
  have hL : ContDiffOn ℝ 3 L D := hs.2.2.1.log (fun q hq => (hs.2.2.2.2.2.1 q hq).ne')
  have hY : ContinuousOn Y D := (contDiffOn_partialU (n := 0)
    (contDiffOn_partialU (n := 1) (contDiffOn_partialU (n := 2) hL hs.2.1) hs.2.1) hs.2.1).continuousOn
  have hsource (t : ℝ) (ht : t ∈ Ioo u v) : |F (u,t)| ≤ (K/U^2)*(-t)^(-1-(1:ℝ)) := by
    have ht0 : 0 < -t := neg_pos.mpr (ht.2.trans hv)
    have hX : 1 ≤ U/(-t) := (one_le_div ht0).2 (by dsimp only [U]; linarith only [ht.1])
    have hW : 1 ≤ (U/(-t))^(1/2 : ℝ) := Real.one_le_rpow hX (by norm_num)
    have hW3 : ((U/(-t))^(1/2 : ℝ))^3 = (U/(-t))^(3/2 : ℝ) := by
      rw [← Real.rpow_mul_natCast (by positivity : 0 ≤ U/(-t))]; norm_num
    have hW4 : ((U/(-t))^(1/2 : ℝ))^4 = (U/(-t))^2 := by
      rw [← Real.rpow_mul_natCast (by positivity : 0 ≤ U/(-t))]; norm_num
    obtain ⟨hpu,hpv,hpuu,hpuv,hpuuu,hpuuv,hOuu⟩ := hrows t ⟨ht.1.le,ht.2.le⟩
    have H := lapse_pureThird_source_bound hB hU hU1 hW hpu hpv hpuu hpuv
      (by simpa only [hW3] using hpuuu) (by simpa only [hW3] using hpuuv) hlam
      (by simpa only [hW4] using hOuu)
    calc
      _ ≤ K/U^4*(U/(-t))^2 := by simpa only [F,K,hW4] using H
      _ = _ := by norm_num [Real.rpow_neg,Real.rpow_two]; field_simp
  have hdY (t : ℝ) (ht : t ∈ Ioo u v) : HasDerivAt (fun t => Y (u,t)) (F (u,t)) t := by
    obtain ⟨I,J,hI,hJ,hIn,hu,htJ,hsub⟩ := hrect t ht
    exact (lapse_thirdU_rectangle hs hclosure hI hJ hIn hsub
      (show (u,t) ∈ I ×ˢ J from ⟨hu,interior_subset htJ⟩)).hasDerivAt
      (mem_interior_iff_mem_nhds.mp htJ)
  have H := transport_power_bound huv hv (M := K/U^2) (theta := 1)
    (by positivity) (by norm_num)
    (hY.comp (continuous_const.prodMk continuous_id).continuousOn hsegment) hdY hsource
  have hX : 1 ≤ U/(-v) := (one_le_div hV).2 (by dsimp only [U]; linarith only [huv])
  have hc : |Y (u,u)| ≤ B/U^3*(U/(-v)) :=
    hcentre.trans (le_mul_of_one_le_right (by positivity) hX)
  calc
    _ ≤ |Y (u,u)|+(K/U^2/1)*(-v)^(-(1:ℝ)) := H
    _ ≤ B/U^3*(U/(-v))+(K/U^2/1)*(-v)^(-(1:ℝ)) := by gcongr
    _ = (B+K)/U^3*(U/(-v)) := by rw [Real.rpow_neg_one]; field_simp; ring
    _ ≤ C/U^3*(U/(-v)) := by gcongr; dsimp only [C]; linarith only []

end CriticalCollapse.RiEps
