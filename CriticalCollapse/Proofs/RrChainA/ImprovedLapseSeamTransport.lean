module

public import CriticalCollapse.Proofs.RrChainA.AnomalyIntegral
public import CriticalCollapse.Proofs.Ria279.B15Kernels
public import CriticalCollapse.Proofs.Rij276.LapseIdentity
public import CriticalCollapse.Proofs.Ri211.IntegralTools

@[expose] public section
namespace CriticalCollapse.RrChainA
open Set MeasureTheory DoubleNull GammaCe GarfExact Ria279 Ri211 Rij276

/-- K4e and the signed logarithmic part of the k=0 estimate. Integrating
the improved first-jet estimate on a vertical segment gives the correct
radius weight. The signed contribution across the actual seam is H. -/
theorem r63b4_improvedLogLapseSeamTransport {a b eps c Λ u v C : ℝ}
    (D : NonCollapsingSolutionData a b eps Λ)
    (hG : D.domainEps ⊆ D0) (hc : 3/4 ≤ c^2)
    (hua : u ≤ a) (huv : u ≤ v) (hvb : v ≤ b) (hv : v < 0) (hC : 0 ≤ C)
    (hSeg : ∀ t ∈ Icc u v, (u,t) ∈ D.domainEps)
    (hd : HasCenterData D.domainEps (phiCenterLog c) D.OmegaEpsSq D.radiusEps D.phiEps)
    (hR : ∀ t ∈ Icc u v, 0 ≤ partialV D.domainEps D.radiusEps (u,t)) :
    let L := logLapseError D.OmegaEpsSq c
    let h1 := fun t => eps*(2-eps)*(partialV D.domain (partialV D.domain D.radius) (a,t)/
      partialV D.domain D.radius (a,t))
    let H := fun t => eps*(2-eps)*Real.log (2*partialV D.domain D.radius (a,t))
    (∀ t ∈ Icc u v,
      |partialV D.domainEps L (u,t)-(if a < t then h1 t else 0)| ≤
        C*D.radiusEps (u,t)*(|u|^(c^2+1/2)*|t|^(-c^2-1/2))) →
      |L (u,v)-(if a < v then H v else 0)| ≤
        (4*C)*D.radiusEps (u,v)*(|u|^(c^2+1/2)*|v|^(-c^2+1/2)) := by
  intro L h1 H hBound
  let S := D.domainEps
  let f := fun t => partialV S L (u,t)
  let K := fun t : ℝ => |u|^(c^2+1/2)*|t|^(-c^2-1/2)
  let M := fun t => (C*D.radiusEps (u,v))*K t
  have hs := D.solutionEps
  have hsG := garfExact_solution c 3 (by norm_num)
  have hL : ContDiffOn ℝ 3 L S :=
    (hs.2.2.1.log (fun p hp => (hs.2.2.2.2.2.1 p hp).ne')).sub
      ((hsG.2.2.1.log (fun p hp => (hsG.2.2.2.2.2.1 p hp).ne')).mono hG)
  have hCen := hSeg u ⟨le_rfl,huv⟩
  have hZero : L (u,u) = 0 := by
    have hO := (hd.2 _ hCen rfl).2.2.2.2.1
    have hGarf := ((GarfProv.explicit_center c).2 _ (hG hCen) rfl).2.2.2.2.1
    dsimp [L,logLapseError]
    rw [hO,hGarf,sub_self]
  have hFTC : (∫ t in u..v, f t) = L (u,v) := by
    have hi := Energy2.integral_partialV_segment hs.2.1 (hL.of_le (by norm_num))
      (a := u) (b := v) (u := u) (by simpa only [uIcc_of_le huv] using hSeg)
    simpa only [f,hZero,sub_zero] using hi
  have hRmono (t : ℝ) (ht : t ∈ Icc u v) : D.radiusEps (u,t) ≤ D.radiusEps (u,v) := by
    have hs' : ∀ s ∈ uIcc t v, (u,s) ∈ S := by
      rw [uIcc_of_le ht.2]
      exact fun s hs' => hSeg s ⟨ht.1.trans hs'.1,hs'.2⟩
    have hi := Energy2.integral_partialV_segment hs.2.1 (hs.2.2.2.1.of_le (by norm_num))
      (a := t) (b := v) (u := u) hs'
    have hn := intervalIntegral.integral_nonneg (μ := volume) ht.2
      (fun s hs' => hR s ⟨ht.1.trans hs'.1,hs'.2⟩)
    rw [hi] at hn
    exact sub_nonneg.mp hn
  have hMb (t : ℝ) (ht : t ∈ Icc u v) :
      |f t-(if a < t then h1 t else 0)| ≤ M t := by
    exact (hBound t ht).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hRmono t ht) hC) (by positivity))
  have hf : IntervalIntegrable f volume u v :=
    ((contDiffOn_partialV (n := 2) hL hs.2.1).continuousOn.comp
      (by fun_prop) hSeg).intervalIntegrable_of_Icc huv
  obtain ⟨hKi,hKb⟩ := ribB15_outgoing_integral huv hv hc
  have hM : IntervalIntegrable M volume u v := hKi.const_mul _
  have hRpos : 0 ≤ D.radiusEps (u,v) := (hd.1 _ (hSeg v ⟨huv,le_rfl⟩)).1
  have hMfinal : (∫ t in u..v, M t) ≤
      (4*C)*D.radiusEps (u,v)*(|u|^(c^2+1/2)*|v|^(-c^2+1/2)) := by
    dsimp only [M]
    rw [intervalIntegral.integral_const_mul]
    exact (mul_le_mul_of_nonneg_left hKb (mul_nonneg hC hRpos)).trans_eq (by ring)
  by_cases hav : a < v
  · have hHval : (∫ t in a..v, h1 t) = H v := r63b4_signedSeamIntegral D ⟨hav.le,hvb⟩
    rw [ite_eq_left hav,← hFTC,← hHval]
    have hI : Icc a v ⊆ Icc a b := fun _ ht => ⟨ht.1,ht.2.trans hvb⟩
    have hPath : ContinuousOn (fun t : ℝ => (a,t)) (Icc a b) :=
      continuousOn_const.prodMk continuousOn_id
    have hR₁ := contDiffOn_partialV (n := 2)
      (D.solution.2.2.2.1.of_le (by norm_num)) D.solution.2.1
    have hR₂ := contDiffOn_partialV (n := 1) hR₁ D.solution.2.1
    have hh : ContinuousOn h1 (Icc a b) := continuousOn_const.mul
      ((hR₂.continuousOn.comp hPath D.cone).div (hR₁.continuousOn.comp hPath D.cone)
        (fun t ht => (D.dRadius_pos t ht).ne'))
    have hHi := (hh.mono hI).intervalIntegrable_of_Icc (μ := volume) hav.le
    have hI₁ : uIcc u a ⊆ uIcc u v := by
      rw [uIcc_of_le hua,uIcc_of_le huv]
      exact fun _ ht => ⟨ht.1,ht.2.trans hav.le⟩
    have hI₂ : uIcc a v ⊆ uIcc u v := by
      rw [uIcc_of_le hav.le,uIcc_of_le huv]
      exact fun _ ht => ⟨hua.trans ht.1,ht.2⟩
    have hf₁ := hf.mono_set hI₁
    have hf₂ := hf.mono_set hI₂
    have hM₁ := hM.mono_set hI₁
    have hM₂ := hM.mono_set hI₂
    have h₁ : |∫ t in u..a, f t| ≤ ∫ t in u..a, M t :=
      (intervalIntegral.abs_integral_le_integral_abs hua).trans
        (intervalIntegral.integral_mono_on hua hf₁.abs hM₁ (fun t ht => by
          simpa only [ite_eq_right (not_lt_of_ge ht.2),sub_zero] using hMb t ⟨ht.1,ht.2.trans hav.le⟩))
    have h₂ : |∫ t in a..v, f t-h1 t| ≤ ∫ t in a..v, M t :=
      (intervalIntegral.abs_integral_le_integral_abs hav.le).trans
        (intervalIntegral.integral_mono_on_of_le_Ioo hav.le (hf₂.sub hHi).abs hM₂ (fun t ht => by
          simpa only [ite_eq_left ht.1] using hMb t ⟨hua.trans ht.1.le,ht.2.le⟩))
    change |(∫ t in u..v, f t)-(∫ t in a..v, h1 t)| ≤ _
    rw [← intervalIntegral.integral_add_adjacent_intervals hf₁ hf₂,
      add_sub_assoc,← intervalIntegral.integral_sub hf₂ hHi]
    exact ((abs_add_le _ _).trans (add_le_add h₁ h₂)).trans
      ((intervalIntegral.integral_add_adjacent_intervals hM₁ hM₂).le.trans hMfinal)
  · rw [ite_eq_right hav,sub_zero,← hFTC]
    exact ((intervalIntegral.abs_integral_le_integral_abs huv).trans
      (intervalIntegral.integral_mono_on huv hf.abs hM (fun t ht => by
        simpa only [ite_eq_right (not_lt.mpr (ht.2.trans (le_of_not_gt hav))),sub_zero] using hMb t ht))).trans
      hMfinal

end CriticalCollapse.RrChainA
