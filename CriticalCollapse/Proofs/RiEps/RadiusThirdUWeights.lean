module

public import CriticalCollapse.Proofs.RiEps.RadiusMixedFourth
public import CriticalCollapse.Proofs.RiEps.PowerTransport

@[expose] public section
namespace CriticalCollapse.RiEps
open Set DoubleNull

/-- Graph node RIE-HU (RIEOPEN-CLOSE §3.6, U6): integration of
the actual fourth mixed radius equation gives the logarithmic r_uuu
bound and its outgoing derivative weight. The source integral is
proved from its explicit primitive for s<1; C is fixed before fields
and cone segments. -/
theorem radius_thirdU_weighted (B s : ℝ) (hB : 0 ≤ B) (hs1 : s < 1) :
    ∃ C > 0, ∀ {D : Set (ℝ × ℝ)} {O r phi : ℝ × ℝ → ℝ} {Lambda : ℝ},
      IsDoubleNullSolution 3 Lambda D O r phi → D ⊆ closure (interior D) →
      |Lambda/2| ≤ B → ∀ {u v : ℝ}, u ≤ v → v < 0 → -u ≤ 1 →
      (∀ t ∈ Icc u v, (u,t) ∈ D) →
      let U := -u
      let X := U/(-v)
      |partialU D (partialU D (partialU D r)) (u,u)| ≤ B →
      (∀ t ∈ Icc u v,
        let A := (U/(-t))^s
        0 ≤ r (u,t) ∧ r (u,t) ≤ U ∧
        |O (u,t)| ≤ B*A ∧ |partialU D O (u,t)| ≤ B*A/U ∧
        |partialU D (partialU D O) (u,t)| ≤ B*A/U^2*(1+Real.log (U/(-t))) ∧
        |partialU D r (u,t)| ≤ B ∧ |partialU D (partialU D r) (u,t)| ≤ B*U) →
      |partialU D (partialU D (partialU D r)) (u,v)| ≤ C*(1+Real.log X) ∧
      |partialU D (partialU D (partialU D (partialV D r))) (u,v)| ≤
        C*X^s/U*(1+Real.log X) := by
  let K := B^2+3*B^3
  let C := 1+B+K+K/(1-s)
  have hden : 0 < 1-s := by linarith only [hs1]
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hKB : 0 ≤ K/(1-s) := by positivity
  have hCK : K ≤ C := by dsimp [C]; linarith only [hB,hKB]
  have hCKB : B+K/(1-s) ≤ C := by dsimp [C]; linarith only [hK]
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  intro D O r phi Lambda hs hclosure hlam u v huv hv hU1 hsegment U X hcentre hrows
  have hU : 0 < U := neg_pos.mpr (huv.trans_lt hv)
  have hV : 0 < -v := neg_pos.mpr hv
  have hX : 1 ≤ X := (one_le_div hV).2 (by dsimp only [U]; linarith only [huv])
  have hL : 1 ≤ 1+Real.log X := by linarith only [Real.log_nonneg hX]
  have hUinv : U ≤ 1/U := by
    apply (le_div_iff₀ hU).2
    nlinarith only [mul_nonneg (sub_nonneg.mpr hU1) (by positivity : 0 ≤ 1+U)]
  let Y := partialU D (partialU D (partialU D r))
  let F := fun q => (Lambda/2)*(r q*partialU D (partialU D O) q+
    2*partialU D r q*partialU D O q+O q*partialU D (partialU D r) q)
  have hY : ContDiffOn ℝ 1 Y D := contDiffOn_partialU
    (contDiffOn_partialU (contDiffOn_partialU hs.2.2.2.1 hs.2.1) hs.2.1) hs.2.1
  have hsource (t : ℝ) (ht : t ∈ Icc u v) :
      |F (u,t)| ≤ K*(U/(-t))^s/U*(1+Real.log (U/(-t))) := by
    have ht0 : 0 < -t := neg_pos.mpr (ht.2.trans_lt hv)
    have hXt : 1 ≤ U/(-t) := (one_le_div ht0).2 (by dsimp only [U]; linarith only [ht.1])
    have hLt : 1 ≤ 1+Real.log (U/(-t)) := by linarith only [Real.log_nonneg hXt]
    obtain ⟨hr0,hrU,hO,hOu,hOuu,hru,hruu⟩ := hrows t ht
    have hruu' : |partialU D (partialU D r) (u,t)| ≤ B/U := by
      simpa only [mul_one_div] using hruu.trans (mul_le_mul_of_nonneg_left hUinv hB)
    calc
      _ ≤ |Lambda/2| *(r (u,t)*|partialU D (partialU D O) (u,t)|+
          2*|partialU D r (u,t)| *|partialU D O (u,t)|+|O (u,t)| *|partialU D (partialU D r) (u,t)|) := by
        dsimp only [F]
        rw [abs_mul]
        gcongr
        have h1 := abs_add_le (r (u,t)*partialU D (partialU D O) (u,t))
          (2*partialU D r (u,t)*partialU D O (u,t))
        have h2 := abs_add_le (r (u,t)*partialU D (partialU D O) (u,t)+
          2*partialU D r (u,t)*partialU D O (u,t)) (O (u,t)*partialU D (partialU D r) (u,t))
        simp only [abs_mul,abs_of_nonneg hr0,show |(2:ℝ)| = 2 by norm_num] at h1 h2
        linarith only [h1,h2]
      _ ≤ B*(U*(B*(U/(-t))^s/U^2*(1+Real.log (U/(-t))))+
          2*B*(B*(U/(-t))^s/U)+(B*(U/(-t))^s)*(B/U)) := by gcongr
      _ = B^2*(U/(-t))^s/U*(1+Real.log (U/(-t)))+3*B^3*(U/(-t))^s/U := by field_simp; ring
      _ ≤ K*(U/(-t))^s/U*(1+Real.log (U/(-t))) := by
        have H := le_mul_of_one_le_right (show 0 ≤ 3*B^3*(U/(-t))^s/U by positivity) hLt
        dsimp only [K]
        simp only [div_eq_mul_inv] at H ⊢
        nlinarith only [H]
  have hdY (t : ℝ) (ht : t ∈ Ioo u v) : HasDerivAt (fun t => Y (u,t)) (F (u,t)) t := by
    have H := ((hY.differentiableOn (by norm_num)) (u,t) (hsegment t ⟨ht.1.le,ht.2.le⟩)).hasFDerivWithinAt.comp_hasDerivWithinAt t
      ((hasDerivAt_const t u).prodMk (hasDerivAt_id t)).hasDerivWithinAt hsegment
    have he := (radius_mixedFourth_equations hs hclosure (hsegment t ⟨ht.1.le,ht.2.le⟩)).2.1
    change partialV D Y (u,t) = F (u,t) at he
    rw [← he]
    exact H.hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  have H := transport_integrablePower_bound huv hv
    (M := K/U*(1+Real.log X)*U^s) (s := s) (by positivity) hs1
    (hY.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn hsegment) hdY (by
      intro t ht
      have ht0 : 0 < -t := neg_pos.mpr (ht.2.trans hv)
      have hxt : U/(-t) ≤ X := div_le_div_of_nonneg_left hU.le hV (by linarith only [ht.2])
      calc
        _ ≤ K*(U/(-t))^s/U*(1+Real.log (U/(-t))) := hsource t ⟨ht.1.le,ht.2.le⟩
        _ ≤ K*(U/(-t))^s/U*(1+Real.log X) := by gcongr
        _ = (K/U*(1+Real.log X)*U^s)*(-t)^(-s) := by
          rw [Real.div_rpow hU.le ht0.le,Real.rpow_neg ht0.le]; ring)
  have hweight : (K/U*(1+Real.log X)*U^s/(1-s))*(-u)^(1-s) =
      K/(1-s)*(1+Real.log X) := by
    change (K/U*(1+Real.log X)*U^s/(1-s))*U^(1-s) = _
    rw [show (K/U*(1+Real.log X)*U^s/(1-s))*U^(1-s) =
      (K/U/(1-s)*(1+Real.log X))*(U^s*U^(1-s)) from by ring,
      ← Real.rpow_add hU]
    norm_num
    field_simp
  rw [hweight] at H
  constructor
  · calc
      _ ≤ B+K/(1-s)*(1+Real.log X) := H.trans (add_le_add hcentre le_rfl)
      _ ≤ (B+K/(1-s))*(1+Real.log X) := by
        have hh := le_mul_of_one_le_right hB hL
        simp only [div_eq_mul_inv] at hh ⊢
        nlinarith only [hh]
      _ ≤ C*(1+Real.log X) := by gcongr
  · rw [(radius_mixedFourth_equations hs hclosure (hsegment v ⟨huv,le_rfl⟩)).1]
    exact (hsource v ⟨huv,le_rfl⟩).trans (by gcongr)

end CriticalCollapse.RiEps
