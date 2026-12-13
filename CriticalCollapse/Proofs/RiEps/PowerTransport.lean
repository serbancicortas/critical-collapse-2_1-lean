module

public import CriticalCollapse.Proofs.RiEps.LapseCommutation

@[expose] public section
namespace CriticalCollapse.RiEps
open Set DoubleNull

/-- Graph node RIE-DU (RIEOPEN-CLOSE §4.3, Step 3): integration of
V^-1-theta produces the extra theta^-1 in the second-u lapse difference.
The source primitive is evaluated on the actual closed negative segment. -/
theorem transport_power_bound
    {a b M theta : ℝ} {Y dY : ℝ → ℝ} (hab : a ≤ b) (hb : b < 0)
    (hM : 0 ≤ M) (ht : 0 < theta) (hY : ContinuousOn Y (Icc a b))
    (hdY : ∀ t ∈ Ioo a b, HasDerivAt Y (dY t) t)
    (hbound : ∀ t ∈ Ioo a b, |dY t| ≤ M*(-t)^(-1-theta)) :
    |Y b| ≤ |Y a|+(M/theta)*(-b)^(-theta) := by
  let F := fun t => (M/theta)*(-t)^(-theta)
  have htn (t : ℝ) (htm : t ∈ Icc a b) : -t ≠ 0 := (neg_pos.mpr (htm.2.trans_lt hb)).ne'
  have hF : ContinuousOn F (Icc a b) :=
    continuousOn_const.mul (continuous_neg.continuousOn.rpow_const (fun t htm => Or.inl (htn t htm)))
  have hdF (t : ℝ) (htm : t ∈ Ioo a b) : HasDerivAt F (M*(-t)^(-1-theta)) t := by
    have H := (((hasDerivAt_id t).neg).rpow_const (p := -theta)
      (Or.inl (htn t ⟨htm.1.le,htm.2.le⟩))).const_mul (M/theta)
    convert H using 1
    · rfl
    · simp only [Pi.neg_apply,id_eq]
      rw [show -theta-1 = -1-theta from by ring]
      field_simp
  have H := transport_primitive_bound hab hY hF hdY hdF hbound
  have hFa : 0 ≤ F a := mul_nonneg (div_nonneg hM ht.le)
    (Real.rpow_nonneg (neg_pos.mpr (hab.trans_lt hb)).le _)
  linarith only [H,hFa]

/-- Graph node RIE-HU (RIEOPEN-CLOSE §3.2, U2): the integrable
background exponent s<1 gives a cone-length bound independent of v.
There is no source integrability assumption; its primitive is explicit. -/
theorem transport_integrablePower_bound
    {a b M s : ℝ} {Y dY : ℝ → ℝ} (hab : a ≤ b) (hb : b < 0)
    (hM : 0 ≤ M) (hs : s < 1) (hY : ContinuousOn Y (Icc a b))
    (hdY : ∀ t ∈ Ioo a b, HasDerivAt Y (dY t) t)
    (hbound : ∀ t ∈ Ioo a b, |dY t| ≤ M*(-t)^(-s)) :
    |Y b| ≤ |Y a|+(M/(1-s))*(-a)^(1-s) := by
  let F := fun t => -(M/(1-s))*(-t)^(1-s)
  have hden : 0 < 1-s := by linarith only [hs]
  have htn (t : ℝ) (htm : t ∈ Icc a b) : -t ≠ 0 := (neg_pos.mpr (htm.2.trans_lt hb)).ne'
  have hF : ContinuousOn F (Icc a b) :=
    continuousOn_const.mul (continuous_neg.continuousOn.rpow_const (fun t htm => Or.inl (htn t htm)))
  have hdF (t : ℝ) (htm : t ∈ Ioo a b) : HasDerivAt F (M*(-t)^(-s)) t := by
    have H := (((hasDerivAt_id t).neg).rpow_const (p := 1-s)
      (Or.inl (htn t ⟨htm.1.le,htm.2.le⟩))).const_mul (-(M/(1-s)))
    convert H using 1
    · rfl
    · simp only [Pi.neg_apply,id_eq]
      rw [show 1-s-1 = -s from by ring]
      field_simp [hden.ne']
  have H := transport_primitive_bound hab hY hF hdY hdF hbound
  have hFb : F b ≤ 0 := mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (div_nonneg hM hden.le)) (Real.rpow_nonneg (neg_pos.mpr hb).le _)
  dsimp only [F] at H hFb
  linarith only [H,hFb]

/-- Graph node RIE-HU (RIEOPEN-CLOSE §3.2, U2): the constant
source comparison also preserves the radial distance from the centre. -/
theorem transport_constant_bound
    {a b M : ℝ} {Y dY : ℝ → ℝ} (hab : a ≤ b)
    (hY : ContinuousOn Y (Icc a b))
    (hdY : ∀ t ∈ Ioo a b, HasDerivAt Y (dY t) t)
    (hbound : ∀ t ∈ Ioo a b, |dY t| ≤ M) :
    |Y b| ≤ |Y a|+M*(b-a) := by
  have H := transport_primitive_bound hab hY
    (show ContinuousOn (fun t => M*t) (Icc a b) from (continuous_const.mul continuous_id).continuousOn)
    hdY (fun t _ => by convert! (hasDerivAt_id t).const_mul M using 1; simp only [mul_one]) hbound
  linarith only [H]

/-- Graph node RIE-HU (RIEOPEN-CLOSE §3.2, U2): both radius
second-u bounds follow from the actual radius wave equation and the
primitive squared-lapse/first-radius rows. The integrable exponent gives
U, and the constant source comparison retains r X^s. The coefficient is
fixed before the solution and cone. Centre-jet and full predecessor
instantiations remain separate from this component. -/
theorem radius_secondU_weighted (B s : ℝ) (hB : 0 ≤ B) (hs0 : 0 ≤ s) (hs1 : s < 1) :
    ∃ C > 0, ∀ {D : Set (ℝ × ℝ)} {O r phi : ℝ × ℝ → ℝ} {Lambda : ℝ},
      IsDoubleNullSolution 3 Lambda D O r phi → D ⊆ closure (interior D) →
      |Lambda/2| ≤ B → ∀ {u v : ℝ}, u ≤ v → v < 0 →
      (∀ t ∈ Icc u v, (u,t) ∈ D) →
      let U := -u
      let X := U/(-v)
      partialU D (partialU D r) (u,u) = 0 → (v-u)/4 ≤ r (u,v) →
      (∀ t ∈ Icc u v, 0 ≤ r (u,t) ∧ r (u,t) ≤ U ∧
        |O (u,t)| ≤ B*(U/(-t))^s ∧
        |partialU D O (u,t)| ≤ B*(U/(-t))^s/U ∧ |partialU D r (u,t)| ≤ B) →
      |partialU D (partialU D r) (u,v)| ≤ C*min (r (u,v)*X^s) U := by
  let K := B^2+B^3
  let C := 1+4*K+K/(1-s)
  have hden : 0 < 1-s := by linarith only [hs1]
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hC4 : 4*K ≤ C := by dsimp [C]; linarith only [show 0 ≤ K/(1-s) by positivity]
  have hCK : K/(1-s) ≤ C := by dsimp [C]; linarith only [hK]
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  intro D O r phi Lambda hsol hclosure hl u v huv hv hsegment U X hcentre hrlower hrows
  have hu : u < 0 := huv.trans_lt hv
  have hU : 0 < U := neg_pos.mpr hu
  have hV : 0 < -v := neg_pos.mpr hv
  let Y := partialU D (partialU D r)
  have hr3 : ContDiffOn ℝ 3 r D := hsol.2.2.2.1.of_le (by norm_num)
  have hY : ContDiffOn ℝ 1 Y D := contDiffOn_partialU (contDiffOn_partialU hr3 hsol.2.1) hsol.2.1
  have hsource (t : ℝ) (ht : t ∈ Icc u v) : |partialV D Y (u,t)| ≤ K*(U/(-t))^s := by
    have ht0 : 0 < -t := neg_pos.mpr (ht.2.trans_lt hv)
    obtain ⟨hr0,hrU,hO,hOu,hru⟩ := hrows t ht
    rw [(radius_secondU_transport_equation hsol hclosure (hsegment t ht)).2]
    calc
      _ ≤ |Lambda/2| *(|partialU D O (u,t)| *r (u,t)+|O (u,t)| *|partialU D r (u,t)|) := by
        rw [abs_mul]
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
        simpa only [abs_mul,abs_of_nonneg hr0] using
          abs_add_le (partialU D O (u,t)*r (u,t)) (O (u,t)*partialU D r (u,t))
      _ ≤ B*((B*(U/(-t))^s/U)*U+(B*(U/(-t))^s)*B) := by gcongr
      _ = K*(U/(-t))^s := by dsimp only [K]; field_simp
  have hcont : ContinuousOn (fun t => Y (u,t)) (Icc u v) :=
    hY.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn hsegment
  have hdY (t : ℝ) (ht : t ∈ Ioo u v) :
      HasDerivAt (fun t => Y (u,t)) (partialV D Y (u,t)) t := by
    have H := ((hY.differentiableOn (by norm_num)) (u,t) (hsegment t ⟨ht.1.le,ht.2.le⟩)).hasFDerivWithinAt.comp_hasDerivWithinAt t
      ((hasDerivAt_const t u).prodMk (hasDerivAt_id t)).hasDerivWithinAt hsegment
    exact H.hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  have h0 : |Y (u,u)| = 0 := by rw [show Y (u,u) = 0 from hcentre,abs_zero]
  have HR := transport_constant_bound huv hcont hdY (M := K*X^s) (by
    intro t ht
    have ht0 : 0 < -t := neg_pos.mpr (lt_trans ht.2 hv)
    calc
      _ ≤ K*(U/(-t))^s := hsource t ⟨ht.1.le,ht.2.le⟩
      _ ≤ K*X^s := by
        gcongr
        exact div_le_div_of_nonneg_left hU.le hV (by linarith only [ht.2]))
  have HU := transport_integrablePower_bound huv hv (M := K*U^s) (s := s)
    (by positivity) hs1 hcont hdY (by
      intro t ht
      have ht0 : 0 < -t := neg_pos.mpr (lt_trans ht.2 hv)
      calc
        _ ≤ K*(U/(-t))^s := hsource t ⟨ht.1.le,ht.2.le⟩
        _ = (K*U^s)*(-t)^(-s) := by
          rw [Real.div_rpow hU.le ht0.le,Real.rpow_neg ht0.le]
          ring)
  rw [h0,zero_add] at HR HU
  have HUr : |Y (u,v)| ≤ (K/(1-s))*U := by
    calc
      _ ≤ (K*U^s/(1-s))*(-u)^(1-s) := HU
      _ = (K/(1-s))*(U^s*U^(1-s)) := by ring
      _ = _ := by rw [← Real.rpow_add hU]; norm_num
  have HRr : |Y (u,v)| ≤ (4*K)*(r (u,v)*X^s) := by
    calc
      _ ≤ (K*X^s)*(v-u) := HR
      _ ≤ (K*X^s)*(4*r (u,v)) := by gcongr; linarith only [hrlower]
      _ = _ := by ring
  have hr0 := (hrows v ⟨huv,le_rfl⟩).1
  by_cases h : r (u,v)*X^s ≤ U
  · rw [min_eq_left h]
    exact HRr.trans (by gcongr)
  · rw [min_eq_right (le_of_not_ge h)]
    exact HUr.trans (by gcongr)

end CriticalCollapse.RiEps
