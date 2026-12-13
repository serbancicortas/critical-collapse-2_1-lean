module

public import CriticalCollapse.Proofs.SideS3.EnvelopeD
public import CriticalCollapse.Proofs.SideS3.LogKernel

/-! # C3X-WL for S
Source: L.212–230.
-/

@[expose] public section
namespace CriticalCollapse.SideS3
open Real Set MeasureTheory intervalIntegral Filter Topology
  CriticalCollapse.Abel CriticalCollapse.Legendre CriticalCollapse.LegendreK
  CriticalCollapse.SideS CriticalCollapse.SideS2 CriticalCollapse.D1K0

/-- The weight of; its value at σ = 0 does not affect integration. -/
noncomputable def wlWeight (ρ σ : ℝ) : ℝ :=
  sqrt (σ/ρ) * (2 + (1/4)*log (3*ρ/σ))

/-- Graph node C3X-WL (L.212): the maximum bounds any point of the slice. -/
lemma abs_le_sliceMax {H : ℝ × ℝ → ℝ} {ρ t σ s : ℝ}
    (hH : ContinuousOn H (sideTriangle (t-ρ) (2*ρ)))
    (hσ : σ ∈ Icc 0 ρ) (hs : |s| ≤ ρ-σ) :
    |H (σ,t-s)| ≤ sliceMax H ρ t σ := by
  rcases hσ.2.eq_or_lt with h | h
  · have hs0 : s = 0 := by rw [h, sub_self] at hs; exact abs_nonpos_iff.mp hs
    subst σ; subst s
    simpa using le_sliceMax hH (show ρ ∈ Icc 0 ρ from ⟨hσ.1,le_rfl⟩)
      (show (0:ℝ) ∈ Icc (-1) 1 by norm_num)
  · have hl : 0 < ρ-σ := sub_pos.mpr h
    have hu : -s/(ρ-σ) ∈ Icc (-1) 1 := by
      constructor
      · apply (le_div_iff₀ hl).2
        linarith [(abs_le.mp hs).2]
      · apply (div_le_iff₀ hl).2
        linarith [(abs_le.mp hs).1]
    have he : t+(ρ-σ)*(-s/(ρ-σ)) = t-s := by field_simp; ring
    simpa only [he] using le_sliceMax hH hσ hu

/-- Graph node C3X-WL (L.218–222): slice-wise time estimate before outer integration. -/
lemma abs_sideWT_le_slice {H : ℝ × ℝ → ℝ} {ρ t σ : ℝ}
    (hH : ContinuousOn H (sideTriangle (t-ρ) (2*ρ))) (hσ : 0 < σ) (hσρ : σ ≤ ρ) :
    |sideWT H ρ σ t| ≤ 4*sideKappa ρ σ*sliceMax H ρ t σ := by
  have hρ : 0 < ρ := lt_of_lt_of_le hσ hσρ
  have hl : 0 ≤ ρ-σ := sub_nonneg.mpr hσρ
  have hκ : 0 ≤ sideKappa ρ σ := by unfold sideKappa; positivity
  have hm := sliceMax_nonneg hH (show σ ∈ Icc 0 ρ from ⟨hσ.le,hσρ⟩)
  have hx : (ρ,t) ∈ sideTriangle (t-ρ) (2*ρ) :=
    ⟨hσ.le.trans hσρ, by linarith, by linarith, by linarith⟩
  have hc : ContinuousOn (fun s => H (σ,t-s)) (Icc (-(ρ-σ)) (ρ-σ)) :=
    hH.comp (by fun_prop) (fun s hs => sideTriangle_cone hx ⟨hσ.le,hσρ⟩ (abs_le.2 hs))
  have hi := abs_integral_mul_le (show -(ρ-σ) ≤ ρ-σ by linarith)
    (continuousOn_gS hσ hσρ) hc (fun s hs => abs_le_sliceMax hH ⟨hσ.le,hσρ⟩ (abs_le.2 hs))
  have hib := mul_le_mul_of_nonneg_right (integral_abs_gS_le hσ hσρ) hm
  have hp := abs_le_sliceMax hH ⟨hσ.le,hσρ⟩ (s := -(ρ-σ)) (by rw [abs_neg,abs_of_nonneg hl])
  have hn := abs_le_sliceMax hH ⟨hσ.le,hσρ⟩ (s := ρ-σ) (by rw [abs_of_nonneg hl])
  rw [sub_neg_eq_add] at hp
  have he := (abs_sub (H (σ,t+(ρ-σ))) (H (σ,t-(ρ-σ)))).trans (add_le_add hp hn)
  unfold sideWT
  calc
    _ ≤ |sideKappa ρ σ*(H (σ,t+(ρ-σ))-H (σ,t-(ρ-σ)))| +
      |∫ s in -(ρ-σ)..(ρ-σ), gS σ (ρ,s)*H (σ,t-s)| := abs_add_le _ _
    _ ≤ sideKappa ρ σ*(sliceMax H ρ t σ+sliceMax H ρ t σ) +
      (2*sideKappa ρ σ)*sliceMax H ρ t σ := by
      rw [abs_mul, abs_of_nonneg hκ]
      exact add_le_add (mul_le_mul_of_nonneg_left he hκ) (hi.trans hib)
    _ = _ := by ring

/-- Graph node C3X-WL (L.223–230): slice-wise radial estimate with the logarithm. -/
lemma abs_sideWR_le_slice {H : ℝ × ℝ → ℝ} {ρ t σ : ℝ}
    (hH : ContinuousOn H (sideTriangle (t-ρ) (2*ρ))) (hσ : 0 < σ) (hσρ : σ ≤ ρ) :
    |sideWR H ρ σ t| ≤ sideKappa ρ σ*(3+(1/2)*log (3*ρ/σ))*sliceMax H ρ t σ := by
  have hρ : 0 < ρ := lt_of_lt_of_le hσ hσρ
  have hl : 0 ≤ ρ-σ := sub_nonneg.mpr hσρ
  have hκ : 0 ≤ sideKappa ρ σ := by unfold sideKappa; positivity
  have hm := sliceMax_nonneg hH (show σ ∈ Icc 0 ρ from ⟨hσ.le,hσρ⟩)
  have hx : (ρ,t) ∈ sideTriangle (t-ρ) (2*ρ) :=
    ⟨hσ.le.trans hσρ, by linarith, by linarith, by linarith⟩
  have hc : ContinuousOn (fun s => H (σ,t-s)) (Icc (-(ρ-σ)) (ρ-σ)) :=
    hH.comp (by fun_prop) (fun s hs => sideTriangle_cone hx ⟨hσ.le,hσρ⟩ (abs_le.2 hs))
  have hi := abs_integral_mul_le (show -(ρ-σ) ≤ ρ-σ by linarith)
    (continuousOn_gR hσ hσρ) hc (fun s hs => abs_le_sliceMax hH ⟨hσ.le,hσρ⟩ (abs_le.2 hs))
  have hib := mul_le_mul_of_nonneg_right (integral_abs_gR_le_log hσ hσρ) hm
  have hp := abs_le_sliceMax hH ⟨hσ.le,hσρ⟩ (s := -(ρ-σ)) (by rw [abs_neg,abs_of_nonneg hl])
  have hn := abs_le_sliceMax hH ⟨hσ.le,hσρ⟩ (s := ρ-σ) (by rw [abs_of_nonneg hl])
  rw [sub_neg_eq_add] at hp
  have he := (abs_add_le (H (σ,t-(ρ-σ))) (H (σ,t+(ρ-σ)))).trans (add_le_add hn hp)
  unfold sideWR
  calc
    _ ≤ |sideKappa ρ σ*(H (σ,t-(ρ-σ))+H (σ,t+(ρ-σ)))| +
      |∫ s in -(ρ-σ)..(ρ-σ), gR σ (ρ,s)*H (σ,t-s)| := abs_add_le _ _
    _ ≤ sideKappa ρ σ*(sliceMax H ρ t σ+sliceMax H ρ t σ) +
      (sideKappa ρ σ*(1+(1/2)*log (3*ρ/σ)))*sliceMax H ρ t σ := by
      rw [abs_mul, abs_of_nonneg hκ]
      exact add_le_add (mul_le_mul_of_nonneg_left he hκ) (hi.trans hib)
    _ = _ := by ring

/-- Graph node C3X-WL (L.214): the requested weighted slice integral is finite. -/
lemma intervalIntegrable_wl {H : ℝ × ℝ → ℝ} {ρ t : ℝ} (hρ : 0 < ρ)
    (hH : ContinuousOn H (sideTriangle (t-ρ) (2*ρ))) :
    IntervalIntegrable (fun σ => wlWeight ρ σ * sliceMax H ρ t σ) volume 0 ρ := by
  have hc : ContinuousOn (fun σ => sqrt (σ/ρ)*sliceMax H ρ t σ) (uIcc 0 ρ) := by
    rw [uIcc_of_le hρ.le]
    exact ((continuous_sqrt.comp (continuous_id.div_const ρ)).continuousOn).mul
      (continuousOn_sliceMax hρ.le hH)
  have hi : IntervalIntegrable (fun σ : ℝ => 2+(1/4)*(log (3*ρ)-log σ)) volume 0 ρ :=
    intervalIntegrable_const.add ((intervalIntegrable_const.sub intervalIntegrable_log').const_mul (1/4))
  apply (hi.mul_continuousOn hc).congr_uIoo
  intro σ hσ
  rw [uIoo_of_le hρ.le] at hσ
  change (2+(1/4)*(log (3*ρ)-log σ))*(sqrt (σ/ρ)*sliceMax H ρ t σ) =
    sqrt (σ/ρ)*(2+(1/4)*log (3*ρ/σ))*sliceMax H ρ t σ
  rw [log_div (by positivity : 3*ρ ≠ 0) hσ.1.ne']
  ring

/-- Graph node C3X-WL (L.218): the landed outer formulas are the actual
frozen within-domain partials, even when the output point is a vertex. -/
lemma sideS_partials {t₀ δ : ℝ} {H : ℝ × ℝ → ℝ}
    (hH : ContinuousOn H (sideTriangle t₀ δ)) {p : ℝ × ℝ}
    (hp : p ∈ sideTriangle t₀ δ) (hρ : 0 < p.1) :
    partialU (sideTriangle t₀ δ) (sideS H) p = sideSR H p ∧
    partialV (sideTriangle t₀ δ) (sideS H) p = sideST H p := by
  have hδ : 0 ≤ δ := by linarith [hp.2.1]
  let K : ℝ × ℝ → ℝ := fun q => H (sideProject t₀ δ q)
  have hK : Continuous K := hH.comp_continuous (continuous_sideProject t₀ δ)
    (fun q => sideProject_mem hδ q)
  have hKM : ∀ q, |K q| ≤ sideC0Norm t₀ δ H :=
    fun q => abs_le_sideC0Norm hH (sideProject_mem hδ q)
  have he : EqOn K H (sideTriangle t₀ δ) := fun q hq => by simp only [K,sideProject_eq_self hq]
  have hd := (hasFDerivAt_sideS_global hK hKM hρ).hasFDerivWithinAt
    (s := sideTriangle t₀ δ)
  have hd' := hd.congr (fun q hq => (sideS_congr he hq).symm) (sideS_congr he hp).symm
  have hdp := hd'.fderivWithin (uniqueDiffOn_sideTriangle (by linarith [hp.2.1]) p hp)
  simp only [partialU, partialV, hdp, sideDifferential_apply,
    one_mul, zero_mul, zero_add, add_zero, sideSR_congr he hp, sideST_congr he hp, and_self]

/-- Graph node C3X-WL (L.214): both S derivatives have the requested weighted L¹
bound for data continuous only on the closed sideways past Π(x). -/
theorem c3xWL_s {H : ℝ × ℝ → ℝ} {ρ t : ℝ} (hρ : 0 < ρ)
    (hH : ContinuousOn H (sideTriangle (t-ρ) (2*ρ))) :
    |partialV (sideTriangle (t-ρ) (2*ρ)) (sideS H) (ρ,t)| ≤
        ∫ σ in (0:ℝ)..ρ, wlWeight ρ σ*sliceMax H ρ t σ ∧
    |partialU (sideTriangle (t-ρ) (2*ρ)) (sideS H) (ρ,t)| ≤
        ∫ σ in (0:ℝ)..ρ, wlWeight ρ σ*sliceMax H ρ t σ := by
  have hx : (ρ,t) ∈ sideTriangle (t-ρ) (2*ρ) :=
    ⟨hρ.le,by linarith,by linarith,by linarith⟩
  have hm := intervalIntegrable_wl hρ hH
  have hp := sideS_partials hH hx hρ
  rw [hp.1,hp.2]
  have hweight (σ : ℝ) (hσ : σ ∈ Ioc 0 ρ) :
      |σ*sideWT H ρ σ t| ≤ wlWeight ρ σ*sliceMax H ρ t σ ∧
      |σ*sideWR1 H ρ σ t| ≤ wlWeight ρ σ*sliceMax H ρ t σ := by
    have hs := sliceMax_nonneg hH ⟨hσ.1.le,hσ.2⟩
    have hl : 0 ≤ log (3*ρ/σ) := log_nonneg ((one_le_div hσ.1).2 (by linarith [hσ.2]))
    have he := two_mul_sigma_sideKappa hρ hσ.1
    have hT := mul_le_mul_of_nonneg_left (abs_sideWT_le_slice hH hσ.1 hσ.2) hσ.1.le
    have hR := mul_le_mul_of_nonneg_left (abs_sideWR_le_slice hH hσ.1 hσ.2) hσ.1.le
    rw [sideWR1_eq hσ.1 hσ.2 H]
    simp only [abs_mul,abs_of_pos hσ.1]
    constructor
    · calc
        _ ≤ (2*σ*sideKappa ρ σ)*2*sliceMax H ρ t σ := by
          convert hT using 1
          ring
        _ = sqrt (σ/ρ)*2*sliceMax H ρ t σ := by rw [he]
        _ ≤ _ := by unfold wlWeight; nlinarith [mul_nonneg (sqrt_nonneg (σ/ρ)) hs]
    · calc
        _ ≤ (2*σ*sideKappa ρ σ)*((3/2)+(1/4)*log (3*ρ/σ))*sliceMax H ρ t σ := by
          convert hR using 1
          ring
        _ = sqrt (σ/ρ)*((3/2)+(1/4)*log (3*ρ/σ))*sliceMax H ρ t σ := by rw [he]
        _ ≤ _ := by unfold wlWeight; nlinarith [mul_nonneg (sqrt_nonneg (σ/ρ)) hs]
  constructor
  · simpa only [sideST, Real.norm_eq_abs] using
      intervalIntegral.norm_integral_le_of_norm_le (f := fun σ => σ*sideWT H ρ σ t) hρ.le
        (Eventually.of_forall fun σ hσ => by simpa only [Real.norm_eq_abs] using (hweight σ hσ).1) hm
  · simpa only [sideSR, Real.norm_eq_abs] using
      intervalIntegral.norm_integral_le_of_norm_le (f := fun σ => σ*sideWR1 H ρ σ t) hρ.le
        (Eventually.of_forall fun σ hσ => by simpa only [Real.norm_eq_abs] using (hweight σ hσ).2) hm

/-- Graph node C3X-WL: all four weighted L¹ estimates,
with the source slice maximum and no differentiability hypothesis on H. -/
theorem c3xWL_weightedL1_pos {H : ℝ × ℝ → ℝ} {ρ t : ℝ} (hρ : 0 < ρ)
    (hH : ContinuousOn H (sideTriangle (t-ρ) (2*ρ))) :
    (|partialV (sideTriangle (t-ρ) (2*ρ)) (sideS H) (ρ,t)| ≤
        ∫ σ in (0:ℝ)..ρ, wlWeight ρ σ*sliceMax H ρ t σ) ∧
    (|partialU (sideTriangle (t-ρ) (2*ρ)) (sideS H) (ρ,t)| ≤
        ∫ σ in (0:ℝ)..ρ, wlWeight ρ σ*sliceMax H ρ t σ) ∧
    (|partialV (sideTriangle (t-ρ) (2*ρ)) (sideD H) (ρ,t)| ≤
        ∫ σ in (0:ℝ)..ρ, sliceMax H ρ t σ) ∧
    (|partialU (sideTriangle (t-ρ) (2*ρ)) (sideD H) (ρ,t)| ≤
        ∫ σ in (0:ℝ)..ρ, sliceMax H ρ t σ) := by
  exact ⟨(c3xWL_s hρ hH).1,(c3xWL_s hρ hH).2,(c3xWL_d hρ hH).2,(c3xWL_d hρ hH).1⟩

/-- Graph node C3X-WL: all four weighted L¹ estimates,
with the source slice maximum and no differentiability hypothesis on H. -/
theorem c3xWL_weightedL1 {H : ℝ × ℝ → ℝ} {ρ t : ℝ} (hρ : 0 ≤ ρ)
    (hH : ContinuousOn H (sideTriangle (t-ρ) (2*ρ))) :
    (|partialV (sideTriangle (t-ρ) (2*ρ)) (sideS H) (ρ,t)| ≤
        ∫ σ in (0:ℝ)..ρ, wlWeight ρ σ*sliceMax H ρ t σ) ∧
    (|partialU (sideTriangle (t-ρ) (2*ρ)) (sideS H) (ρ,t)| ≤
        ∫ σ in (0:ℝ)..ρ, wlWeight ρ σ*sliceMax H ρ t σ) ∧
    (|partialV (sideTriangle (t-ρ) (2*ρ)) (sideD H) (ρ,t)| ≤
        ∫ σ in (0:ℝ)..ρ, sliceMax H ρ t σ) ∧
    (|partialU (sideTriangle (t-ρ) (2*ρ)) (sideD H) (ρ,t)| ≤
        ∫ σ in (0:ℝ)..ρ, sliceMax H ρ t σ) := by
  rcases hρ.eq_or_lt with hρ | hρ
  · subst ρ
    have he : sideTriangle (t-0) (2*0) = {((0:ℝ),t)} := by
      ext q
      simp only [sideTriangle,mem_ofPred_eq,mem_singleton_iff,sub_zero,mul_zero]
      constructor
      · intro h
        apply Prod.ext <;> dsimp <;> linarith [h.1,h.2.1,h.2.2.1,h.2.2.2]
      · rintro rfl
        exact ⟨by simp,by simp,by simp,by simp⟩
    have ha : ¬AccPt ((0:ℝ),t) (𝓟 {((0:ℝ),t)}) :=
      fun h => (finite_singleton ((0:ℝ),t)).not_infinite (Set.Infinite.of_accPt h)
    have hz (f : ℝ × ℝ → ℝ) : fderivWithin ℝ f {((0:ℝ),t)} (0,t) = 0 :=
      fderivWithin_zero_of_not_accPt ha
    simp only [partialU,partialV,he,hz,zero_apply,abs_zero,
      intervalIntegral.integral_same,le_refl,and_self]
  · exact c3xWL_weightedL1_pos hρ hH

end CriticalCollapse.SideS3
