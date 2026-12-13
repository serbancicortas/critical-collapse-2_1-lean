module

public import CriticalCollapse.Proofs.Skel.RM61
public import CriticalCollapse.Proofs.Skel.BD_GBAR
public import CriticalCollapse.Proofs.Skel.EXT_BOOT
public import CriticalCollapse.Proofs.Skel.RM61_omega
public import CriticalCollapse.Proofs.CondRM61.Gamma
public import CriticalCollapse.Proofs.Defs170.BondiCoordinates
public import CriticalCollapse.Proofs.Gt36.BondiFields
public import CriticalCollapse.Proofs.Prio11.CornerPhysicalStrip

@[expose] public section

namespace CriticalCollapse.Cond

open Set Elem

set_option autoImplicit false

private theorem radius_trace {D : Set (ℝ × ℝ)} {r : ℝ × ℝ → ℝ} {a b : ℝ}
    (hr : DifferentiableOn ℝ r D)
    (hline : ∀ t ∈ Icc a b, (t, 0) ∈ D) {t : ℝ} (ht : t ∈ Icc a b) :
    HasDerivWithinAt (fun s => r (s, 0)) (partialU D r (t, 0)) (Icc a b) t := by
  have hp : HasDerivWithinAt (fun s : ℝ => ((s, 0) : ℝ × ℝ)) (1, 0) (Icc a b) t :=
    (hasDerivWithinAt_id t (Icc a b)).prodMk (hasDerivWithinAt_const t (Icc a b) (0 : ℝ))
  simpa only [partialU, Function.comp_def] using
    (hr (t, 0) (hline t ht)).hasFDerivWithinAt.comp_hasDerivWithinAt t hp hline

private theorem radius_difference {a b η ε CD : ℝ} {D D₂ : Set (ℝ × ℝ)}
    {r r₂ : ℝ × ℝ → ℝ}
    (hb : b < 0) (hη : η ≤ 2) (hCD : 0 ≤ CD) (hε : 0 ≤ ε)
    (hD : ∀ t ∈ Icc a b, (t, 0) ∈ D) (hD₂ : ∀ t ∈ Icc a b, (t, 0) ∈ D₂)
    (hr : DifferentiableOn ℝ r D) (hr₂ : DifferentiableOn ℝ r₂ D₂)
    (hcorner : r₂ (b, 0) = r (b, 0))
    (hdiff : ∀ t ∈ Icc a b,
      |Gt36.bondiGammabar D₂ r₂ (t, 0) - Gt36.bondiGammabar D r (t, 0)| ≤
        CD * ε * |t|^(2 - η)) {u : ℝ} (hu : u ∈ Icc a b) :
    |r₂ (u, 0) - r (u, 0)| ≤ CD * ε * |u|^(3 - η) := by
  have hneg : u < 0 := hu.2.trans_lt hb
  have hsub : Icc u b ⊆ Icc a b := Icc_subset_Icc hu.1 le_rfl
  have hd (t : ℝ) (ht : t ∈ Icc u b) :
      HasDerivWithinAt (fun s => r₂ (s, 0) - r (s, 0))
        (partialU D₂ r₂ (t, 0) - partialU D r (t, 0)) (Icc u b) t :=
    (radius_trace hr₂ (fun s hs => hD₂ s (hsub hs)) ht).sub
      (radius_trace hr (fun s hs => hD s (hsub hs)) ht)
  have hbound (t : ℝ) (ht : t ∈ Icc u b) :
      ‖partialU D₂ r₂ (t, 0) - partialU D r (t, 0)‖ ≤ CD * ε * |u|^(2 - η) := by
    have ht0 := ht.2.trans_lt hb
    have habs : |t| ≤ |u| := by rw [abs_of_neg ht0, abs_of_neg hneg]; exact neg_le_neg ht.1
    have hpow := Real.rpow_le_rpow (abs_nonneg _) habs (sub_nonneg.mpr hη)
    have hg := hdiff t (hsub ht)
    unfold Gt36.bondiGammabar at hg
    rw [show -2 * partialU D₂ r₂ (t, 0) - -2 * partialU D r (t, 0) =
      -2 * (partialU D₂ r₂ (t, 0) - partialU D r (t, 0)) by ring, abs_mul] at hg
    norm_num at hg
    rw [Real.norm_eq_abs]
    exact (by linarith only [hg, abs_nonneg (partialU D₂ r₂ (t, 0) - partialU D r (t, 0))] :
      |partialU D₂ r₂ (t, 0) - partialU D r (t, 0)| ≤ CD * ε * |t|^(2 - η)).trans
        (mul_le_mul_of_nonneg_left hpow (mul_nonneg hCD hε))
  have hm := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hd hbound (convex_Icc u b)
    (show b ∈ Icc u b from ⟨hu.2, le_rfl⟩) (show u ∈ Icc u b from ⟨le_rfl, hu.2⟩)
  rw [hcorner, sub_self, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at hm
  have hu0 := abs_pos.mpr hneg.ne
  have hdist : |u - b| ≤ |u| := by
    rw [abs_of_nonpos (sub_nonpos.mpr hu.2), abs_of_neg hneg]
    linarith
  calc
    _ ≤ _ := hm
    _ ≤ CD * ε * |u|^(2 - η) * |u| := mul_le_mul_of_nonneg_left hdist (by positivity)
    _ = _ := by rw [show 3 - η = (2 - η) + 1 by ring, Real.rpow_add hu0, Real.rpow_one]; ring

set_option linter.unusedVariables false in
/-- The four C¹ differences on the second strip's zero edge.
The target gives the zero-edge comparisons supplied upstream by BD-GBAR,
EXT-BOOT and RM61-omega. The predecessor arguments preserve the audited interface. -/
theorem RM61_of_skel (h_BD_GBAR : CriticalCollapse.Skel.BD_GBAR)
    (h_EXT_BOOT : CriticalCollapse.Skel.EXT_BOOT)
    (h_RM61_omega : CriticalCollapse.Skel.RM61_omega) : CriticalCollapse.Skel.RM61 := by
  unfold Skel.RM61
  intro n hn Λ _hΛ c q α β κ η hη CE _hCE CS hCS CD hCD CBoot hCBoot
    Cω _hCω Cη hCη A κJ κ₁
  have hCS0 : 0 < CS := zero_lt_one.trans_le hCS
  have hq : q ≤ 1 := (b0Par_c_sq_mem n hn).1.2.le
  have hη2 : η ≤ 2 := by
    have hgap := (b0Par_two_sub_alpha n hn).2.2
    exact (hη.2.trans_lt (by linarith only [hgap])).le
  let B := CD + CS * Cη + CBoot + CS
  let G := 4 * CS^5 + 2 * CS^7
  let C := CD + CBoot + G * B
  have hB : 0 < B := by dsimp [B]; positivity
  have hG : 0 < G := by dsimp [G]; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  have hCDC : CD ≤ C := by dsimp [C]; linarith only [hCBoot, mul_nonneg hG.le hB.le]
  have hBC : CBoot ≤ C := by dsimp [C]; linarith only [hCD, mul_nonneg hG.le hB.le]
  have hGC : G * B ≤ C := by dsimp [C]; linarith only [hCD, hCBoot]
  refine ⟨1, zero_lt_one, le_rfl, C, hC, ?_⟩
  intro uIn₀ huIn₀ V₀ hV₀ Ω r φ DB D _hDB _hcenter hsol VSharp VFlat r₀ rIn _hrIn
    uIn huIn _hrmatch ε hε b Vε old γ χ VEnd I K _hIn hb hVε _hEnd
    D₂ Ω₂ r₂ φ₂ hsol₂ hstrip ΩE rE φE _hExt hcorner hglue hgb hlog hboot
    size hsize γB γ₂ u hu x
  have he := hε.1
  have hx : 0 < x := abs_pos.mpr (hu.2.trans_lt hb).ne
  have hx1 : x ≤ 1 := by
    change |u| ≤ 1
    rw [abs_of_neg (hu.2.trans_lt hb)]
    have hlu : -(1 : ℝ) ≤ u := huIn₀.1.trans (huIn.1.trans hu.1)
    simpa only [neg_neg] using neg_le_neg hlu
  have hline (t : ℝ) (ht : t ∈ I) : (t, 0) ∈ D :=
    ⟨⟨huIn.1.trans ht.1, ht.2.trans_lt hb⟩, ⟨le_rfl, hV₀.1.le⟩⟩
  have hline₂ (t : ℝ) (ht : t ∈ I) : (t, 0) ∈ D₂ :=
    hstrip ⟨ht, ⟨hVε.le, le_rfl⟩⟩
  have hgammabar (t : ℝ) (ht : t ∈ I) :
      |Gt36.bondiGammabar D₂ r₂ (t, 0) - Gt36.bondiGammabar D r (t, 0)| ≤
        CD * ε * |t|^(2 - η) := by
    obtain ⟨h, heq⟩ := hgb t ht
    rwa [heq] at h
  have hR := radius_difference hb hη2 hCD.le he.le hline hline₂
    (hsol.2.2.2.1.differentiableOn (by norm_num)) (hsol₂.2.2.2.1.differentiableOn (by norm_num))
    hcorner hgammabar hu
  obtain ⟨_, hVr, hVφ, _⟩ := hglue u hu
  have hF := (hboot u hu).1
  have hP := (hboot u hu).2
  rw [hVφ] at hF
  rw [hVr] at hP
  have hwiden {a a' : ℝ} (h : a' ≤ a) : x^a ≤ x^a' :=
    Real.rpow_le_rpow_of_exponent_ge hx hx1 h
  refine ⟨hR.trans ?_, hP.trans ?_, hF.trans ?_, ?_⟩
  · exact mul_le_mul (mul_le_mul_of_nonneg_right hCDC he.le)
      (hwiden (by linarith only [hq])) (by positivity) (by positivity)
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hBC he.le) (by positivity)
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hBC he.le) (by positivity)
  obtain ⟨⟨hr₀, hrS, hv₀, _, hΩS, hφS⟩, ⟨hr₂₀, hr₂S, hv₂₀, _, hΩ₂S, hφ₂S⟩⟩ := hsize u hu
  have hΩ := hsol.2.2.2.2.2.1 (u, 0) (hline u hu)
  have hΩ₂ := hsol₂.2.2.2.2.2.1 (u, 0) (hline₂ u hu)
  have hv : 0 < partialV D r (u, 0) :=
    (div_pos (Real.rpow_pos_of_pos hx _) hCS0).trans_le hv₀
  have hv₂ : 0 < partialV D₂ r₂ (u, 0) :=
    (div_pos (Real.rpow_pos_of_pos hx _) hCS0).trans_le hv₂₀
  have hrs : |r (u, 0)| ≤ CS * x := by
    rw [abs_of_pos ((div_pos hx hCS0).trans_le hr₀)]
    exact hrS
  have hr₂s : |r₂ (u, 0)| ≤ CS * x := by
    rw [abs_of_pos ((div_pos hx hCS0).trans_le hr₂₀)]
    exact hr₂S
  have hO : |Ω₂ (u, 0) - Ω (u, 0)| ≤ CS * Cη * ε * x^(q - η) := by
    obtain ⟨h₁, h₂⟩ := hlog u hu
    calc
      _ ≤ (CS * x^q) * |Real.log (Ω₂ (u, 0)) - Real.log (Ω (u, 0))| :=
        rm61_abs_sub_le_of_log_sub hΩ₂ hΩ hΩ₂S hΩS
      _ ≤ (CS * x^q) * (Cη * ε * x^(-η)) :=
        mul_le_mul_of_nonneg_left (h₁.trans h₂) (by positivity)
      _ = _ := by rw [show q - η = q + -η by ring, Real.rpow_add hx]; ring
  have hF' : |partialV D₂ φ₂ (u, 0) - partialV D φ (u, 0)| ≤
      (CBoot + CS) * ε * x^(β - η) := by
    let f := partialV D φ (u, 0)
    let f₂ := partialV D₂ φ₂ (u, 0)
    change |f₂ - f| ≤ _
    have hεf : |-(ε * f)| ≤ CS * ε * x^(β - η) := by
      rw [abs_neg, abs_mul, abs_of_pos he]
      calc
        _ ≤ ε * (CS * x^β) := mul_le_mul_of_nonneg_left hφS he.le
        _ = CS * ε * x^β := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (hwiden (by linarith only [hη.1])) (by positivity)
    rw [show f₂ - f = (f₂ - (1 - ε) * f) + -(ε * f) by ring]
    calc
      _ ≤ |f₂ - (1 - ε) * f| + |-(ε * f)| := abs_add_le _ _
      _ ≤ _ := (add_le_add hF hεf).trans_eq (by ring)
  have absorb {z a m : ℝ} (hm : m ≤ B) (hz : |z| ≤ m * ε * x^(a - η)) :
      |z| ≤ x^a * (B * ε * x^(-η)) := by
    calc
      _ ≤ B * ε * x^(a - η) := hz.trans (by gcongr)
      _ = _ := by rw [show a - η = a + -η by ring, Real.rpow_add hx]; ring
  have hR' : |r₂ (u, 0) - r (u, 0)| ≤ CD * ε * x^(1 - η) :=
    hR.trans (mul_le_mul_of_nonneg_left (hwiden (by linarith)) (by positivity))
  have hGamma := rm61_gamma_estimate hx hCS0
    (by simpa only [abs_of_pos hΩ] using hΩS) hrs hr₂s
    hφS hφ₂S hv₀ hv₂₀
    (absorb (by dsimp [B]; linarith only [hCD, hCBoot, hCS]) hO)
    (by simpa only [Real.rpow_one] using
      absorb (by dsimp [B]; linarith only [hCBoot, hCS, mul_nonneg hCS0.le hCη.le]) hR')
    (absorb (by dsimp [B]; linarith only [hCD, mul_nonneg hCS0.le hCη.le]) hF')
    (absorb (by dsimp [B]; linarith only [hCD, hCS, mul_nonneg hCS0.le hCη.le]) hP)
  change |partialV D₂ (Model2.renormLapse D₂ Ω₂ r₂) (u, 0) -
      partialV D (Model2.renormLapse D Ω r) (u, 0)| ≤ _
  rw [rm61_partialV_renormLapse hsol₂ (hline₂ u hu) hv₂,
    rm61_partialV_renormLapse hsol (hline u hu) hv]
  calc
    _ ≤ x^(q - 1) * (G * (B * ε * x^(-η))) := hGamma
    _ = (G * B) * ε * x^(q - 1 - η) := by
      rw [show q - 1 - η = (q - 1) + -η by ring, Real.rpow_add hx]
      ring
    _ ≤ _ := by gcongr

end CriticalCollapse.Cond
