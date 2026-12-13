module

public import CriticalCollapse.Proofs.Mgv242.Bounds
public import CriticalCollapse.Proofs.BpMon4.GT08
public import CriticalCollapse.Proofs.Gt06b.GT06

@[expose] public section
namespace CriticalCollapse.MgEndB
open Set Mg155 Cont180 Mgv242

/-- Geometric step for MG-MODEL-BOUNDS:
the model lapse divided by the outgoing radius derivative is at most
`2/δ` throughout the first-singularity triangle. -/
theorem model_lapse_ratio {k : ℕ} {Λ R ρ₀ a : ℝ} {d : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (hd : IsDevelopment k Λ R d D Ω r φ)
    (hρ : ρ₀ ∈ Ioc 0 R) (hm : Elem.dataMass Λ R d ρ₀ < 1)
    (ha : 0 < a) (haρ : a ≤ 2 * ρ₀) (hDp : deltaP a ⊆ D)
    {p : ℝ × ℝ} (hp : p ∈ deltaP a) :
    Ω p / partialV D r p ≤ 2 / (1 - Elem.dataMass Λ R d ρ₀) := by
  let δ := 1 - Elem.dataMass Λ R d ρ₀
  have hv : ∀ q ∈ deltaP a, 0 < partialV D r q := fun q hq =>
    ((mgReg_regularRegion hΛ hd hρ hm).2.2 q (hDp hq)
      ((mem_deltaP_iff.mp hq).2.2.1.trans haρ)).1
  obtain ⟨_,_,_,_,_,_,hAS⟩ := bondi_ctx hΛ hd ha hDp hv
  have hc := (mgBondiGauge hΛ hd ha hDp hv).1 p.1 (fst_mem_Ico hp)
  have hg := (mgGeom_noC3 hΛ hρ hm hd ha hDp hv p hp
    ((mem_deltaP_iff.mp hp).2.2.1.trans haρ)).2.2.1.2
  rw [val_gam hΛ hd ha hDp hv hp,(hAS p hp).1] at hg
  have hc0 : 0 < bondiC D r p := by simpa only [bondiC] using hc.2.1
  have hc1 : bondiC D r p ≤ 1 := by simpa only [bondiC] using hc.2.2
  have hδ := (mgReg_regularRegion hΛ hd hρ hm).1
  have hO := hd.2.2.2.2.2.1.2.2.2.2.2.1 p (hDp hp)
  have hA := hv p hp
  have h1 : Ω p ≤ (2 / δ) * (bondiC D r p * partialV D r p) :=
    (div_le_iff₀ (mul_pos hc0 hA)).mp hg
  have h2 : (2 / δ) * (bondiC D r p * partialV D r p) ≤
      (2 / δ) * partialV D r p := by
    gcongr
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hc1 hA.le
  exact (div_le_iff₀ hA).mpr (h1.trans h2)

/-- Geometric step for MG-MODEL-BOUNDS:
integrate the logarithmic incoming radius equation from the actual data
cone. The lower constant is exactly `exp(-2|Λ|R²/δ)/2`. -/
theorem model_radius_lower {k : ℕ} {Λ R ρ₀ a : ℝ} {d : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (hd : IsDevelopment k Λ R d D Ω r φ)
    (hρ : ρ₀ ∈ Ioc 0 R) (hm : Elem.dataMass Λ R d ρ₀ < 1)
    (ha : 0 < a) (haρ : a ≤ 2 * ρ₀) (hDp : deltaP a ⊆ D) :
    ∀ p ∈ deltaP a,
      (1 / 2 : ℝ) * Real.exp (-2 * |Λ| * R ^ 2 /
        (1 - Elem.dataMass Λ R d ρ₀)) ≤ partialV D r p := by
  let δ := 1 - Elem.dataMass Λ R d ρ₀
  have hδ : 0 < δ := (mgReg_regularRegion hΛ hd hρ hm).1
  have hR : 0 < R := hd.1
  have hv : ∀ q ∈ deltaP a, 0 < partialV D r q := fun q hq =>
    ((mgReg_regularRegion hΛ hd hρ hm).2.2 q (hDp hq)
      ((mem_deltaP_iff.mp hq).2.2.1.trans haρ)).1
  intro p hp
  have hpm := mem_deltaP_iff.mp hp
  have hseg : MapsTo (fun t : ℝ => (t,p.2)) (Icc 0 p.1) (deltaP a) :=
    fun t ht => mem_deltaP_iff.mpr ⟨ht.1,ht.2.trans hpm.2.1,
      hpm.2.2.1,ht.2.trans_lt hpm.2.2.2⟩
  let c := |Λ| * R / δ
  have hc : 0 ≤ c := by dsimp only [c]; positivity
  have hmono : MonotoneOn (fun t => Real.log (partialV D r (t,p.2)) + c * t)
      (Icc 0 p.1) := by
    apply mono_convex' (convex_Icc 0 p.1)
    intro t ht
    have htP := hseg ht
    have htD := hDp htP
    have hA := hv _ htP
    have hsol := hd.2.2.2.2.2.1
    have hr3 : ContDiffOn ℝ 3 r D := hsol.2.2.2.1.of_le (by
      have hk := hsol.1
      norm_cast at hk ⊢
      omega)
    have hAd : DifferentiableWithinAt ℝ (partialV D r) D (t,p.2) :=
      (DoubleNull.contDiffOn_partialV (n := 1) (hr3.of_le (by norm_num))
        hsol.2.1).differentiableOn (by norm_num) _ htD
    have hder := (line_deriv_u hAd (fun s hs => hDp (hseg hs))).log hA.ne'
    have hder' := hder.add ((hasDerivWithinAt_id t (Icc 0 p.1)).const_mul c)
    refine ⟨partialU D (partialV D r) (t,p.2) / partialV D r (t,p.2) + c,
      by convert hder' using 1 <;> first | rfl | simp only [mul_one],?_⟩
    have hmix := (BpMon4.gt08_radiusMixedEquation hd hΛ htD).1
    have hratio := model_lapse_ratio hΛ hd hρ hm ha haρ hDp htP
    have hrad := BpMon4.gt08_radiusFlatBound hd hΛ htD
    have hrR : r (t,p.2) ≤ R := by
      have hvR : p.2 ≤ 2 * R := hpm.2.2.1.trans (haρ.trans (by linarith only [hρ.2]))
      linarith only [hrad.2,ht.1,hvR]
    have hratio0 : 0 ≤ Ω (t,p.2) / partialV D r (t,p.2) :=
      div_nonneg (hsol.2.2.2.2.2.1 _ htD).le hA.le
    have hprod : Ω (t,p.2) / partialV D r (t,p.2) * r (t,p.2) ≤
        (2 / δ) * R := mul_le_mul hratio hrR hrad.1 (by positivity)
    rw [hmix]
    have he : Λ * Ω (t,p.2) * r (t,p.2) / 2 / partialV D r (t,p.2) =
        -(|Λ| / 2) * (Ω (t,p.2) / partialV D r (t,p.2) * r (t,p.2)) := by
      rw [abs_of_neg hΛ]
      ring
    rw [he]
    have hh := mul_le_mul_of_nonneg_left hprod (div_nonneg (abs_nonneg Λ) (by norm_num : (0:ℝ)≤2))
    dsimp only [c]
    have he2 : |Λ| / 2 * (2 / δ * R) = |Λ| * R / δ := by ring
    rw [he2] at hh
    linarith only [hh]
  have hlog := hmono ⟨le_rfl,hpm.1⟩ ⟨hpm.1,le_rfl⟩ hpm.1
  have hv0 : partialV D r (0,p.2) = 1/2 :=
    Gt06b.gt06_coneRadiusDerivative hd ⟨hpm.1.trans hpm.2.1,
      hpm.2.2.1.trans (haρ.trans (by linarith only [hρ.2]))⟩
  dsimp only at hlog
  rw [hv0,mul_zero,add_zero] at hlog
  have huR : p.1 ≤ 2 * R := hpm.2.1.trans
    (hpm.2.2.1.trans (haρ.trans (by linarith only [hρ.2])))
  have hct : c * p.1 ≤ 2 * |Λ| * R ^ 2 / δ := by
    have := mul_le_mul_of_nonneg_left huR hc
    convert this using 1
    dsimp only [c]
    ring
  have hl : Real.log (1/2 : ℝ) - 2 * |Λ| * R ^ 2 / δ ≤
      Real.log (partialV D r p) := by linarith only [hlog,hct]
  have he := Real.exp_le_exp.mpr hl
  rw [Real.exp_sub,Real.exp_log (by norm_num : (0:ℝ)<1/2),
    Real.exp_log (hv p hp)] at he
  have heq : -2 * |Λ| * R ^ 2 / (1 - Elem.dataMass Λ R d ρ₀) =
      -(2 * |Λ| * R ^ 2 / δ) := by dsimp only [δ]; ring
  rw [heq,Real.exp_neg]
  simpa only [div_eq_mul_inv] using he

/-- Geometric clauses of MG-MODEL-BOUNDS,
on the full first-singularity triangle. All constants are source constants;
in particular no late-cone scalar bound enters these four estimates. -/
theorem model_geometry_triangle {k : ℕ} {Λ R ρ₀ a : ℝ} {d : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (hd : IsDevelopment k Λ R d D Ω r φ)
    (hρ : ρ₀ ∈ Ioc 0 R) (hm : Elem.dataMass Λ R d ρ₀ < 1)
    (ha : 0 < a) (haρ : a ≤ 2 * ρ₀) (hDp : deltaP a ⊆ D) :
    let δ := 1 - Elem.dataMass Λ R d ρ₀
    let cv := (1 / 2 : ℝ) * Real.exp (-2 * |Λ| * R ^ 2 / δ)
    ∀ p ∈ deltaP a,
      cv ≤ partialV D r p ∧ partialV D r p ≤ 1 / 2 ∧
      2 * cv ≤ derivWithin (uB D r) (Ico 0 a) p.1 ∧
      derivWithin (uB D r) (Ico 0 a) p.1 ≤ 1 ∧
      4 * cv ^ 2 ≤ Ω p ∧ Ω p ≤ 1 / δ ∧
      cv ≤ -partialU D r p ∧ -partialU D r p ≤ (1 + |Λ| * R ^ 2 / δ) / 2 := by
  intro δ cv
  have hδ : 0 < δ := (mgReg_regularRegion hΛ hd hρ hm).1
  have hcv : 0 < cv := mul_pos (by norm_num) (Real.exp_pos _)
  have hv : ∀ q ∈ deltaP a, 0 < partialV D r q := fun q hq =>
    ((mgReg_regularRegion hΛ hd hρ hm).2.2 q (hDp hq)
      ((mem_deltaP_iff.mp hq).2.2.1.trans haρ)).1
  have hAl := model_radius_lower hΛ hd hρ hm ha haρ hDp
  obtain ⟨_,_,_,_,_,_,hAS⟩ := bondi_ctx hΛ hd ha hDp hv
  intro p hp
  let c := bondiC D r p
  let A := partialV D r p
  let gam := bondiGam D Ω r a (chartMap (uB D r) r p)
  let gb := bondiGamBar D r a (chartMap (uB D r) r p)
  have hA0 : 0 < A := hv p hp
  have hAlo : cv ≤ A := hAl p hp
  have hAhi : A ≤ 1 / 2 := BpMon4.gt08_dvRadiusHalf hd hΛ (hDp hp)
  have hClo : 2 * cv ≤ c := by
    have hh := hAl (p.1,p.1) (diag_mem_deltaP (fst_mem_Ico hp))
    change cv ≤ partialV D r (p.1,p.1) at hh
    dsimp only [c,bondiC]
    linarith only [hh]
  have hgauge := (mgBondiGauge hΛ hd ha hDp hv).1 p.1 (fst_mem_Ico hp)
  have hCpos : 0 < c := by simpa only [c,bondiC] using hgauge.2.1
  have hChi : c ≤ 1 := by simpa only [c,bondiC] using hgauge.2.2
  have hCd : derivWithin (uB D r) (Ico 0 a) p.1 = c :=
    hgauge.1.derivWithin ((uniqueDiffOn_Ico 0 a) p.1 (fst_mem_Ico hp))
  have hg := mgGeom_noC3 hΛ hρ hm hd ha hDp hv p hp
    ((mem_deltaP_iff.mp hp).2.2.1.trans haρ)
  have hgamlo : 2 ≤ gam := hg.2.2.1.1
  have hgamhi : gam ≤ 2 / δ := hg.2.2.1.2
  have hgblo : 1 ≤ gb := hg.2.1.1
  have hgbhi : gb ≤ 1 + |Λ| * R ^ 2 / δ := by
    have hflat := BpMon4.gt08_radiusFlatBound hd hΛ (hDp hp)
    have hpm := mem_deltaP_iff.mp hp
    have hpR : p.2 ≤ 2 * R := hpm.2.2.1.trans (haρ.trans (by linarith only [hρ.2]))
    have hrR : r p ≤ R := by linarith only [hflat.2,hpm.1,hpR]
    have hh : gb ≤ 1 + |Λ| * r p ^ 2 / δ := hg.2.1.2
    exact hh.trans (by gcongr; exact hflat.1)
  have hOid : Ω p = c * A * gam := by
    have he := val_gam hΛ hd ha hDp hv hp
    rw [(hAS p hp).1] at he
    have hh := (div_eq_iff (mul_ne_zero hCpos.ne' hA0.ne')).mp he.symm
    calc Ω p = gam * (c * A) := hh
      _ = c * A * gam := by ring
  have hUid : -partialU D r p = c * gb / 2 := by
    have he := val_gb hΛ hd ha hDp hv hp
    rw [(hAS p hp).2.1] at he
    have he' := (div_eq_iff hCpos.ne').mp he.symm
    change -2 * partialU D r p = gb * c at he'
    linarith only [he']
  have hprodlo : 2 * cv * cv ≤ c * A :=
    mul_le_mul hClo hAlo hcv.le hCpos.le
  have hprodhi : c * A ≤ 1 / 2 := by
    have := mul_le_mul hChi hAhi hA0.le (by norm_num : (0:ℝ)≤1)
    simpa only [one_mul] using this
  have hOlo : 4 * cv ^ 2 ≤ Ω p := by
    rw [hOid]
    have hh := mul_le_mul hprodlo hgamlo (by norm_num : (0:ℝ)≤2) (mul_nonneg hCpos.le hA0.le)
    nlinarith only [hh]
  have hOhi : Ω p ≤ 1 / δ := by
    rw [hOid]
    have hh := mul_le_mul hprodhi hgamhi (by linarith only [hgamlo]) (by norm_num : (0:ℝ)≤1/2)
    convert hh using 1
    ring
  have hUlo : cv ≤ -partialU D r p := by
    rw [hUid]
    have hh := mul_le_mul hClo hgblo (by norm_num : (0:ℝ)≤1) hCpos.le
    nlinarith only [hh]
  have hUhi : -partialU D r p ≤ (1 + |Λ| * R ^ 2 / δ) / 2 := by
    rw [hUid]
    have hh := mul_le_mul_of_nonneg_right hChi (by linarith only [hgblo])
    linarith only [hh,hgbhi]
  rw [hCd]
  exact ⟨hAlo,hAhi,hClo,hChi,hOlo,hOhi,hUlo,hUhi⟩

end CriticalCollapse.MgEndB
