module

public import CriticalCollapse.Proofs.MgEndB.IncomingVariation
public import CriticalCollapse.Proofs.MgEndB.IncomingDerivative
public import CriticalCollapse.Proofs.MgEndB.HolderModel

@[expose] public section
namespace CriticalCollapse.MgEndB
open Set MeasureTheory Mg155 Cont180 Mgd230 Mgv242 Mgh2292 Mgp282

/-- Graph node MG-CENTRE-VALUE (MASS-GAP L703–718): the complete
Holder predecessor and inherited Ψ bound imply the literal source centre
supremum estimate. Direct incoming integration of ∂uX=∂rw gives a stronger
bound than the source absorption argument, with no centre supremum premise. -/
theorem mgCentreValue_of_holder {k : ℕ} {Λ R ρ₀ a u₀ Kψ A : ℝ} {d : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (hd : IsDevelopment k Λ R d D Ω r φ)
    (hρ : ρ₀ ∈ Ioc 0 R) (hm : Elem.dataMass Λ R d ρ₀ < 1)
    (hu : u₀ ∈ Ico 0 a) (haρ : a ≤ 2 * ρ₀) (hDp : deltaP a ⊆ D)
    (hK : 0 ≤ Kψ) (hA : 0 ≤ A)
    (hwr : ∀ q ∈ bondiDomain D r u₀ a, 0 < q.2 →
      |partialV (bondiImage D r a) (bondiW D r φ a) q| ≤ Kψ * q.2 ^ (-1 + (1/100 : ℝ) / 2)) :
    let δ := 1 - Elem.dataMass Λ R d ρ₀
    let σ : ℝ := 1 / 100
    let X := bondiX D r φ a
    let w := bondiW D r φ a
    let gb := bondiGamBar D r a
    let U := bondiImage D r a
    let rs := r (u₀,a)
    let X₀ := sSup ((fun y => |X (uB D r u₀,y)|) '' Icc 0 rs)
    let H : ℝ → ℝ := fun y => (6 * Kψ / σ) * y ^ (σ / 2) + (2 * |Λ| * A / δ) * y
    let Mstar := 2 * X₀ + H rs + (1002/1000 : ℝ) *
      (24 * Kψ * rs ^ (σ / 2) / σ ^ 2 + 4 * |Λ| * A * rs / δ)
    ∀ (hMGHolder : ∀ t ∈ Ico u₀ a, ∀ b ∈ Icc 0 (r (t,a)),
      let s := uB D r t
      |w (s,b) - w (s,0)| ≤ (2 * Kψ / σ) * b ^ (σ / 2) ∧
      |w (s,b) - gb (s,b) * X (s,b)| ≤ Kψ * b ^ (σ / 2) ∧
      (0 < b → |partialV U X (s,b)| ≤ 3 * Kψ * b ^ (-1 + σ / 2) + 2 * |Λ| * A / δ) ∧
      |X (s,b) - X (s,0)| ≤ H b ∧ X (s,0) = w (s,0)),
    ∀ u ∈ Ico u₀ a, sSup ((fun s => |X (uB D r s,0)|) '' Icc u₀ u) ≤ Mstar := by
  intro δ σ X w gb U rs X₀ H Mstar hMGHolder
  have ha : 0 < a := hu.1.trans_lt hu.2
  have hv : ∀ p ∈ deltaP a, 0 < partialV D r p := fun p hp =>
    ((mgReg_regularRegion hΛ hd hρ hm).2.2 p (hDp hp)
      ((mem_deltaP_iff.mp hp).2.2.1.trans haρ)).1
  have hδ : 0 < δ := (mgReg_regularRegion hΛ hd hρ hm).1
  have hjet := fullBondi_w_X_C1 hΛ hd ha hDp hv
  have hφsource : ContDiffOn ℝ 2 φ (deltaP a) :=
    (hd.2.2.2.2.2.1.2.2.2.2.1.of_le (by exact_mod_cast hd.2.2.2.2.2.1.1)).mono hDp
  have hcomm := Mgi284.mgH2_fullBondi_commute hΛ hd ha hDp hv hφsource
  have hrs : 0 ≤ rs := (hd.2.2.2.2.2.2.1 _
    (hDp (mem_deltaP_iff.mpr ⟨hu.1,hu.2.le,le_rfl,hu.2⟩))).1
  have hsec : MapsTo (fun y : ℝ => (uB D r u₀,y)) (Icc 0 rs) U := by
    intro y hy
    obtain ⟨v,_,hp,he⟩ := section_mem hΛ hd hDp hv hu ⟨le_rfl,hu.2⟩ hy
    exact ⟨(u₀,v),hp,he⟩
  have hXslice := hjet.2.continuousOn.comp (continuousOn_const.prodMk continuousOn_id) hsec
  have hBdd : BddAbove ((fun y => |X (uB D r u₀,y)|) '' Icc 0 rs) :=
    (isCompact_Icc.image_of_continuousOn hXslice.abs).bddAbove
  have hX0 : ∀ y ∈ Icc 0 rs, |X (uB D r u₀,y)| ≤ X₀ := fun y hy =>
    le_csSup hBdd (mem_image_of_mem _ hy)
  have hX00 : 0 ≤ X₀ := (abs_nonneg _).trans (hX0 0 ⟨le_rfl,hrs⟩)
  have hpoint : ∀ b ∈ Ico u₀ a, |X (uB D r b,0)| ≤ Mstar := by
    intro b hb
    have hmem : ∀ t ∈ Icc u₀ b, (t,b) ∈ deltaP a := fun t ht =>
      mem_deltaP_iff.mpr ⟨hu.1.trans ht.1,ht.2,hb.2.le,ht.2.trans_lt hb.2⟩
    have hchart : MapsTo (fun t => chartMap (uB D r) r (t,b)) (Icc u₀ b) U :=
      fun t ht => ⟨(t,b),hmem t ht,rfl⟩
    let f : ℝ → ℝ := fun t => X (chartMap (uB D r) r (t,b))
    let rad : ℝ → ℝ := fun t => r (t,b)
    let fp : ℝ → ℝ := fun t => bondiC D r (t,b) * partialV U w (chartMap (uB D r) r (t,b)) +
      partialU D r (t,b) * partialV U X (chartMap (uB D r) r (t,b))
    let rp : ℝ → ℝ := fun t => partialU D r (t,b)
    have hrcont : ContinuousOn rad (Icc u₀ b) :=
      hd.2.2.2.2.2.1.2.2.2.1.continuousOn.comp
        (continuousOn_id.prodMk continuousOn_const) (fun t ht => hDp (hmem t ht))
    have htime := ((uB_continuous hd hDp hΛ ha.le).mono
      (show Icc u₀ b ⊆ Icc 0 a from fun t ht => ⟨hu.1.trans ht.1,ht.2.trans hb.2.le⟩))
    have hfc : ContinuousOn f (Icc u₀ b) :=
      hjet.2.continuousOn.comp (htime.prodMk hrcont) hchart
    have hrb : rad b = 0 := (hd.2.2.2.2.2.2.1 _ (hDp (hmem b ⟨hb.1,le_rfl⟩))).2.mpr rfl
    have hrpos : ∀ t ∈ Ioo u₀ b, 0 < rad t := by
      intro t ht
      have hr := hd.2.2.2.2.2.2.1 _ (hDp (hmem t ⟨ht.1.le,ht.2.le⟩))
      apply lt_of_le_of_ne hr.1
      intro hz
      exact ht.2.ne (hr.2.mp hz.symm)
    have hfd : ∀ t ∈ Ioo u₀ b, HasDerivAt f (fp t) t := by
      intro t ht
      have hq := hchart ⟨ht.1.le,ht.2.le⟩
      have hh := incoming_bondi_derivative hΛ hd ha hDp hv hu.1 hb.2 ⟨ht.1.le,ht.2.le⟩
        (hjet.2.differentiableOn (by norm_num) _ hq)
      have he : partialU U X (chartMap (uB D r) r (t,b)) = partialV U w (chartMap (uB D r) r (t,b)) := hcomm _ hq
      change HasDerivWithinAt f (bondiC D r (t,b) * partialU U X (chartMap (uB D r) r (t,b)) +
        partialU D r (t,b) * partialV U X (chartMap (uB D r) r (t,b))) (Icc u₀ b) t at hh
      rw [he] at hh
      exact hh.hasDerivAt (Icc_mem_nhds ht.1 ht.2)
    have hrd : ∀ t ∈ Ioo u₀ b, HasDerivAt rad (rp t) t := by
      intro t ht
      exact (line_deriv_u (dn_dr hd.2.2.2.2.2.1 (hDp (hmem t ⟨ht.1.le,ht.2.le⟩)))
        (fun t ht => hDp (hmem t ht))).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
    have hbound : ∀ t ∈ Ioo u₀ b,
        |fp t| ≤ -(rp t) * (5 * Kψ * rad t ^ (-1 + σ / 2) + 2 * |Λ| * A / δ) := by
      intro t ht
      let p : ℝ × ℝ := (t,b)
      let q := chartMap (uB D r) r p
      have hp : p ∈ deltaP a := hmem t ⟨ht.1.le,ht.2.le⟩
      have hq : q ∈ U := ⟨p,hp,rfl⟩
      have ht0 : t ∈ Ico 0 a := ⟨hu.1.trans ht.1.le,ht.2.trans hb.2⟩
      have htlate : t ∈ Ico u₀ a := ⟨ht.1.le,ht.2.trans hb.2⟩
      have hg := mgGeom_noC3 hΛ hρ hm hd ha hDp hv p hp (hb.2.le.trans haρ)
      have hCpos : 0 < bondiC D r p := by
        simpa only [bondiC,p] using ((mgBondiGauge hΛ hd ha hDp hv).1 t ht0).2.1
      have hBneg : partialU D r p < 0 :=
        ((mgReg_regularRegion hΛ hd hρ hm).2.2 p (hDp hp) (hb.2.le.trans haρ)).2.1
      obtain ⟨_,_,_,_,_,_,hAS⟩ := bondi_ctx hΛ hd ha hDp hv
      have hgbval := val_gb hΛ hd ha hDp hv hp
      rw [(hAS p hp).2.1] at hgbval
      have hid : gb q * bondiC D r p = -2 * partialU D r p :=
        ((div_eq_iff hCpos.ne').mp hgbval.symm).symm
      have hC : bondiC D r p ≤ -2 * partialU D r p := by
        have hh := mul_le_mul_of_nonneg_right hg.2.1.1 hCpos.le
        linarith only [hh,hid]
      have hrp : r p ∈ Icc 0 (r (t,a)) :=
        ⟨(hrpos t ht).le,(radius_slice_strictMono hd hDp hv ht0).monotoneOn
          ⟨ht.2.le,hb.2.le⟩ ⟨ht0.2.le,le_rfl⟩ hb.2.le⟩
      have hx := (hMGHolder t htlate (r p) hrp).2.2.1 (hrpos t ht)
      have hw := hwr q ⟨p,⟨ht.1.le,(mem_deltaP_iff.mp hp).2⟩,rfl⟩ (hrpos t ht)
      change |partialV U X q| ≤ 3 * Kψ * (r p) ^ (-1 + σ / 2) + 2 * |Λ| * A / δ at hx
      change |partialV U w q| ≤ Kψ * (r p) ^ (-1 + σ / 2) at hw
      have hpow : 0 ≤ Kψ * (r p) ^ (-1 + σ / 2) :=
        mul_nonneg hK (Real.rpow_nonneg (hrpos t ht).le _)
      have hwrmul := mul_le_mul_of_nonneg_left hw hCpos.le
      have hXmul := mul_le_mul_of_nonneg_left hx (neg_nonneg.mpr hBneg.le)
      have hCmul := mul_le_mul_of_nonneg_right hC hpow
      have htri := abs_add_le (bondiC D r p * partialV U w q) (partialU D r p * partialV U X q)
      rw [abs_mul,abs_mul,abs_of_pos hCpos,abs_of_neg hBneg] at htri
      change |bondiC D r p * partialV U w q + partialU D r p * partialV U X q| ≤
        -partialU D r p * (5 * Kψ * (r p) ^ (-1 + σ / 2) + 2 * |Λ| * A / δ)
      nlinarith only [htri,hwrmul,hXmul,hCmul]
    have hh := incoming_radius_variation hb.1 (by norm_num [σ] : 0 < σ / 2)
      hfc hrcont hrb hrpos hfd hrd hbound
    have hinitrad : rad u₀ ∈ Icc 0 rs :=
      ⟨(hd.2.2.2.2.2.2.1 _ (hDp (hmem u₀ ⟨le_rfl,hb.1⟩))).1,
        (radius_slice_strictMono hd hDp hv hu).monotoneOn ⟨hb.1,hb.2.le⟩ ⟨hu.2.le,le_rfl⟩ hb.2.le⟩
    have hpow := Real.rpow_le_rpow hinitrad.1 hinitrad.2 (by norm_num [σ] : 0 ≤ σ/2)
    have hFbound : (5 * Kψ) / (σ/2) * rad u₀ ^ (σ/2) + (2 * |Λ| * A / δ) * rad u₀ ≤
        (10 * Kψ / σ) * rs ^ (σ/2) + (2 * |Λ| * A / δ) * rs := by
      have hh1 := mul_le_mul_of_nonneg_left hpow (by positivity : 0 ≤ 5 * Kψ / (σ/2))
      have hh2 := mul_le_mul_of_nonneg_left hinitrad.2 (by positivity : 0 ≤ 2 * |Λ| * A / δ)
      convert add_le_add hh1 hh2 using 1
      ring
    have htriangle : |f b| ≤ |f b - f u₀| + |f u₀| := by
      simpa only [sub_add_cancel] using abs_add_le (f b - f u₀) (f u₀)
    have hinitX : |f u₀| ≤ X₀ := hX0 (rad u₀) hinitrad
    have hstrong : |f b| ≤ X₀ + (10 * Kψ / σ) * rs ^ (σ/2) + (2 * |Λ| * A / δ) * rs := by
      linarith only [hh,hFbound,htriangle,hinitX]
    have hfinal : X₀ + (10 * Kψ / σ) * rs ^ (σ/2) + (2 * |Λ| * A / δ) * rs ≤ Mstar := by
      have hp0 : 0 ≤ Kψ * rs ^ (σ/2) := by positivity
      have hp1 : 0 ≤ |Λ| * A * rs / δ := by positivity
      dsimp only [Mstar,H,σ] at ⊢ hp0 hp1
      norm_num
      ring_nf at ⊢ hp0 hp1
      nlinarith only [hX00,hp0,hp1]
    have he : f b = X (uB D r b,0) := by
      change X (uB D r b,rad b) = X (uB D r b,0)
      rw [hrb]
    rw [← he]
    exact hstrong.trans hfinal
  intro u hu'
  apply csSup_le (show ((fun s => |X (uB D r s,0)|) '' Icc u₀ u).Nonempty from
    ⟨_,u₀,⟨le_rfl,hu'.1⟩,rfl⟩)
  rintro _ ⟨s,hs,rfl⟩
  exact hpoint s ⟨hs.1,hs.2.trans_lt hu'.2⟩

end CriticalCollapse.MgEndB
