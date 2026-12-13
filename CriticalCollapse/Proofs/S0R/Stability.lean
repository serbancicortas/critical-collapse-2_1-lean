module

public import CriticalCollapse.Proofs.S0R.Core

/-! # Characteristic source stability for GT-CT-S0R
Source: L.281–296.
The weighted null-derivative argument supplies the source stability used in the
approximation proof and, in particular, uniqueness for the homogeneous EPD equation.
-/

@[expose] public section
namespace CriticalCollapse.S0R
open Real Set MeasureTheory Filter Topology
  CriticalCollapse.Abel CriticalCollapse.SideS CriticalCollapse.SideS2
  CriticalCollapse.SideS3 CriticalCollapse.Loc4 CriticalCollapse.Loc4b

/-- Graph node GT-CT-S0R (L.281, 286): multiplication by the radius
removes the apparent singularity in the EPD equation, including at the centre. -/
theorem flatL0_scaled {D : Set (ℝ × ℝ)} {w : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hz : p.1 = 0 → partialU D w p = 0) :
    p.1 * (partialU D (partialU D w) p - partialV D (partialV D w) p) =
      p.1 * flatL0 D w p - partialU D w p := by
  by_cases he : p.1 = 0
  · simp [he,hz he]
  · simp only [flatL0,ite_eq_right he]
    field_simp
    ring

/-- Graph node GT-CT-S0R (L.286–294), characteristic form of source stability:
`ρ(w_ρ+c w_t)` is the characteristic primitive of `c w_t + ρ L₀w`, `c²=1`.
The weight `ρ` eliminates the singular EPD coefficient before integration. -/
theorem null_primitive {t₀ δ : ℝ} (hδ : 0 < δ) {w : ℝ × ℝ → ℝ}
    (hw : ContDiffOn ℝ 2 w (sideTriangle t₀ δ))
    (hz : ∀ t, (0,t) ∈ sideTriangle t₀ δ → partialU (sideTriangle t₀ δ) w (0,t) = 0)
    {c : ℝ} (hc : |c| ≤ 1) (hc2 : c^2 = 1)
    {p : ℝ × ℝ} (hp : p ∈ sideTriangle t₀ δ) :
    partialU (sideTriangle t₀ δ) w p + c * partialV (sideTriangle t₀ δ) w p =
      ∫ s in (0 : ℝ)..1,
        c * partialV (sideTriangle t₀ δ) w (charMap c s p) +
          s * p.1 * flatL0 (sideTriangle t₀ δ) w (charMap c s p) := by
  let D := sideTriangle t₀ δ
  have hs := uniqueDiffOn_sideTriangle (t₀ := t₀) hδ
  have hu : ContDiffOn ℝ 1 (partialU D w) D := contDiffOn_dirD (e := (1,0)) hs hw
  have hv : ContDiffOn ℝ 1 (partialV D w) D := contDiffOn_dirD (e := (0,1)) hs hw
  let f : ℝ × ℝ → ℝ := fun q => partialU D w q+c*partialV D w q
  have hf : ContDiffOn ℝ 1 f D := hu.add (contDiffOn_const.mul hv)
  let x : ℝ × ℝ := (0,p.2+c*p.1)
  let v : ℝ × ℝ := (p.1,-c*p.1)
  have hsegEq : ∀ s : ℝ, x+s • v = charMap c s p := by
    intro s
    (ext <;> simp [x,v,charMap]) <;> ring
  have hstar := charStar_sideTriangle t₀ δ hc
  have hseg : ∀ s ∈ Icc (0 : ℝ) 1, x+s • v ∈ D := by
    intro s hs'
    rw [hsegEq]
    exact hstar p hp s hs'
  have hftc := ftc_seg hs hf x v hseg (w := fun s => s) (w' := fun _ => 1)
    (fun s => hasDerivAt_id s) continuous_const
  have hend : x+v=p := by ext <;> simp [x,v]
  simp only [one_mul,zero_mul,sub_zero,hend] at hftc
  change f p = _
  rw [← hftc]
  apply intervalIntegral.integral_congr
  intro s hs'
  have hs01 : s ∈ Icc (0 : ℝ) 1 := by simpa [uIcc_of_le zero_le_one] using hs'
  let q := charMap c s p
  have hq : q ∈ D := hstar p hp s hs01
  have hcomm := partialV_partialU_comm hs (subset_closure_interior_deltaJ t₀ hδ) hw hq
  have hdf : fderivWithin ℝ f D q v = p.1 *
      (partialU D (partialU D w) q - partialV D (partialV D w) q) := by
    rw [fderivWithin_apply_eq]
    have hfu := partialU_add hs (hu.differentiableOn one_ne_zero)
      ((hv.differentiableOn one_ne_zero).const_mul c) hq
    have hfv := partialV_add hs (hu.differentiableOn one_ne_zero)
      ((hv.differentiableOn one_ne_zero).const_mul c) hq
    change partialU D f q = _ at hfu
    change partialV D f q = _ at hfv
    rw [hfu,hfv]
    dsimp only
    rw [partialU_const_mul hs (hv.differentiableOn one_ne_zero) c hq,
      partialV_const_mul hs (hv.differentiableOn one_ne_zero) c hq,hcomm]
    dsimp [v]
    change p.1*(partialU D (partialU D w) q+c*partialU D (partialV D w) q)+
      (-c*p.1)*(partialU D (partialV D w) q+c*partialV D (partialV D w) q) = _
    calc _ = p.1*(partialU D (partialU D w) q-c^2*partialV D (partialV D w) q) := by ring
      _ = _ := by rw [hc2]; ring
  dsimp only
  rw [hsegEq]
  change f q+s*fderivWithin ℝ f D q v = _
  rw [hdf]
  have he := flatL0_scaled (D := D) (w := w) (p := q) (fun he => by
    have eq : q=(0,q.2) := Prod.ext he rfl
    rw [eq]
    exact hz q.2 (eq ▸ hq))
  change (s*p.1)*(partialU D (partialU D w) q-partialV D (partialV D w) q) =
    (s*p.1)*flatL0 D w q-partialU D w q at he
  dsimp [f]
  nlinarith

/-- Graph node GT-CT-S0R (L.286–294): a bound on the time derivative
and on the source bounds each null derivative, with a factor one half. -/
theorem null_bound {t₀ δ B M : ℝ} (hδ : 0 < δ) {w : ℝ × ℝ → ℝ}
    (hw : ContDiffOn ℝ 2 w (sideTriangle t₀ δ))
    (hz : ∀ t, (0,t) ∈ sideTriangle t₀ δ → partialU (sideTriangle t₀ δ) w (0,t) = 0)
    (hB : ∀ p ∈ sideTriangle t₀ δ, |partialV (sideTriangle t₀ δ) w p| ≤ B*p.1)
    (hM : ∀ p ∈ sideTriangle t₀ δ, |flatL0 (sideTriangle t₀ δ) w p| ≤ M)
    {c : ℝ} (hc : |c| ≤ 1) (hc2 : c^2=1)
    {p : ℝ × ℝ} (hp : p ∈ sideTriangle t₀ δ) :
    |partialU (sideTriangle t₀ δ) w p+c*partialV (sideTriangle t₀ δ) w p| ≤
      ((B+M)/2)*p.1 := by
  rw [null_primitive hδ hw hz hc hc2 hp]
  have hh := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) zero_le_one
    (f := fun s => c*partialV (sideTriangle t₀ δ) w (charMap c s p)+
      s*p.1*flatL0 (sideTriangle t₀ δ) w (charMap c s p))
    (g := fun s => (B+M)*p.1*s) (Filter.Eventually.of_forall fun s hs => ?_)
    ((by fun_prop : Continuous (fun s : ℝ => (B+M)*p.1*s)).intervalIntegrable 0 1)
  · rw [intervalIntegral.integral_const_mul,integral_id] at hh
    rw [Real.norm_eq_abs] at hh
    norm_num at hh
    nlinarith
  · have hs01 : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1.le,hs.2⟩
    have hq := charStar_sideTriangle t₀ δ hc p hp s hs01
    have hsρ : 0 ≤ s*p.1 := mul_nonneg hs01.1 hp.1
    rw [Real.norm_eq_abs]
    calc _ ≤ |c*partialV (sideTriangle t₀ δ) w (charMap c s p)|+
        |s*p.1*flatL0 (sideTriangle t₀ δ) w (charMap c s p)| := abs_add_le _ _
      _ = |c| *|partialV (sideTriangle t₀ δ) w (charMap c s p)|+
        (s*p.1)*|flatL0 (sideTriangle t₀ δ) w (charMap c s p)| := by
          rw [abs_mul,abs_mul,abs_of_nonneg hsρ]
      _ ≤ 1*(B*(s*p.1))+(s*p.1)*M := by
          exact add_le_add (mul_le_mul hc (hB _ hq) (abs_nonneg _) zero_le_one)
            (mul_le_mul_of_nonneg_left (hM _ hq) hsρ)
      _ = (B+M)*p.1*s := by ring

/-- Graph node GT-CT-S0R (L.286–294): both coordinate derivatives obey
the same improved bound obtained from the two null characteristics. -/
theorem partial_bounds {t₀ δ B M : ℝ} (hδ : 0 < δ) {w : ℝ × ℝ → ℝ}
    (hw : ContDiffOn ℝ 2 w (sideTriangle t₀ δ))
    (hz : ∀ t, (0,t) ∈ sideTriangle t₀ δ → partialU (sideTriangle t₀ δ) w (0,t) = 0)
    (hB : ∀ p ∈ sideTriangle t₀ δ, |partialV (sideTriangle t₀ δ) w p| ≤ B*p.1)
    (hM : ∀ p ∈ sideTriangle t₀ δ, |flatL0 (sideTriangle t₀ δ) w p| ≤ M)
    {p : ℝ × ℝ} (hp : p ∈ sideTriangle t₀ δ) :
    |partialU (sideTriangle t₀ δ) w p| ≤ ((B+M)/2)*p.1 ∧
      |partialV (sideTriangle t₀ δ) w p| ≤ ((B+M)/2)*p.1 := by
  have h1 := abs_le.mp (null_bound hδ hw hz hB hM (c := 1) (by norm_num) (by norm_num) hp)
  have h2 := abs_le.mp (null_bound hδ hw hz hB hM (c := -1) (by norm_num) (by norm_num) hp)
  constructor <;> apply abs_le.mpr <;> constructor <;> nlinarith

/-- Graph node GT-CT-S0R (L.294): absorption of the weighted supremum.
This elementary argument turns a factor-one-half improvement into a sharp bound. -/
theorem weighted_sup_absorb {D : Set (ℝ × ℝ)} {V : ℝ × ℝ → ℝ} {M : ℝ}
    (hM0 : 0 ≤ M) (hne : D.Nonempty) (hρ : ∀ p ∈ D, 0 ≤ p.1)
    (hz : ∀ p ∈ D, p.1=0 → V p=0)
    (hbdd : ∃ B, ∀ p ∈ D, |V p| ≤ B*p.1)
    (himprove : ∀ B, (∀ p ∈ D, |V p| ≤ B*p.1) →
      ∀ p ∈ D, |V p| ≤ ((B+M)/2)*p.1) :
    ∀ p ∈ D, |V p| ≤ M*p.1 := by
  let A := (fun p : ℝ × ℝ => |V p|/p.1) '' D
  have hA : A.Nonempty := hne.image _
  obtain ⟨B₀,hB₀⟩ := hbdd
  have hbound : BddAbove A := by
    refine ⟨max 0 B₀,?_⟩
    rintro _ ⟨p,hp,rfl⟩
    by_cases he : p.1=0
    · simp [he]
    · exact ((div_le_iff₀ (lt_of_le_of_ne (hρ p hp) (Ne.symm he))).mpr (hB₀ p hp)).trans
        (le_max_right _ _)
  let B := sSup A
  have hB : ∀ p ∈ D, |V p| ≤ B*p.1 := by
    intro p hp
    by_cases he : p.1=0
    · simp [he,hz p hp he]
    · exact (div_le_iff₀ (lt_of_le_of_ne (hρ p hp) (Ne.symm he))).mp
        (le_csSup hbound ⟨p,hp,rfl⟩)
  have hnew := himprove B hB
  have hBM : B ≤ M := by
    have hi : B ≤ max 0 ((B+M)/2) := by
      apply csSup_le hA
      rintro _ ⟨p,hp,rfl⟩
      by_cases he : p.1=0
      · simp [he]
      · exact ((div_le_iff₀ (lt_of_le_of_ne (hρ p hp) (Ne.symm he))).mpr (hnew p hp)).trans
          (le_max_right _ _)
    obtain ⟨p,hp⟩ := hne
    have hB0 : 0 ≤ B := (div_nonneg (abs_nonneg (V p)) (hρ p hp)).trans
      (le_csSup hbound ⟨p,hp,rfl⟩)
    rw [max_eq_right (by linarith : 0 ≤ (B+M)/2)] at hi
    linarith
  intro p hp
  exact (hB p hp).trans (mul_le_mul_of_nonneg_right hBM (hρ p hp))

/-- Graph node GT-CT-S0R (L.281, 294): C² regularity and zero
centre values give an a priori linear bound on the time derivative. -/
theorem time_linear_bound {t₀ δ : ℝ} (hδ : 0 < δ) {w : ℝ × ℝ → ℝ}
    (hw : ContDiffOn ℝ 2 w (sideTriangle t₀ δ))
    (hz : ∀ t, (0,t) ∈ sideTriangle t₀ δ → w (0,t)=0) :
    ∃ B, ∀ p ∈ sideTriangle t₀ δ, |partialV (sideTriangle t₀ δ) w p| ≤ B*p.1 := by
  let D := sideTriangle t₀ δ
  have hs := uniqueDiffOn_sideTriangle (t₀ := t₀) hδ
  have hv : ContDiffOn ℝ 1 (partialV D w) D := contDiffOn_dirD (e := (0,1)) hs hw
  have hvc : ContinuousOn (partialU D (partialV D w)) D :=
    (hv.continuousOn_fderivWithin hs le_rfl).clm_apply continuousOn_const
  obtain ⟨B,hB⟩ := (isCompact_sideTriangle t₀ δ).exists_bound_of_continuousOn hvc
  have hzV : ∀ t, (0,t) ∈ D → partialV D w (0,t)=0 :=
    fun t ht => centre_tangent_zero hδ (hw.differentiableOn two_ne_zero) hz ht
  refine ⟨B,fun p hp => ?_⟩
  rw [radial_primitive hδ hv hzV hp,abs_mul,abs_of_nonneg hp.1]
  have hi : |avgI 0 (partialU D (partialV D w)) p| ≤ B :=
    abs_avgI_le (rhoStar_deltaJ t₀ δ) 0 (fun q hq => by simpa only [Real.norm_eq_abs] using hB q hq) hp
  nlinarith [hp.1]

/-- Graph node GT-CT-S0R (L.294–295): a linear radial derivative bound
integrates to a quadratic value bound. -/
theorem radial_value_bound {t₀ δ M : ℝ} (hδ : 0 < δ) {w : ℝ × ℝ → ℝ}
    (hw : ContDiffOn ℝ 1 w (sideTriangle t₀ δ))
    (hz : ∀ t, (0,t) ∈ sideTriangle t₀ δ → w (0,t)=0)
    (hM : ∀ p ∈ sideTriangle t₀ δ, |partialU (sideTriangle t₀ δ) w p| ≤ M*p.1)
    {p : ℝ × ℝ} (hp : p ∈ sideTriangle t₀ δ) :
    |w p| ≤ (M/2)*p.1^2 := by
  rw [radial_primitive hδ hw hz hp,abs_mul,abs_of_nonneg hp.1]
  have hi := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) zero_le_one
    (f := fun s => partialU (sideTriangle t₀ δ) w (scaleRho s p))
    (g := fun s => M*p.1*s) (Filter.Eventually.of_forall fun s hs => by
      rw [Real.norm_eq_abs]
      have h := hM _ (rhoStar_deltaJ t₀ δ p hp s ⟨hs.1.le,hs.2⟩)
      simpa only [scaleRho,mul_assoc,mul_comm,mul_left_comm] using h)
    ((by fun_prop : Continuous (fun s : ℝ => M*p.1*s)).intervalIntegrable 0 1)
  rw [intervalIntegral.integral_const_mul,integral_id] at hi
  norm_num only [one_pow,zero_pow (by decide : 2≠0),sub_zero,div_one] at hi
  rw [Real.norm_eq_abs] at hi
  simp only [avgI,pow_zero,one_mul]
  change p.1*|∫ s in (0 : ℝ)..1, partialU (sideTriangle t₀ δ) w (scaleRho s p)| ≤ _
  nlinarith [mul_le_mul_of_nonneg_left hi hp.1]

/-- Graph node GT-CT-S0R (L.286–295): EPD(1) source stability under
exactly C² regularity and zero centre data. -/
theorem epd_source_stability {t₀ δ M : ℝ} (hδ : 0 < δ) (hM0 : 0 ≤ M)
    {w : ℝ × ℝ → ℝ} (hw : ContDiffOn ℝ 2 w (sideTriangle t₀ δ))
    (hz : ∀ t, (0,t) ∈ sideTriangle t₀ δ →
      w (0,t)=0 ∧ partialU (sideTriangle t₀ δ) w (0,t)=0)
    (hM : ∀ p ∈ sideTriangle t₀ δ, |flatL0 (sideTriangle t₀ δ) w p| ≤ M) :
    (∀ p ∈ sideTriangle t₀ δ, |partialV (sideTriangle t₀ δ) w p| ≤ M*p.1) ∧
    (∀ p ∈ sideTriangle t₀ δ, |partialU (sideTriangle t₀ δ) w p| ≤ M*p.1) ∧
    (∀ p ∈ sideTriangle t₀ δ, |w p| ≤ (M/2)*p.1^2) := by
  have hV : ∀ p ∈ sideTriangle t₀ δ, |partialV (sideTriangle t₀ δ) w p| ≤ M*p.1 := by
    apply weighted_sup_absorb hM0
      (show (sideTriangle t₀ δ).Nonempty from ⟨(0,t₀),le_rfl,by linarith,by simp,by simp; linarith⟩)
      (fun p hp => hp.1)
    · intro p hp he
      have ep : p=(0,p.2) := Prod.ext he rfl
      rw [ep]
      exact centre_tangent_zero hδ (hw.differentiableOn two_ne_zero)
        (fun t ht => (hz t ht).1) (ep ▸ hp)
    · exact time_linear_bound hδ hw (fun t ht => (hz t ht).1)
    · intro B hB p hp
      exact (partial_bounds hδ hw (fun t ht => (hz t ht).2) hB hM hp).2
  have hU : ∀ p ∈ sideTriangle t₀ δ, |partialU (sideTriangle t₀ δ) w p| ≤ M*p.1 := by
    intro p hp
    simpa only [add_self_div_two] using
      (partial_bounds hδ hw (fun t ht => (hz t ht).2) hV hM hp).1
  exact ⟨hV,hU,fun p hp => radial_value_bound hδ (hw.of_le (by norm_num))
    (fun t ht => (hz t ht).1) hU hp⟩

/-- Graph node GT-CT-S0R (L.285–296): uniqueness for homogeneous EPD(1)
with zero centre data in the classical C² class. -/
theorem epd_homogeneous_zero {t₀ δ : ℝ} (hδ : 0 < δ) {w : ℝ × ℝ → ℝ}
    (hw : ContDiffOn ℝ 2 w (sideTriangle t₀ δ))
    (hz : ∀ t, (0,t) ∈ sideTriangle t₀ δ →
      w (0,t)=0 ∧ partialU (sideTriangle t₀ δ) w (0,t)=0)
    (heq : ∀ p ∈ sideTriangle t₀ δ, flatL0 (sideTriangle t₀ δ) w p=0) :
    EqOn w (fun _ => 0) (sideTriangle t₀ δ) := by
  have h := (epd_source_stability hδ (M := 0) le_rfl hw hz (fun p hp => by simp [heq p hp])).2.2
  intro p hp
  have := h p hp
  exact abs_eq_zero.mp (le_antisymm (by simpa only [zero_div,zero_mul] using this) (abs_nonneg _))

/-- Graph node GT-CT-S0R (L.285): the extended EPD operator respects
subtraction of C² functions, using frozen within-triangle derivatives. -/
theorem flatL0_sub {t₀ δ : ℝ} (hδ : 0 < δ) {w v : ℝ × ℝ → ℝ}
    (hw : ContDiffOn ℝ 2 w (sideTriangle t₀ δ))
    (hv : ContDiffOn ℝ 2 v (sideTriangle t₀ δ)) :
    EqOn (flatL0 (sideTriangle t₀ δ) (fun p => w p-v p))
      (fun p => flatL0 (sideTriangle t₀ δ) w p-flatL0 (sideTriangle t₀ δ) v p)
      (sideTriangle t₀ δ) := by
  let D := sideTriangle t₀ δ
  have hs := uniqueDiffOn_sideTriangle (t₀ := t₀) hδ
  have hU := partialU_sub hs (hw.differentiableOn two_ne_zero) (hv.differentiableOn two_ne_zero)
  have hV := partialV_sub hs (hw.differentiableOn two_ne_zero) (hv.differentiableOn two_ne_zero)
  have huW : ContDiffOn ℝ 1 (partialU D w) D := contDiffOn_dirD (e := (1,0)) hs hw
  have huV : ContDiffOn ℝ 1 (partialU D v) D := contDiffOn_dirD (e := (1,0)) hs hv
  have hvW : ContDiffOn ℝ 1 (partialV D w) D := contDiffOn_dirD (e := (0,1)) hs hw
  have hvV : ContDiffOn ℝ 1 (partialV D v) D := contDiffOn_dirD (e := (0,1)) hs hv
  intro p hp
  have hUU := (partialU_congr hU hp).trans
    (partialU_sub hs (huW.differentiableOn one_ne_zero) (huV.differentiableOn one_ne_zero) hp)
  have hVV := (partialV_congr hV hp).trans
    (partialV_sub hs (hvW.differentiableOn one_ne_zero) (hvV.differentiableOn one_ne_zero) hp)
  simp only [flatL0]
  split_ifs <;> rw [hUU,hVV]
  · ring
  · rw [hU hp,sub_div]
    ring

end CriticalCollapse.S0R
