module

public import CriticalCollapse.Proofs.DsS3.FirstOrder
public import CriticalCollapse.Proofs.DsS3.Covariance

/-! # Explicit first partials and linearity for C3X-DS
Source: L.218–239. These formulas use continuous
data only; their equality with the frozen derivatives is proved below.
-/

@[expose] public section
namespace CriticalCollapse.DsS3
open Real Set MeasureTheory intervalIntegral Filter Topology
  CriticalCollapse.Abel CriticalCollapse.SideS CriticalCollapse.SideS2
  CriticalCollapse.SideS3 CriticalCollapse.D1K0 CriticalCollapse.LegendreK

/--: both d'Alembert first partials in one formula;
`ε=1` gives the radial partial and `ε=-1` the temporal partial. -/
noncomputable def dFirst (ε : ℝ) (G : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  (1/2)*(∫ σ in (0:ℝ)..p.1,
    G (σ,p.2+p.1-σ)+ε*G (σ,p.2-p.1+σ))

/--: the four explicit integral formulas for the first
partials of S and D. The Boolean choices agree with `sideOperator` and `firstPartial`. -/
noncomputable def firstFormula (isS radial : Bool) (G : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  if isS then (if radial then sideSR G p else sideST G p)
  else dFirst (if radial then 1 else -1) G p

/-- Graph node C3X-DS (L.218–231): the formulas are precisely the
frozen first derivatives, including on the characteristic edges and Γ. -/
theorem firstPartial_eq_formula {t₀ δ : ℝ} (hδ : 0 < δ) (isS radial : Bool)
    {G : ℝ × ℝ → ℝ} (hG : ContinuousOn G (sideTriangle t₀ δ))
    {p : ℝ × ℝ} (hp : p ∈ sideTriangle t₀ δ) :
    firstPartial (sideTriangle t₀ δ) radial (sideOperator isS G) p =
      firstFormula isS radial G p := by
  have hd := partials_sideD hδ hG hp
  rcases hp.1.eq_or_lt with hr | hr
  · have hp0 : p.1 = 0 := hr.symm
    have he : p = (0,p.2) := Prod.ext hp0 rfl
    have hz := (c3xDS_sup_and_center hδ isS radial hG).2 p.2 (he ▸ hp)
    rw [he,hz]
    cases isS <;> cases radial <;> simp [firstFormula,dFirst,sideSR,sideST]
  · have hs := sideS_partials hG hp hr
    cases isS <;> cases radial <;> simp only [firstPartial,sideOperator,firstFormula,
      Bool.false_eq_true,ite_false,ite_true]
    · simpa [dFirst,sub_eq_add_neg] using hd.2
    · simpa [dFirst] using hd.1
    · exact hs.2
    · exact hs.1

/-- Graph node C3X-DS (L.249): the WL bound in terms of the integral formulas. -/
theorem firstFormula_weightedBound {ρ t : ℝ} (hρ : 0 < ρ) (isS radial : Bool)
    {G : ℝ × ℝ → ℝ} (hG : ContinuousOn G (sideTriangle (t-ρ) (2*ρ))) :
    |firstFormula isS radial G (ρ,t)| ≤
      ∫ σ in (0:ℝ)..ρ, (if isS then wlWeight ρ σ else 1)*sliceMax G ρ t σ := by
  have hp : (ρ,t) ∈ sideTriangle (t-ρ) (2*ρ) :=
    ⟨hρ.le,by linarith,by linarith,by linarith⟩
  rw [← firstPartial_eq_formula (by linarith : 0 < 2*ρ) isS radial hG hp]
  have hb := c3xWL_onTriangle (by linarith : 0 < 2*ρ) hG hp
  cases isS <;> cases radial <;> simp only [firstPartial,sideOperator,Bool.false_eq_true,
    ite_false,ite_true,one_mul]
  · exact hb.2.2.1
  · exact hb.2.2.2
  · exact hb.1
  · exact hb.2.1

/-- Graph node C3X-DS (L.218–239): inner kernel integration commutes with
subtraction for data continuous on the closed sideways past. -/
lemma kernel_data_sub {ρ σ t : ℝ} (hσ : 0 < σ) (hσρ : σ ≤ ρ)
    {k : ℝ → ℝ} (hk : ContinuousOn k (Icc (-(ρ-σ)) (ρ-σ)))
    {A B : ℝ × ℝ → ℝ}
    (hA : ContinuousOn A (sideTriangle (t-ρ) (2*ρ)))
    (hB : ContinuousOn B (sideTriangle (t-ρ) (2*ρ))) :
    (∫ s in -(ρ-σ)..(ρ-σ), k s*(A (σ,t-s)-B (σ,t-s))) =
      (∫ s in -(ρ-σ)..(ρ-σ), k s*A (σ,t-s))-
        ∫ s in -(ρ-σ)..(ρ-σ), k s*B (σ,t-s) := by
  have hp : (ρ,t) ∈ sideTriangle (t-ρ) (2*ρ) :=
    ⟨hσ.le.trans hσρ,by linarith,by linarith,by linarith⟩
  have hline : MapsTo (fun s => (σ,t-s)) (Icc (-(ρ-σ)) (ρ-σ))
      (sideTriangle (t-ρ) (2*ρ)) :=
    fun s hs => sideTriangle_cone hp ⟨hσ.le,hσρ⟩ (abs_le.2 hs)
  have ha := (hk.mul (hA.comp (by fun_prop) hline)).intervalIntegrable_of_Icc
    (μ := volume) (by linarith)
  have hb := (hk.mul (hB.comp (by fun_prop) hline)).intervalIntegrable_of_Icc
    (μ := volume) (by linarith)
  change IntervalIntegrable (fun s => k s*A (σ,t-s)) volume _ _ at ha
  change IntervalIntegrable (fun s => k s*B (σ,t-s)) volume _ _ at hb
  rw [show (fun s => k s*(A (σ,t-s)-B (σ,t-s))) =
    (fun s => k s*A (σ,t-s)-k s*B (σ,t-s)) by funext s; ring,
    intervalIntegral.integral_sub ha hb]

/-- Graph node C3X-DS (L.218–239): the temporal inner formula is linear
in continuous data on Π(x). -/
lemma sideWT_sub_local {ρ σ t : ℝ} (hσ : 0 < σ) (hσρ : σ ≤ ρ)
    {A B : ℝ × ℝ → ℝ}
    (hA : ContinuousOn A (sideTriangle (t-ρ) (2*ρ)))
    (hB : ContinuousOn B (sideTriangle (t-ρ) (2*ρ))) :
    sideWT (fun q => A q-B q) ρ σ t = sideWT A ρ σ t-sideWT B ρ σ t := by
  unfold sideWT
  rw [kernel_data_sub hσ hσρ (continuousOn_gS hσ hσρ) hA hB]
  ring

/-- Graph node C3X-DS (L.218–239): the radial inner formula is linear
in continuous data on Π(x). -/
lemma sideWR1_sub_local {ρ σ t : ℝ} (hσ : 0 < σ) (hσρ : σ ≤ ρ)
    {A B : ℝ × ℝ → ℝ}
    (hA : ContinuousOn A (sideTriangle (t-ρ) (2*ρ)))
    (hB : ContinuousOn B (sideTriangle (t-ρ) (2*ρ))) :
    sideWR1 (fun q => A q-B q) ρ σ t = sideWR1 A ρ σ t-sideWR1 B ρ σ t := by
  rw [sideWR1_eq hσ hσρ,sideWR1_eq hσ hσρ,sideWR1_eq hσ hσρ]
  unfold sideWR
  rw [kernel_data_sub hσ hσρ (continuousOn_gR hσ hσρ) hA hB]
  ring

/-- Graph node C3X-DS (L.218–239): the temporal outer integrand is integrable
for data continuous only on the source past triangle. -/
lemma intervalIntegrable_sideWT_local {ρ t : ℝ} (hρ : 0 < ρ)
    {G : ℝ × ℝ → ℝ} (hG : ContinuousOn G (sideTriangle (t-ρ) (2*ρ))) :
    IntervalIntegrable (fun σ => σ*sideWT G ρ σ t) volume 0 ρ := by
  let K : ℝ × ℝ → ℝ := fun q => G (sideProject (t-ρ) (2*ρ) q)
  have hK : Continuous K := hG.comp_continuous (continuous_sideProject _ _)
    (fun q => sideProject_mem (by positivity) q)
  have hKM : ∀ q, |K q| ≤ sideC0Norm (t-ρ) (2*ρ) G :=
    fun q => abs_le_sideC0Norm hG (sideProject_mem (by positivity) q)
  have he : EqOn K G (sideTriangle (t-ρ) (2*ρ)) :=
    fun q hq => by simp only [K,sideProject_eq_self hq]
  have hp : (ρ,t) ∈ sideTriangle (t-ρ) (2*ρ) :=
    ⟨hρ.le,by linarith,by linarith,by linarith⟩
  have hM : 0 ≤ sideC0Norm (t-ρ) (2*ρ) G := (abs_nonneg _).trans (hKM (0,0))
  have hi : IntervalIntegrable (fun σ => σ*sideWT K ρ σ t) volume 0 ρ := by
    refine (intervalIntegrable_const (c := 2*sideC0Norm (t-ρ) (2*ρ) G)).mono_fun' ?_ ?_
    · rw [uIoc_of_le hρ.le]
      exact aestronglyMeasurable_sideWT hK
    · rw [uIoc_of_le hρ.le]
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with σ hσ
      rw [Real.norm_eq_abs]
      have hsqrt : sqrt (σ/ρ) ≤ 1 := Real.sqrt_le_one.mpr ((div_le_one hρ).2 hσ.2)
      exact (abs_mul_sideWT_le hK hKM hσ.1 hσ.2).trans (by nlinarith)
  apply hi.congr_uIoo
  intro σ hσ
  rw [uIoo_of_le hρ.le] at hσ
  dsimp only
  rw [sideWT_congr he hp ⟨hσ.1.le,hσ.2.le⟩]

/-- Graph node C3X-DS (L.218–239): the radial outer integrand is integrable
for data continuous only on the source past triangle. -/
lemma intervalIntegrable_sideWR1_local {ρ t : ℝ} (hρ : 0 < ρ)
    {G : ℝ × ℝ → ℝ} (hG : ContinuousOn G (sideTriangle (t-ρ) (2*ρ))) :
    IntervalIntegrable (fun σ => σ*sideWR1 G ρ σ t) volume 0 ρ := by
  let K : ℝ × ℝ → ℝ := fun q => G (sideProject (t-ρ) (2*ρ) q)
  have hK : Continuous K := hG.comp_continuous (continuous_sideProject _ _)
    (fun q => sideProject_mem (by positivity) q)
  have hKM : ∀ q, |K q| ≤ sideC0Norm (t-ρ) (2*ρ) G :=
    fun q => abs_le_sideC0Norm hG (sideProject_mem (by positivity) q)
  have he : EqOn K G (sideTriangle (t-ρ) (2*ρ)) :=
    fun q hq => by simp only [K,sideProject_eq_self hq]
  have hp : (ρ,t) ∈ sideTriangle (t-ρ) (2*ρ) :=
    ⟨hρ.le,by linarith,by linarith,by linarith⟩
  have hi := (hasDerivAt_fixedOuter hK hKM hρ (a := ρ) hρ.le le_rfl t).1
  apply hi.congr_uIoo
  intro σ hσ
  rw [uIoo_of_le hρ.le] at hσ
  dsimp only
  rw [sideWR1_congr he hp ⟨hσ.1.le,hσ.2.le⟩]

/-- Graph node C3X-DS (L.246): subtraction commutes with the first temporal
formula of S under precisely the local continuity hypotheses. -/
theorem sideST_sub_local {ρ t : ℝ} (hρ : 0 < ρ) {A B : ℝ × ℝ → ℝ}
    (hA : ContinuousOn A (sideTriangle (t-ρ) (2*ρ)))
    (hB : ContinuousOn B (sideTriangle (t-ρ) (2*ρ))) :
    sideST (fun q => A q-B q) (ρ,t) = sideST A (ρ,t)-sideST B (ρ,t) := by
  unfold sideST
  rw [← intervalIntegral.integral_sub (intervalIntegrable_sideWT_local hρ hA)
    (intervalIntegrable_sideWT_local hρ hB)]
  apply intervalIntegral.integral_congr
  intro σ hσ
  rw [uIcc_of_le hρ.le] at hσ
  dsimp only
  rcases hσ.1.eq_or_lt with hs | hs
  · subst σ; simp
  · rw [sideWT_sub_local hs hσ.2 hA hB]
    ring

/-- Graph node C3X-DS (L.246): subtraction commutes with the first radial
formula of S under precisely the local continuity hypotheses. -/
theorem sideSR_sub_local {ρ t : ℝ} (hρ : 0 < ρ) {A B : ℝ × ℝ → ℝ}
    (hA : ContinuousOn A (sideTriangle (t-ρ) (2*ρ)))
    (hB : ContinuousOn B (sideTriangle (t-ρ) (2*ρ))) :
    sideSR (fun q => A q-B q) (ρ,t) = sideSR A (ρ,t)-sideSR B (ρ,t) := by
  unfold sideSR
  rw [← intervalIntegral.integral_sub (intervalIntegrable_sideWR1_local hρ hA)
    (intervalIntegrable_sideWR1_local hρ hB)]
  apply intervalIntegral.integral_congr
  intro σ hσ
  rw [uIcc_of_le hρ.le] at hσ
  dsimp only
  rcases hσ.1.eq_or_lt with hs | hs
  · subst σ; simp
  · rw [sideWR1_sub_local hs hσ.2 hA hB]
    ring

/-- Graph node C3X-DS (L.231, L.246): subtraction commutes with each D formula. -/
theorem dFirst_sub_local {ρ t : ℝ} (hρ : 0 < ρ) (ε : ℝ) {A B : ℝ × ℝ → ℝ}
    (hA : ContinuousOn A (sideTriangle (t-ρ) (2*ρ)))
    (hB : ContinuousOn B (sideTriangle (t-ρ) (2*ρ))) :
    dFirst ε (fun q => A q-B q) (ρ,t) = dFirst ε A (ρ,t)-dFirst ε B (ρ,t) := by
  have hp : (ρ,t) ∈ sideTriangle (t-ρ) (2*ρ) :=
    ⟨hρ.le,by linarith,by linarith,by linarith⟩
  have hi (G : ℝ × ℝ → ℝ) (hG : ContinuousOn G (sideTriangle (t-ρ) (2*ρ))) :
      IntervalIntegrable (fun σ => G (σ,t+ρ-σ)+ε*G (σ,t-ρ+σ)) volume 0 ρ := by
    have hcP : ContinuousOn (fun σ : ℝ => G (σ,t+ρ-σ)) (Icc 0 ρ) :=
      hG.comp (by fun_prop) (fun σ hσ => (lines_mem hp (by rwa [uIcc_of_le hρ.le])).1)
    have hcM : ContinuousOn (fun σ : ℝ => G (σ,t-ρ+σ)) (Icc 0 ρ) :=
      hG.comp (by fun_prop) (fun σ hσ => (lines_mem hp (by rwa [uIcc_of_le hρ.le])).2)
    exact (hcP.add (continuousOn_const.mul hcM)).intervalIntegrable_of_Icc hρ.le
  unfold dFirst
  rw [← mul_sub,← intervalIntegral.integral_sub (hi A hA) (hi B hB)]
  congr 1
  apply intervalIntegral.integral_congr
  intro σ _
  dsimp only
  ring

/-- Graph node C3X-DS (L.246): all four formulas commute with subtraction. -/
theorem firstFormula_sub_local {ρ t : ℝ} (hρ : 0 < ρ) (isS radial : Bool)
    {A B : ℝ × ℝ → ℝ}
    (hA : ContinuousOn A (sideTriangle (t-ρ) (2*ρ)))
    (hB : ContinuousOn B (sideTriangle (t-ρ) (2*ρ))) :
    firstFormula isS radial (fun q => A q-B q) (ρ,t) =
      firstFormula isS radial A (ρ,t)-firstFormula isS radial B (ρ,t) := by
  cases isS <;> cases radial <;> simp only [firstFormula,Bool.false_eq_true,ite_false,ite_true]
  · exact dFirst_sub_local hρ _ hA hB
  · exact dFirst_sub_local hρ _ hA hB
  · exact sideST_sub_local hρ hA hB
  · exact sideSR_sub_local hρ hA hB

/-- Graph node C3X-DS (L.235–239): exact affine covariance of either D formula. -/
theorem dFirst_affine {l : ℝ} (_hl : 0 < l) (ρ t c ε : ℝ) (G : ℝ × ℝ → ℝ) :
    dFirst ε G (l*ρ,c+l*t) = l*dFirst ε (affineInput l c G) (ρ,t) := by
  unfold dFirst
  have hs := intervalIntegral.smul_integral_comp_mul_left
    (fun σ => G (σ,c+l*t+l*ρ-σ)+ε*G (σ,c+l*t-l*ρ+σ)) l (a := 0) (b := ρ)
  simp only [smul_eq_mul,mul_zero] at hs
  rw [← hs]
  rw [mul_left_comm (1/2:ℝ) l]
  congr 2
  apply intervalIntegral.integral_congr
  intro σ _
  simp only [affineInput]
  rw [show c+l*(t+ρ-σ) = c+l*t+l*ρ-l*σ by ring,
    show c+l*(t-ρ+σ) = c+l*t-l*ρ+l*σ by ring]

/-- Graph node C3X-DS (L.235–239): the exact translation and frozen-centre
dilation identities for all four first-derivative formulas. -/
theorem firstFormula_affine {l ρ : ℝ} (hl : 0 < l) (hρ : 0 ≤ ρ)
    (isS radial : Bool) (G : ℝ × ℝ → ℝ) (t c : ℝ) :
    firstFormula isS radial G (l*ρ,c+l*t) =
      l*firstFormula isS radial (affineInput l c G) (ρ,t) := by
  cases isS <;> cases radial <;> simp only [firstFormula,Bool.false_eq_true,ite_false,ite_true]
  · exact dFirst_affine hl _ _ _ _ _
  · exact dFirst_affine hl _ _ _ _ _
  · exact sideST_affine hl hρ _ _ _
  · exact sideSR_affine hl hρ _ _ _

end CriticalCollapse.DsS3
