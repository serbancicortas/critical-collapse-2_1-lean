module

public import CriticalCollapse.Proofs.Ria279.ClippedGeometrySeven
public import CriticalCollapse.Proofs.Riabc272.Functionals

@[expose] public section
namespace CriticalCollapse.RrChainA
open Set MeasureTheory Riabc272 Ria279 DoubleNull GarfExact

/-- RR-63B-STEPS L151–165: the incoming flux density averaged on the
actual clipped affine segment, with a well-defined degenerate value. -/
private noncomputable def clippedIncomingAverage (seam : ℝ)
    (g : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  ∫ t in (0:ℝ)..1, g (p.1+t*(min p.2 seam-p.1),p.2)

private theorem clippedIncomingAverage_continuous {S : Set (ℝ × ℝ)} {seam : ℝ}
    {g : ℝ × ℝ → ℝ} (hg : ContinuousOn g S)
    (horder : ∀ p ∈ S, p.1 ≤ p.2 ∧ p.1 ≤ seam)
    (hPast : ∀ p ∈ S, clippedDelta7 p.1 p.2 seam ⊆ S) :
    ContinuousOn (clippedIncomingAverage seam g) S := by
  let clamp := fun t : ℝ => max 0 (min 1 t)
  let F := fun (p : S) (t : ℝ) => g (p.1.1+clamp t*(min p.1.2 seam-p.1.1),p.1.2)
  have hF : Continuous F.uncurry := by
    apply hg.comp_continuous (by dsimp [clamp]; fun_prop)
    intro z
    have hp := horder z.1 z.1.property
    have hd := sub_nonneg.mpr (le_min hp.1 hp.2)
    have hcl0 : 0 ≤ clamp z.2 := le_max_left _ _
    have hcl1 : clamp z.2 ≤ 1 := max_le (by norm_num) (min_le_left _ _)
    apply hPast z.1 z.1.property
    refine ⟨?_,?_,le_rfl⟩
    · exact le_add_of_nonneg_right (mul_nonneg hcl0 hd)
    · linarith only [mul_nonneg (sub_nonneg.mpr hcl1) hd]
  have hi := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume) hF (0:ℝ) 1
  apply continuousOn_iff_continuous_domRestrict.2
  convert hi using 1
  funext p
  apply intervalIntegral.integral_congr
  intro t ht
  have ht' : 0 ≤ t ∧ t ≤ 1 := by simpa using ht
  simp only [F,clamp,min_eq_right ht'.2,max_eq_right ht'.1]

private theorem clippedIncomingAverage_mul (seam : ℝ) (g : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    (min p.2 seam-p.1)*clippedIncomingAverage seam g p =
      ∫ t in p.1..min p.2 seam, g (t,p.2) := by
  have h := intervalIntegral.smul_integral_comp_add_mul
    (fun t => g (t,p.2)) (a := (0:ℝ)) (b := 1) (min p.2 seam-p.1) p.1
  simpa only [clippedIncomingAverage,mul_comm,mul_zero,add_zero,mul_one,add_sub_cancel,smul_eq_mul] using h

private theorem clippedOutgoingAverage_continuous {S : Set (ℝ × ℝ)} {seam : ℝ}
    {g : ℝ × ℝ → ℝ} (hg : ContinuousOn g S)
    (horder : ∀ p ∈ S, p.1 ≤ p.2 ∧ p.1 ≤ seam)
    (hPast : ∀ p ∈ S, clippedDelta7 p.1 p.2 seam ⊆ S) :
    ContinuousOn (averageV g) S := by
  let clamp := fun t : ℝ => max 0 (min 1 t)
  let F := fun (p : S) (t : ℝ) => g (p.1.1,p.1.1+clamp t*(p.1.2-p.1.1))
  have hF : Continuous F.uncurry := by
    apply hg.comp_continuous (by dsimp [clamp]; fun_prop)
    intro z
    have hp := horder z.1 z.1.property
    have hd := sub_nonneg.mpr hp.1
    have hc0 : 0 ≤ clamp z.2 := le_max_left _ _
    have hc1 : clamp z.2 ≤ 1 := max_le (by norm_num) (min_le_left _ _)
    apply hPast z.1 z.1.property
    refine ⟨le_rfl,le_min ?_ hp.2,?_⟩
    · exact le_add_of_nonneg_right (mul_nonneg hc0 hd)
    · linarith only [mul_nonneg (sub_nonneg.mpr hc1) hd]
  have hi := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume) hF (0:ℝ) 1
  apply continuousOn_iff_continuous_domRestrict.2
  convert hi using 1
  funext p
  apply intervalIntegral.integral_congr
  intro t ht
  have ht' : 0 ≤ t ∧ t ≤ 1 := by simpa using ht
  simp only [F,clamp,min_eq_right ht'.2,max_eq_right ht'.1]

/-- R63B-3, RR-63B-STEPS L151–165: the clipped energy divided by
the radius gap extends continuously across the centre and across
the cone seam. The incoming integration uses the shorter interval
everywhere above the seam, including in the limit at its vertex. -/
theorem r63b3_clippedEnergyOverGap_continuous {D S : Set (ℝ × ℝ)} {seam : ℝ}
    {f : ℝ × ℝ → ℝ} (hD : UniqueDiffOn ℝ D) (hf : ContDiffOn ℝ 2 f D)
    (hSD : S ⊆ D) (horder : ∀ p ∈ S, p.1 ≤ p.2 ∧ p.1 ≤ seam)
    (hPast : ∀ p ∈ S, clippedDelta7 p.1 p.2 seam ⊆ S)
    (hz : ∀ p ∈ S, p.1 = p.2 → partialU D f p = 0 ∧ partialV D f p = 0) :
    ContinuousOn (fun p => clippedEnergy7 D f p.1 p.2 seam/(p.2-p.1)) S := by
  let gU := fun p => (partialU D f p)^2
  let gV := fun p => (partialV D f p)^2
  let ratio := fun p : ℝ × ℝ => (min p.2 seam-p.1)/(p.2-p.1)
  let AU := clippedIncomingAverage seam gU
  let AV := averageV gV
  have hAU : ContinuousOn AU S := clippedIncomingAverage_continuous
    (((DoubleNull.contDiffOn_partialU (n := 1) hf hD).continuousOn.pow 2).mono hSD) horder hPast
  have hAV : ContinuousOn AV S := clippedOutgoingAverage_continuous
    (((DoubleNull.contDiffOn_partialV (n := 1) hf hD).continuousOn.pow 2).mono hSD) horder hPast
  have hAU0 (p : ℝ × ℝ) (hp : p ∈ S) (he : p.1 = p.2) : AU p = 0 := by
    have hm : min p.2 seam = p.1 := by rw [← he,min_eq_left (horder p hp).2]
    simp [AU,clippedIncomingAverage,hm,gU,(hz p hp he).1]
  have hAV0 (p : ℝ × ℝ) (hp : p ∈ S) (he : p.1 = p.2) : AV p = 0 := by
    have hval : partialV D f (p.1,p.1) = 0 := by
      rw [show (p.1,p.1) = p from Prod.ext rfl he]
      exact (hz p hp he).2
    simp [AV,averageV,← he,gV,hval]
  have hEq (p : ℝ × ℝ) (hp : p ∈ S) :
      clippedEnergy7 D f p.1 p.2 seam/(p.2-p.1) = AV p+ratio p*AU p := by
    by_cases he : p.1 = p.2
    · rw [hAU0 p hp he,hAV0 p hp he,mul_zero,add_zero,he,sub_self,div_zero]
    have hlt := lt_of_le_of_ne (horder p hp).1 he
    rw [clippedEnergy7,add_div,show (∫ t in p.1..p.2, (partialV D f (p.1,t))^2)/(p.2-p.1) = AV p from
      (riaBc_averageV_eq (f := gV) hlt).symm]
    rw [← clippedIncomingAverage_mul seam gU p]
    dsimp only [ratio,AU]
    ring
  refine (hAV.add ?_).congr hEq
  intro p hp
  by_cases he : p.1 = p.2
  · have hlim : Filter.Tendsto (fun q => |AU q|) (nhdsWithin p S) (nhds (0:ℝ)) := by
      have h := (hAU p hp).abs
      unfold ContinuousWithinAt at h
      simpa only [hAU0 p hp he,abs_zero] using h
    rw [ContinuousWithinAt]
    simp only [hAU0 p hp he,mul_zero]
    have hdom : ∀ᶠ q in nhdsWithin p S, |ratio q*AU q| ≤ |AU q| := by
      filter_upwards [self_mem_nhdsWithin] with q hq
      have h0 := sub_nonneg.mpr (le_min (horder q hq).1 (horder q hq).2)
      have hr0 : 0 ≤ ratio q := div_nonneg h0 (sub_nonneg.mpr (horder q hq).1)
      have hr1 : ratio q ≤ 1 := by
        by_cases h : q.1 = q.2
        · simp [ratio,h]
        exact (div_le_one (sub_pos.mpr (lt_of_le_of_ne (horder q hq).1 h))).mpr
          (sub_le_sub_right (min_le_left _ _) _)
      rw [abs_mul,abs_of_nonneg hr0]
      exact mul_le_of_le_one_left (abs_nonneg _) hr1
    apply (tendsto_zero_iff_abs_tendsto_zero _).2
    exact squeeze_zero' (Filter.Eventually.of_forall (fun _ => abs_nonneg _)) hdom hlim
  · have hden : p.2-p.1 ≠ 0 := sub_ne_zero.mpr (Ne.symm he)
    have hr : ContinuousAt ratio p := by
      exact ((continuous_snd.min continuous_const).sub continuous_fst).continuousAt.div
        ((continuous_snd.sub continuous_fst).continuousAt) hden
    exact hr.continuousWithinAt.mul (hAU p hp)

/-- R63B-3, RR-63B-STEPS L161–165 and F-RIA-2: the clipped A1
functional and the A2/A3 functionals are continuous on the available
closed-past set. The two denominators use the source 1/8 truncations. -/
theorem r63b3_clippedBootstrap_continuous {D S : Set (ℝ × ℝ)} {Λ c seam : ℝ}
    {Ω r φ : ℝ × ℝ → ℝ} (hs : IsDoubleNullSolution 2 Λ D Ω r φ)
    (hD0 : D ⊆ D0) (hSD : S ⊆ D)
    (horder : ∀ p ∈ S, p.1 ≤ seam)
    (hPast : ∀ p ∈ S, clippedDelta7 p.1 p.2 seam ⊆ S)
    (hZ : ∀ p ∈ S, p.1 = p.2 →
      partialU D (fun q => φ q-phi c q) p = 0 ∧ partialV D (fun q => φ q-phi c q) p = 0) :
    let δ := (1-c^2)*(3+2*c^2)/2
    let β := (2-c^2*(c^2+1))/2
    ContinuousOn (fun p => (clippedEnergy7 D (fun q => φ q-phi c q) p.1 p.2 seam/(p.2-p.1)) /
        (max (radiusAverage D r p) (1/8) * |p.1|^δ)) S ∧
    ContinuousOn (fun p => |Real.log (Ω p/max (partialV D r p) (1/8))-Real.log (gamma c p)| /
        |p.1|^β) S ∧
    ContinuousOn (fun p => |partialV D r p-1/2| / |p.1|^β) S := by
  intro δ β
  let f := fun q => φ q-phi c q
  have hS0 := hSD.trans hD0
  have hO (p : ℝ × ℝ) (hp : p ∈ S) := And.intro (hS0 hp).1 (horder p hp)
  have hf : ContDiffOn ℝ 2 f D := hs.2.2.2.2.1.sub (((garfExact_smooth c).2.of_le (by norm_num)).mono hD0)
  have hr : ContDiffOn ℝ 2 r D := hs.2.2.2.1.of_le (by norm_num)
  have hrv := (contDiffOn_partialV (n := 1) hr hs.2.1).continuousOn.mono hSD
  have hAvg : ContinuousOn (radiusAverage D r) S :=
    clippedOutgoingAverage_continuous hrv hO hPast
  have hP (w : ℝ) (p : ℝ × ℝ) (hp : p ∈ S) : 0 < |p.1|^w :=
    Real.rpow_pos_of_pos (abs_pos.mpr ((hS0 hp).1.trans_lt (hS0 hp).2).ne) w
  have hW (w : ℝ) : ContinuousOn (fun p : ℝ × ℝ => |p.1|^w) S :=
    continuousOn_fst.abs.rpow_const (fun p hp => Or.inl (abs_pos.mpr ((hS0 hp).1.trans_lt (hS0 hp).2).ne).ne')
  have hmax (x : ℝ) : 0 < max x (1/8 : ℝ) :=
    lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hγ : ContinuousOn (gamma c) S :=
    (continuousOn_const.mul (garfExact_lapse_smooth c).2.1.continuousOn).mono hS0
  have hγp (p : ℝ × ℝ) : 0 < gamma c p := mul_pos (by norm_num) (garfExact_lapse_pos c p).1
  have hlog := (((hs.2.2.1.continuousOn.mono hSD).div (hrv.sup continuousOn_const)
    (fun p _ => (hmax (partialV D r p)).ne')).log
      (fun p hp => (div_pos (hs.2.2.2.2.2.1 p (hSD hp)) (hmax _)).ne')).sub
    (hγ.log (fun p _ => (hγp p).ne'))
  refine ⟨?_,hlog.abs.div (hW β) (fun p hp => (hP β p hp).ne'),?_⟩
  · exact (r63b3_clippedEnergyOverGap_continuous hs.2.1 hf hSD hO hPast hZ).div
      ((hAvg.sup continuousOn_const).mul (hW δ))
      (fun p hp => (mul_pos (hmax (radiusAverage D r p)) (hP δ p hp)).ne')
  · exact (hrv.sub continuousOn_const).abs.div (hW β) (fun p hp => (hP β p hp).ne')

/-- R63B-3, RR-63B-STEPS L135–143 and F-RIA-2: off the centre,
the preliminary radius and outgoing derivative bounds remove both
truncations and identify the normalized A1 expression with the
physical-radius energy quotient. -/
theorem r63b3_clippedBootstrap_untruncate {D : Set (ℝ × ℝ)} {p : ℝ × ℝ}
    {seam δ : ℝ} {Ω r f : ℝ × ℝ → ℝ}
    (hD : UniqueDiffOn ℝ D) (hr : ContDiffOn ℝ 1 r D)
    (hp : p.1 < p.2) (hseg : ∀ t ∈ Icc p.1 p.2, (p.1,t) ∈ D)
    (hzero : r (p.1,p.1) = 0) (hgap : (p.2-p.1)/4 ≤ r p)
    (hdv : 1/4 ≤ partialV D r p) :
    (clippedEnergy7 D f p.1 p.2 seam/(p.2-p.1))/
      (max (radiusAverage D r p) (1/8)*|p.1|^δ) =
      clippedEnergy7 D f p.1 p.2 seam/(r p*|p.1|^δ) ∧
    Ω p/max (partialV D r p) (1/8) = Ω p/partialV D r p := by
  have hIntegral := Energy2.integral_partialV_segment
    (a := p.1) (b := p.2) (u := p.1) hD hr
    (by simpa only [uIcc_of_le hp.le] using hseg)
  have hAverage : radiusAverage D r p = r p/(p.2-p.1) := by
    rw [radiusAverage,riaBc_averageV_eq hp,hIntegral,hzero,sub_zero,Prod.mk.eta]
  have hOneEighth : 1/8 ≤ radiusAverage D r p := by
    rw [hAverage,le_div_iff₀ (sub_pos.mpr hp)]
    linarith only [hgap,hp]
  refine ⟨?_,by rw [max_eq_left (by linarith only [hdv] : (1:ℝ)/8 ≤ partialV D r p)]⟩
  rw [max_eq_left hOneEighth,hAverage,div_div]
  congr 1
  field_simp [(sub_pos.mpr hp).ne']

end CriticalCollapse.RrChainA
