module

public import CriticalCollapse.Proofs.BnChainA.CanonicalSourceJets
public import CriticalCollapse.Proofs.BnChainA.ConeDataFormula
public import CriticalCollapse.Proofs.BnChainA.CommonCoordinate
public import CriticalCollapse.Proofs.LocPos.Positivity

@[expose] public section
set_option autoImplicit false
namespace CriticalCollapse.BnChainC
open Set B0 Elem CentreExt BnChainA Gcc258 B03265 B0x287 B0ChainB YClass

open scoped Pointwise

private theorem shifted_vertical_jets {D : Set (ℝ × ℝ)} (hD : UniqueDiffOn ℝ D)
    {a H : ℝ} (hH : 0 < H)
    (hseg : ∀ y ∈ Icc (0 : ℝ) H, (a,a+y) ∈ D)
    {j : ℕ} {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ j f D)
    {y : ℝ} (hy : y ∈ Icc (0 : ℝ) H) :
    iteratedDerivWithin j (fun y => f (a,a+y)) (Icc 0 H) y =
      ((partialV D)^[j] f) (a,a+y) := by
  have translate : a +ᵥ Icc (0:ℝ) H = Icc a (a+H) := by
    ext x
    simp only [mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, mem_Icc]
    constructor <;> intro h <;> constructor <;> linarith [h.1,h.2]
  have hline (x : ℝ) (hx : x ∈ Icc a (a+H)) : (a,x) ∈ D := by
    simpa only [add_sub_cancel] using hseg (x-a) ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hx : a+y ∈ Icc a (a+H) := ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have he := congrFun
    (iteratedDerivWithin_comp_const_add (n := j) (f := fun x => f (a,x)) (s := Icc 0 H) a) y
  rw [translate] at he
  exact he.trans (Prio9.bn06_null_line_jets hD (uniqueDiffOn_Icc (by linarith : a < a+H))
    a hline j hf (a+y) hx)

private theorem compact_vertical_slice_norm
    {D K : Set (ℝ × ℝ)} (hD : UniqueDiffOn ℝ D) (hK : IsCompact K) (hKD : K ⊆ D)
    {m : ℕ} {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ m f D) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a H : ℝ, 0 < H →
      (∀ y ∈ Icc (0 : ℝ) H, (a,a+y) ∈ K) →
      ckNorm m H (fun y => f (a,a+y)) ≤ C := by
  have bounds (j : Fin (m+1)) : ∃ C : ℝ, ∀ p ∈ K, |((partialV D)^[j.val] f) p| ≤ C := by
    have hc : ContinuousOn ((partialV D)^[j.val] f) D :=
      (Calc.contDiffOn_iterate_partialV hD j.val 0
        (hf.of_le (by exact_mod_cast (show 0+j.val ≤ m by omega)))).continuousOn
    simpa only [Real.norm_eq_abs] using hK.exists_bound_of_continuousOn (hc.mono hKD)
  choose C hC using bounds
  let B := ∑ j : Fin (m+1), max 0 (C j)
  have hB : 0 ≤ B := Finset.sum_nonneg (fun _ _ => le_max_left _ _)
  refine ⟨B,hB,?_⟩
  intro a H hH hseg
  apply ckNorm_le hB
  intro j hj y hy
  rw [shifted_vertical_jets hD hH (fun y hy => hKD (hseg y hy))
    (hf.of_le (by exact_mod_cast hj)) hy]
  let i : Fin (m+1) := ⟨j, by omega⟩
  exact (hC i _ (hseg y hy)).trans
    ((le_max_right 0 (C i)).trans
      (Finset.single_le_sum (f := fun j => max 0 (C j))
        (fun _ _ => le_max_left _ _) (Finset.mem_univ i)))

/-- Graph nodes BNC09-Rp-ID and BNC09-THM: the compact family bound for the actual normalized cone
fields follows from the smooth background on a single compact centre
triangle. The log-lapse is the closed formula for the normalized
Raychaudhuri datum (TeX L.2342–2345). Every smaller common closed cone
interval satisfies the same bound. -/
theorem bnc09_compact_source_cone_norm
    {n : ℕ} (hn : 4 ≤ n)
    {Λ uIn V0 εa εb ε₂ εStar : ℝ} {P : ℝ → Prop}
    (hΛ : Λ < 0) (hab : εa ≤ εb)
    (hJ : Icc εa εb ⊆ Ioo 0 (bncFamilyCutoff (eps1 uIn) ε₂ εStar P))
    (huIn : uIn < 0) (huIn1 : |uIn| < 1) (hV0 : 0 < V0)
    {Ω2 r φ : ℝ × ℝ → ℝ} (hsolution : IsDoubleNullSolution 3 Λ (b0P n uIn V0) Ω2 r φ ∧
      (∀ k : ℕ, ContDiffOn ℝ k (paperLapse n Ω2) (b0D uIn) ∧
        ContDiffOn ℝ k (fun p => r (toUV n p)) (b0D uIn) ∧
        ContDiffOn ℝ k (fun p => φ (toUV n p)) (b0D uIn)) ∧
      ∀ u ∈ Ico uIn 0, r (u,b0VGamma n u)=0 ∧
        hawkingMass Λ (b0P n uIn V0) Ω2 r (u,b0VGamma n u)=0 ∧
        φ (u,b0VGamma n u)=-b0c n*Real.log (-u) ∧
        partialV (b0P n uIn V0) r (u,b0VGamma n u)/
          (2*(n:ℝ)*|b0VGamma n u|^(2*(n:ℝ)-1))=1/2)
    :
    let rB := fun p => r (toUV n p)
    let φB := fun p => φ (toUV n p)
    let slope := partialV (b0D uIn) rB
    let rC := fun ε y => rB (uEps ε,uEps ε+y)
    let φC := fun ε y => (1-ε)*φB (uEps ε,uEps ε+y)
    let ωC := fun ε y =>
      (1-ε)^2 * Real.log (paperLapse n Ω2 (uEps ε,uEps ε+y) / slope (uEps ε,uEps ε+y)) +
        Real.log (slope (uEps ε,uEps ε+y)) + ε*(2-ε)*Real.log 2
    ∃ KC : ℝ, 0 ≤ KC ∧
      ∀ H : ℝ, 0 < H → H ≤ bncCornerEta0 (b0c n) Λ uIn εa εb →
        ∀ ε ∈ Icc εa εb,
          ContDiffOn ℝ 4 (rC ε) (Icc 0 H) ∧
          ContDiffOn ℝ 3 (φC ε) (Icc 0 H) ∧
          ContDiffOn ℝ 3 (ωC ε) (Icc 0 H) ∧
          ωC ε 0 = 0 ∧ derivWithin (rC ε) (Icc 0 H) 0 = 1/2 ∧
          (∀ y ∈ Icc 0 H,
            derivWithin (ωC ε) (Icc 0 H) y * derivWithin (rC ε) (Icc 0 H) y =
              derivWithin (derivWithin (rC ε) (Icc 0 H)) (Icc 0 H) y +
                rC ε y * (derivWithin (φC ε) (Icc 0 H) y * derivWithin (φC ε) (Icc 0 H) y)) ∧
          ckNorm 3 H (φC ε) + ckNorm 3 H (ωC ε) + ckNorm 4 H (rC ε) ≤ KC := by
  intro rB φB slope rC φC ωC
  let D := b0D uIn
  let K := centreTriangle uIn (uEps εa/2)
  let W := paperLapse n Ω2
  let G := fun p => Real.log (W p / slope p)
  let L := fun p => Real.log (slope p)
  obtain ⟨hea,heb1⟩ := bnc0901S_compact_upper hab hJ
  have hKD : K ⊆ D := fun _ hp =>
    ⟨hp.1,hp.2.1,hp.2.2.trans_lt (by linarith [uEps_neg hea])⟩
  have hK : IsCompact K := LocPos.isCompact_centreTriangle _ _
  obtain ⟨paper,dv,mass⟩ := Prio9.bn06_backgroundChart hn huIn hV0 hsolution.1
  have hD : UniqueDiffOn ℝ D := paper.2.1
  have hMono := b0Mono_fromSolution_of_inputs hn hΛ huIn hV0 hsolution
  have hSlope (p : ℝ × ℝ) (hp : p ∈ D) : 0 < slope p :=
    (by norm_num : (0:ℝ) < 1/2).trans_le (hMono p hp).2.1
  have cR : ContDiffOn ℝ 4 rB D := (hsolution.2.1 4).2.1
  have cP : ContDiffOn ℝ 3 φB D := (hsolution.2.1 3).2.2
  have cSlope : ContDiffOn ℝ 3 slope D := DoubleNull.contDiffOn_partialV cR hD
  have cW : ContDiffOn ℝ 3 W D := (hsolution.2.1 3).1
  have cG : ContDiffOn ℝ 3 G D :=
    (cW.div cSlope fun p hp => (hSlope p hp).ne').log
      (fun p hp => (div_pos (paper.2.2.2.2.2.1 p hp) (hSlope p hp)).ne')
  have cL : ContDiffOn ℝ 3 L D := cSlope.log (fun p hp => (hSlope p hp).ne')
  obtain ⟨BR,hBR,bR⟩ := compact_vertical_slice_norm hD hK hKD cR
  obtain ⟨BP,hBP,bP⟩ := compact_vertical_slice_norm hD hK hKD cP
  obtain ⟨BG,hBG,bG⟩ := compact_vertical_slice_norm hD hK hKD cG
  obtain ⟨BL,hBL,bL⟩ := compact_vertical_slice_norm hD hK hKD cL
  refine ⟨BP+(BG+BL+|Real.log 2|)+BR, by positivity, ?_⟩
  intro H hH hHη ε hε
  let a := uEps ε
  let I := Icc (0 : ℝ) H
  let p := fun y : ℝ => (a,a+y)
  obtain ⟨hη,hleft,hright,_⟩ :=
    bnc0903_reference_interval (q := b0c n) hΛ hab hJ huIn huIn1 hε
  have he : 0 < ε := hea.trans_le hε.1
  have hel : ε < 1 := hε.2.trans_lt heb1
  have hanti : a ≤ uEps εa := bn01_strictAntiOn.antitoneOn hea he hε.1
  have seg : MapsTo p I K := by
    intro y hy
    exact ⟨by dsimp [p,a]; linarith, by dsimp [p]; linarith [hy.1],
      by dsimp [p,a] at *; linarith [hy.2]⟩
  have cp {m : ℕ} {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ m f D) :
      ContDiffOn ℝ m (fun y => f (p y)) I :=
    hf.comp (by dsimp only [p]; fun_prop) (fun y hy => hKD (seg hy))
  have cg := cp cG
  have cl := cp cL
  have cr := cp cR
  have cf := cp cP
  have cw : ContDiffOn ℝ 3 (ωC ε) I :=
    (((contDiffOn_const.mul cg).add cl).add contDiffOn_const)
  have cfC : ContDiffOn ℝ 3 (φC ε) I := contDiffOn_const.mul cf
  have hI := uniqueDiffOn_Icc hH
  have sec (y : ℝ) (hy : y ∈ I) : p y ∈ D := hKD (seg hy)
  have slopeAt (y : ℝ) (hy : y ∈ I) :
      derivWithin (rC ε) I y = slope (p y) := by
    simpa only [iteratedDerivWithin_one, Function.iterate_one] using
      shifted_vertical_jets hD hH sec (cR.of_le (by norm_num) :
        ContDiffOn ℝ 1 rB D) hy
  have slope0 (t : ℝ) (ht : t ∈ Ico uIn 0) : slope (t,t)=1/2 := by
    rw [show slope (t,t) = partialV (b0D uIn) (fun p => r (toUV n p)) (t,t) from rfl,
      dv (t,t) ⟨ht.1,le_rfl,ht.2⟩]
    exact (hsolution.2.2 t ht).2.2.2
  have centre := Prio9.bn06_backgroundCentreData (GtMisc.gt19_solution_two paper)
    (fun t ht => by simpa only [toUV,b0VGamma] using (hsolution.2.2 t ht).1)
    slope0
    (fun t ht => by rw [mass (t,t) ⟨ht.1,le_rfl,ht.2⟩]; exact (hsolution.2.2 t ht).2.1)
    (fun t ht => by simpa only [toUV,b0VGamma] using (hsolution.2.2 t ht).2.2.1)
    (fun p hp => (hMono p hp).2.2)
  have hz : (0 : ℝ) ∈ I := ⟨le_rfl,hH.le⟩
  have hdiag : (a,a) ∈ D := by simpa [p] using sec 0 hz
  have hr0 : slope (a,a)=1/2 := slope0 a ⟨hdiag.1,hdiag.2.2⟩
  have hW0 : W (a,a)=1 := (centre.2 (a,a) hdiag rfl).2.2.2.2.1
  have hω0 : ωC ε 0=0 := by
    change (1-ε)^2*Real.log (W (a,a+0)/slope (a,a+0)) +
      Real.log (slope (a,a+0)) + ε*(2-ε)*Real.log 2=0
    rw [add_zero,hW0,hr0,Real.log_div (by norm_num) (by norm_num)]
    have hlog : Real.log (1/2:ℝ) = -Real.log 2 := by
      rw [one_div,Real.log_inv]
    rw [hlog,Real.log_one]
    ring
  refine ⟨cr,cfC,cw,hω0,?_,?_,?_⟩
  · simpa [p,hr0] using slopeAt 0 hz
  · intro y hy
    have hline (v : ℝ) (hv : v ∈ Icc a (a+H)) : (a,v) ∈ D := by
      simpa [p] using sec (v-a) ⟨by linarith [hv.1],by linarith [hv.2]⟩
    have hm : MapsTo (fun z : ℝ => a+z) I (Icc a (a+H)) :=
      fun z hz => ⟨by linarith [hz.1],by linarith [hz.2]⟩
    have dg := GammaCe.solution_logGamma_derivative paper hline
      (fun v hv => hSlope _ (hline v hv)) (hm hy)
    have dadd : HasDerivWithinAt (fun z : ℝ => a+z) 1 I y :=
      (hasDerivWithinAt_id y I).const_add a
    have dg' : HasDerivWithinAt (fun z => G (p z))
        (rB (p y) * (partialV D φB (p y))^2 / slope (p y)) I y := by
      simpa [Function.comp_def,p,G] using dg.comp y dadd hm
    have dV : HasDerivWithinAt (fun z => slope (p z)) (partialV D slope (p y)) I y := by
      have hs := shifted_vertical_jets hD hH sec
        (cSlope.of_le (by norm_num) : ContDiffOn ℝ 1 slope D) hy
      simp only [iteratedDerivWithin_one, Function.iterate_one] at hs
      exact ((cp cSlope).differentiableOn (by norm_num) y hy).hasDerivWithinAt.congr_deriv hs
    have hder := (((dg'.const_mul ((1-ε)^2)).add
      (dV.log (hSlope _ (sec y hy)).ne')).add_const (ε*(2-ε)*Real.log 2)).derivWithin (hI y hy)
    have hr2 : derivWithin (derivWithin (rC ε) I) I y = partialV D slope (p y) := by
      rw [derivWithin_congr slopeAt (slopeAt y hy)]
      exact dV.derivWithin (hI y hy)
    have hp1 : derivWithin (φC ε) I y = (1-ε)*partialV D φB (p y) := by
      have hj := shifted_vertical_jets hD hH sec
        (cP.of_le (by norm_num) : ContDiffOn ℝ 1 φB D) hy
      rw [iteratedDerivWithin_one, Function.iterate_one] at hj
      change derivWithin (fun z => (1-ε)*φB (p z)) I y = _
      rw [← iteratedDerivWithin_one,iteratedDerivWithin_const_mul_field,
        iteratedDerivWithin_one,hj]
    change derivWithin (ωC ε) I y * derivWithin (rC ε) I y =
      derivWithin (derivWithin (rC ε) I) I y +
        rC ε y * (derivWithin (φC ε) I y * derivWithin (φC ε) I y)
    rw [slopeAt y hy,hr2,hp1]
    rw [show derivWithin (ωC ε) I y = _ from hder]
    change _ = partialV D slope (p y) +
      rB (p y) * (((1-ε)*partialV D φB (p y)) * ((1-ε)*partialV D φB (p y)))
    field_simp [(hSlope _ (sec y hy)).ne']
    ring
  have hP : ckNorm 3 H (φC ε) ≤ BP := by
    apply ckNorm_le hBP
    intro j hj y hy
    change |iteratedDerivWithin j (fun y => (1-ε)*φB (p y)) I y| ≤ BP
    rw [iteratedDerivWithin_const_mul_field, abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1-ε)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith)).trans
      ((abs_le_ckNorm cf hj hy).trans (bP a H hH seg))
  have hW : ckNorm 3 H (ωC ε) ≤ BG+BL+|Real.log 2| := by
    apply ckNorm_le (by positivity)
    intro j hj y hy
    have hgj : ContDiffWithinAt ℝ j (fun y => G (p y)) I y :=
      (cg.of_le (by exact_mod_cast hj)).contDiffWithinAt hy
    have hlj : ContDiffWithinAt ℝ j (fun y => L (p y)) I y :=
      (cl.of_le (by exact_mod_cast hj)).contDiffWithinAt hy
    have hgMul : ContDiffWithinAt ℝ j (fun y => (1-ε)^2*G (p y)) I y :=
      contDiffWithinAt_const.mul hgj
    have hjg := (abs_le_ckNorm cg hj hy).trans (bG a H hH seg)
    have hjl := (abs_le_ckNorm cl hj hy).trans (bL a H hH seg)
    have hjg' : |(1-ε)^2 * iteratedDerivWithin j (fun y => G (p y)) I y| ≤ BG := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
      exact (mul_le_of_le_one_left (abs_nonneg _) (by nlinarith [mul_pos he (sub_pos.mpr hel)])).trans hjg
    have hconst : |iteratedDerivWithin j (fun _ : ℝ => ε*(2-ε)*Real.log 2) I y| ≤
        |Real.log 2| := by
      cases j with
      | zero =>
        rw [iteratedDerivWithin_zero, abs_mul, abs_of_nonneg (by nlinarith)]
        exact mul_le_of_le_one_left (abs_nonneg _) (by nlinarith [sq_nonneg (1-ε)])
      | succ j => simp [iteratedDerivWithin_const]
    change |iteratedDerivWithin j (fun y => (1-ε)^2*G (p y)+L (p y)+ε*(2-ε)*Real.log 2) I y| ≤ _
    rw [iteratedDerivWithin_fun_add hy hI
        (hgMul.add hlj) contDiffWithinAt_const,
      iteratedDerivWithin_fun_add hy hI hgMul hlj,
      iteratedDerivWithin_const_mul_field]
    exact (abs_add_le _ _).trans (add_le_add
      ((abs_add_le _ _).trans (add_le_add hjg' hjl)) hconst)
  exact add_le_add (add_le_add hP hW) (bR a H hH seg)

/-- Graph nodes BNC09-Rp-ID and BNC09-10: one choice of the BNC-01 chart is the identity
throughout every corner cone in the compact family and every retained
nonnegative physical cut contains that cone. The unit chart derivative
also preserves its squared lapse. -/
theorem bnc09_prescribed_corner_chart {n : ℕ} (hn : 1 ≤ n)
    {Λ q uIn εa εb ε₂ εStar : ℝ} {P : ℝ → Prop}
    (hΛ : Λ < 0) (hab : εa ≤ εb)
    (huIn : uIn < 0) (huIn1 : |uIn| < 1)
    (hJ : Icc εa εb ⊆ Ioo 0 (bncFamilyCutoff (eps1 uIn) ε₂ εStar P)) :
    let vStar := uEps εa/4
    uEps εa < vStar ∧ vStar < 0 ∧
    ∀ ε ∈ Icc εa εb, ∀ H : ℝ, H ≤ bncCornerEta0 q Λ uIn εa εb →
      ∀ Vcut : ℝ, 0 ≤ Vcut →
      uEps ε+H < bnc01CommonCoordinate n vStar Vcut ∧
      ∀ v ∈ Icc (uEps ε) (uEps ε+H),
        bnc01CommonCoordinate n vStar (b0Vchart n v) = v ∧
        HasDerivAt (bnc01Coordinate vStar (b0Vchart n)) 1 v := by
  intro vStar
  have hea : 0 < εa := (hJ ⟨le_rfl,hab⟩).1
  have hna := uEps_neg hea
  have hvStar : vStar < 0 := by dsimp [vStar]; linarith
  refine ⟨by dsimp [vStar]; linarith,hvStar,?_⟩
  intro ε hε H hH Vcut hVcut
  obtain ⟨_,_,hright,_⟩ := bnc0903_reference_interval (q := q) hΛ hab hJ huIn huIn1 hε
  have he := (hJ hε).1
  have ha := bn01_strictAntiOn.antitoneOn hea he hε.1
  have htop : uEps ε+H < vStar := by dsimp [vStar]; linarith
  have hrightChart : vStar < bnc01CommonCoordinate n vStar Vcut := by
    calc
      vStar = bnc01CommonCoordinate n vStar (b0Vchart n vStar) :=
        (bnc01_common_centre hn hvStar (le_refl vStar)).symm
      _ < _ := (bnc01_common_smooth hn hvStar).2.1 ((b0Vchart_neg hvStar).trans_le hVcut)
  refine ⟨htop.trans hrightChart,?_⟩
  intro v hv
  have hlt := hv.2.trans_lt htop
  refine ⟨bnc01_common_centre hn hvStar hlt.le,?_⟩
  apply (hasDerivAt_id v).congr_of_eventuallyEq
  filter_upwards [Iio_mem_nhds hlt] with w hw
  exact bnc01_coordinate_eq_identity hvStar (bnc01_power_chart hn).1
    (bnc01_power_chart hn).2 (show w ≤ vStar from le_of_lt hw)

/-- Graph nodes BNC09-Rp-ID and BNC09-10: a prescribed Def. 6.1 interior lapse agrees
with the explicit normalized corner lapse on the full original
negative cone, including the centre endpoint. -/
theorem bnc09_prescribed_lapse_trace
    {n : ℕ} (hn : 4 ≤ n) {Λ uIn V0 a ε : ℝ}
    (hΛ : Λ < 0) (huIn : uIn < 0) (hV0 : 0 < V0) (ha : a ∈ Ico uIn 0)
    {Ω2 r φ : ℝ × ℝ → ℝ} (hsolution : IsDoubleNullSolution 3 Λ (b0P n uIn V0) Ω2 r φ ∧
      (∀ k : ℕ, ContDiffOn ℝ k (paperLapse n Ω2) (b0D uIn) ∧
        ContDiffOn ℝ k (fun p => r (toUV n p)) (b0D uIn) ∧
        ContDiffOn ℝ k (fun p => φ (toUV n p)) (b0D uIn)) ∧
      ∀ u ∈ Ico uIn 0, r (u,b0VGamma n u)=0 ∧
        hawkingMass Λ (b0P n uIn V0) Ω2 r (u,b0VGamma n u)=0 ∧
        φ (u,b0VGamma n u)=-b0c n*Real.log (-u) ∧
        partialV (b0P n uIn V0) r (u,b0VGamma n u)/
          (2*(n:ℝ)*|b0VGamma n u|^(2*(n:ℝ)-1))=1/2)
    {O : ℝ → ℝ}
    (hOpos : ∀ v ∈ Ico a 0, 0 < O v) (hO0 : O a=1)
    (hOde : ∀ v ∈ Ico a 0, HasDerivWithinAt (fun t => Real.log (O t))
      (Eps290.interiorLapseCoefficient a ε
        (fun t => r (a,b0Vchart n t)) (fun t => φ (a,b0Vchart n t)) v) (Ico a 0) v) :
    ∀ v ∈ Ico a 0,
      let slope := partialV (b0D uIn) (fun p => r (toUV n p)) (a,v)
      O v = Real.exp ((1-ε)^2*Real.log (paperLapse n Ω2 (a,v)/slope) +
        Real.log slope + ε*(2-ε)*Real.log 2) := by
  obtain ⟨paper,dv,mass⟩ := Prio9.bn06_backgroundChart hn huIn hV0 hsolution.1
  have mono := b0Mono_fromSolution_of_inputs hn hΛ huIn hV0 hsolution
  have hSlope (t : ℝ) (ht : t ∈ Ico uIn 0) :
      partialV (b0D uIn) (fun p => r (toUV n p)) (t,t) = 1/2 := by
    rw [dv (t,t) ⟨ht.1,le_rfl,ht.2⟩]
    exact (hsolution.2.2 t ht).2.2.2
  have centre := Prio9.bn06_backgroundCentreData (GtMisc.gt19_solution_two paper)
    (fun t ht => by simpa only [toUV,b0VGamma] using (hsolution.2.2 t ht).1)
    hSlope
    (fun t ht => by rw [mass (t,t) ⟨ht.1,le_rfl,ht.2⟩]; exact (hsolution.2.2 t ht).2.1)
    (fun t ht => by simpa only [toUV,b0VGamma] using (hsolution.2.2 t ht).2.2.1)
    (fun p hp => (mono p hp).2.2)
  have hdiag : (a,a) ∈ b0D uIn := ⟨ha.1,le_rfl,ha.2⟩
  have hDom (v : ℝ) (hv : v ∈ Ico a 0) : (a,v) ∈ b0D uIn := ⟨ha.1,hv.1,hv.2⟩
  have hPos (v : ℝ) (hv : v ∈ Ico a 0) :
      0 < partialV (b0D uIn) (fun p => r (toUV n p)) (a,v) :=
    (by norm_num : (0:ℝ) < 1/2).trans_le (mono (a,v) (hDom v hv)).2.1
  have hlog := bn02_interior_lapse_formula paper hDom hPos
    (centre.2 _ hdiag rfl).2.2.2.2.1 (hSlope a ha) hOpos hO0 hOde
  intro v hv slope
  have h := hlog v hv
  rw [Real.log_div (hOpos v hv).ne' (hPos v hv).ne'] at h
  rw [← Real.exp_log (hOpos v hv)]
  congr 1
  change Real.log (O v)-Real.log slope = _ at h
  linarith only [h]

end CriticalCollapse.BnChainC
