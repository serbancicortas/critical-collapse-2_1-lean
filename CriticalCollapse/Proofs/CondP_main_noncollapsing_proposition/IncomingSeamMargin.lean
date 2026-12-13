module

public import CriticalCollapse.Proofs.CondP_main_noncollapsing_proposition.FirstStripIntegralBound
public import CriticalCollapse.Proofs.CondP_main_noncollapsing_proposition.FirstStripForcing
public import CriticalCollapse.Proofs.CondP_main_noncollapsing_proposition.LowerSeamMargin
public import CriticalCollapse.Proofs.RrChainA.ClippedClosure

@[expose] public section

namespace CriticalCollapse.Cond

open Set MeasureTheory DoubleNull Geom LocRi191 Elem NCData B0 B0x287

set_option autoImplicit false

/-- The first strip contributes higher incoming order than the negative
Region I integral. The radius equation and the common terminal radius
therefore put the radius at the fixed incoming seam strictly below the
background zero-ray radius (lower M4, L.2399, 2605–09, 2626–29). -/
theorem mainNoncollapsing_incomingSeamMargin
    (hRegion : Skel.P_region_i_epsilon_proposition) (hFirst : Skel.P_region_ii_epsilon_part_1_proposition)
    {n : ℕ} (hn : 4 ≤ n) {Λ : ℝ} (hΛ : Λ < 0) :
    let c := b0c n
    ∀ Cbg > (0:ℝ), ∃ U > 0, ∃ VStar > 0,
    ∀ a ∈ Ico (-U) 0, ∀ V₀ ∈ Ioc (0:ℝ) VStar, ∀ Ob rb φb : ℝ × ℝ → ℝ,
    IsSection3to5Background n c Λ a V₀ Cbg (paperLapse n Ob) (rb ∘ toUV n) (φb ∘ toUV n) Ob rb φb →
    IsDoubleNullSolution 3 Λ (b0P n a V₀) Ob rb φb →
    ∃ e > 0, ∀ ε ∈ Ioo (0:ℝ) (min e (eps1 a)),
    let t := uEps ε
    let s := vCurveEps c Λ ε t
    let D := kM a t s
    ∀ O R Φ : ℝ × ℝ → ℝ, IsDoubleNullSolution 3 Λ D O R Φ →
    HasCenterData D (phiCenterLog (cEps c ε)) O R Φ →
    (∀ w ∈ Icc t s, R (t,w) = rb (toUV n (t,w)) ∧ Φ (t,w) = (1-ε)*φb (toUV n (t,w))) →
    R (a,s) < rb (a,0) := by
  intro c Cbg hCbg
  let α := c^2
  let δ := (1-α)/2
  have hα := (b0Par_c_sq_mem n hn).1.2
  have hδ : 0 < δ := half_pos (sub_pos.mpr hα)
  obtain ⟨k,hk,interior⟩ := mainNoncollapsing_regionIIntegralOrder hRegion hn hΛ
  obtain ⟨UI,hUI,interior⟩ := interior Cbg hCbg
  obtain ⟨US,hUS,VS,hVS,M,hM,strip⟩ := mainNoncollapsing_firstStripForcing hFirst hn hΛ Cbg hCbg
  obtain ⟨_,_,K,hK,coef⟩ := RiEps.epsilonCurveCoefficient_bounds hn hΛ
  obtain ⟨UD,hUD,dom⟩ := RiiOwnerA.riiBc_domain n hn Λ hΛ
  let G := M*K^(1-α)/(1-α)
  have hG : 0 < G := div_pos (mul_pos hM (Real.rpow_pos_of_pos hK _)) (sub_pos.mpr hα)
  let A := (k/G)^δ⁻¹
  have hA : 0 < A := Real.rpow_pos_of_pos (div_pos hk hG) _
  have hcut : G*A^δ = k := by
    dsimp only [A]
    rw [← Real.rpow_mul (div_pos hk hG).le,inv_mul_cancel₀ hδ.ne',Real.rpow_one]
    field_simp
  let U := min (min UI US) (min UD (min A (min (1/2) (1/(2*K)))))
  refine ⟨U,lt_min (lt_min hUI hUS) (lt_min hUD (lt_min hA (lt_min (by norm_num) (by positivity)))),VS,hVS,?_⟩
  intro a ha V₀ hV Ob rb φb hb hs
  have inside {w : ℝ} (hw : U ≤ w) : a ∈ Ico (-w) 0 := ⟨(neg_le_neg hw).trans ha.1,ha.2⟩
  obtain ⟨ei,hei,I⟩ := interior a (inside ((min_le_left _ _).trans (min_le_left _ _))) V₀ hV.1
  obtain ⟨es,hes,S⟩ := strip a (inside ((min_le_left _ _).trans (min_le_right _ _))) V₀ hV Ob rb φb hb hs
  have hDb := dom c (b0c_sq_eq n hn) a (inside ((min_le_right _ _).trans (min_le_left _ _)))
  change regionI c Λ a ∪ CriticalCollapse.regionII c Λ a = b0D a at hDb
  have hUA : U ≤ A := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have rest : U ≤ min (1/2) (1/(2*K)) := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have half := rest.trans (min_le_left _ _)
  refine ⟨min ei (min es (1/16)),lt_min hei (lt_min hes (by norm_num)),?_⟩
  intro ε hε t s D O R Φ hsol hd hdata
  have cut := hε.2.trans_le (min_le_right _ _)
  have hEI := hε.2.trans_le (min_le_min (min_le_left _ _) le_rfl)
  have hES := hε.2.trans_le ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have he16 : ε ≤ 1/16 := hε.2.le.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hat := ((bn01_between_iff ha.2 (by linarith only [ha.1,half]) hε.1).mpr cut).1
  have ht := uEps_neg hε.1
  have hd0 : cEps c ε ≠ 0 := mul_ne_zero (by linarith only [he16]) (b0Par_c_pos n hn).ne'
  let H := vCurveEps c Λ ε
  let kE := curveCoeffEps c Λ ε
  have hKe := coef c ε (b0c_sq_eq n hn) hε.1.le he16
  have ulib (u : ℝ) (hu : u ∈ Icc a t) : |u| ≤ U := by
    rw [abs_of_neg (hu.2.trans_lt ht)]
    linarith only [hu.1,ha.1]
  have hsize (u : ℝ) (hu : u ∈ Icc a t) : kE*|u|^((cEps c ε)^2+1) ≤ 1/2 := by
    have hx := ulib u hu
    have hu0 := abs_pos.mpr (hu.2.trans_lt ht).ne
    have pw := Real.rpow_le_rpow_of_exponent_ge hu0 ((hx.trans half).trans (by norm_num)) (le_add_of_nonneg_left (sq_nonneg (cEps c ε)) : (1:ℝ) ≤ _)
    rw [Real.rpow_one] at pw
    have h := mul_le_mul (show kE ≤ K from hKe.2) pw (Real.rpow_nonneg hu0.le _) hK.le
    have h' := (le_div_iff₀ (show 0 < 2*K by positivity)).mp (hx.trans (rest.trans (min_le_right _ _)))
    linarith only [h,h']
  have huH (u : ℝ) (hu : u ∈ Icc a t) : u < H u := by
    have un := hu.2.trans_lt ht
    have hx := abs_pos.mpr un.ne
    have eq := RrChainA.rrP_curveFormula (Λ := Λ) hd0 u
    rw [show (cEps c ε)^2+2 = ((cEps c ε)^2+1)+1 by ring,Real.rpow_add hx,Real.rpow_one] at eq
    have h := mul_le_mul_of_nonneg_right (hsize u hu) hx.le
    change u < vCurveEps c Λ ε u
    dsimp only [kE] at h
    rw [eq,← mul_assoc]
    rw [abs_of_neg un] at h ⊢
    linarith only [h,un]
  have hts := huH t (right_mem_Icc.mpr hat.le)
  have hs0 : s < 0 := vCurveEps_neg c Λ ε t hΛ hd0 ht
  have hmono (u : ℝ) (hu : u ∈ Icc a t) : H u ≤ s := (RrChainC.rr64bW_curveStrictMono hΛ hd0).monotoneOn
    (hu.2.trans ht.le) ht.le hu.2
  let RI := regionIEps a t c Λ ε
  have hsub : RI ⊆ D := fun p hp => ⟨hp.1,hp.2.1,hp.2.2.1,hp.2.2.2.trans (hmono _ ⟨hp.1,hp.2.1⟩)⟩
  have uniqueI := RrChainA.r63b3_regionIEps_uniqueDiff hat ht hΛ hd0
    ((hsize a (left_mem_Icc.mpr hat.le)).trans_lt (by norm_num))
  have hsi := Model2.isDoubleNullSolution_mono hsol hsub uniqueI
  have hci := hasCenterData_restrict (gtContU_solution_two hsol) hd hsub uniqueI
  have region := I Ob rb φb hb hs ε ⟨hε.1,hEI⟩ O R Φ hsi hci hdata
  have str := S ε ⟨hε.1,hES⟩ O R Φ hsol hd hdata
  let Ω := paperLapse n Ob
  let r := rb ∘ toUV n
  have paper := (B0ChainB.paperChart_solutionAndPartialV hn ha.2 hV.1 hs).1
  have dScope : D ⊆ b0D a := fun p hp => ⟨hp.1,hp.2.2.1,hp.2.2.2.trans_lt hs0⟩
  have psol := Model2.isDoubleNullSolution_mono paper dScope hsol.2.1
  have cen := hDb ▸ hb.2.1
  have pcentre := hasCenterData_restrict (gtContU_solution_two paper) cen dScope hsol.2.1
  let f := fun u w => O (u,w)*R (u,w)-Ω (u,w)*r (u,w)
  have comparison (u : ℝ) (hu : u ∈ Icc a t) : (∫ z in u..s, f u z) ≤ 0 := by
    let x := |u|
    have un := hu.2.trans_lt ht
    have hx : 0 < x := abs_pos.mpr un.ne
    have xU := ulib u hu
    have x1 := (xU.trans half).trans (by norm_num : (1/2:ℝ) ≤ 1)
    have seg : MapsTo (fun z : ℝ => (u,z)) (Icc u s) D := fun z hz => ⟨hu.1,hu.2,hz⟩
    have cont : ContinuousOn (f u) (Icc u s) := ((hsol.2.2.1.continuousOn.mul hsol.2.2.2.1.continuousOn).sub
      (psol.2.2.1.continuousOn.mul psol.2.2.2.1.continuousOn)).comp (continuous_const.prodMk continuous_id).continuousOn seg
    have hH := hmono u hu
    have small := huH u hu
    have hwidth : -(H u) ≤ K*x^2 := by
      dsimp only [H]
      rw [RrChainA.rrP_curveFormula hd0,neg_neg]
      have pw := Real.rpow_le_rpow_of_exponent_ge hx x1 (le_add_of_nonneg_left (sq_nonneg (cEps c ε)) : (2:ℝ) ≤ _)
      rw [Real.rpow_two] at pw
      exact mul_le_mul hKe.2 pw (Real.rpow_nonneg hx.le _) hK.le
    have hS := mainNoncollapsing_firstStripIntegralBound hH hs0 hx hα hM.le hK hε.1.le hwidth
      (cont.mono (Icc_subset_Icc small.le le_rfl)) (fun z hz => str (u,z) ⟨⟨hu.1,hu.2,hz.1,hz.2.trans hs0.le⟩,hz.2⟩)
    have hI := region u hu
    change (∫ z in u..H u, f u z) ≤ -k*ε*x^2 at hI
    change (∫ z in H u..s, f u z) ≤ G*ε*x^(2+δ) at hS
    rw [Real.rpow_add hx,Real.rpow_two] at hS
    have xmax : G*x^δ ≤ k := hcut ▸ mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hx.le (xU.trans hUA) hδ.le) hG.le
    rw [← intervalIntegral.integral_add_adjacent_intervals
      ((cont.mono (Icc_subset_Icc le_rfl hH)).intervalIntegrable_of_Icc small.le)
      ((cont.mono (Icc_subset_Icc small.le le_rfl)).intervalIntegrable_of_Icc hH)]
    nlinarith only [hI,hS,mul_le_mul_of_nonneg_right xmax (mul_nonneg hε.1.le (sq_nonneg x))]
  have houter := intervalIntegral.integral_nonneg (μ := volume) hat.le
    (fun u hu => neg_nonneg.mpr (comparison u hu))
  rw [intervalIntegral.integral_neg] at houter
  have eq := mainNoncollapsing_lowerSeamRadiusDefect hat hts (gtContU_solution_two psol) (gtContU_solution_two hsol)
    pcentre hd (hdata s (right_mem_Icc.mpr hts.le)).1
  change R (a,s)-r (a,s) = -(Λ/2)*(∫ u in a..t, ∫ z in u..s, f u z) at eq
  have order : R (a,s) ≤ r (a,s) := by
    apply sub_nonpos.mp
    rw [eq]
    exact mul_nonpos_of_nonneg_of_nonpos (by linarith only [hΛ]) (neg_nonneg.mp houter)
  have paperPos := mainNoncollapsing_fullBackgroundSlope hn ha.2 hV.1 hb hs (hDb ▸ hb.2.2.2.2.2.1)
  have hp := dScope (show (a,s) ∈ D from ⟨le_rfl,hat.le,hat.le.trans hts.le,le_rfl⟩)
  have partner := mainNoncollapsing_incomingPaperRange (by omega : 1 ≤ n) ha.2 hV.1.le hs paperPos
    (show EqOn (rb ∘ toUV n) r (b0D a) from fun _ _ => rfl) ((cen.1 (a,a) ⟨le_rfl,le_rfl,ha.2⟩).2.mpr rfl)
  exact order.trans_lt ((partner _).mp ⟨s,hp,rfl⟩).2

end CriticalCollapse.Cond
