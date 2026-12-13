module

public import CriticalCollapse.Proofs.CondP_main_noncollapsing_proposition.RegionIRows

@[expose] public section

namespace CriticalCollapse.Cond

open Set B0 B0x287 DoubleNull Elem NCData

set_option autoImplicit false

private theorem garfinkleLogGap {c d : ℝ} (hc : 0 < c) (hd : c/2 ≤ d)
    {p : ℝ × ℝ} (hz : p.2/p.1 ∈ Ioc (0:ℝ) (1/4)) :
    Real.log 2 + 2*(c/2)^2*Real.log (9/8:ℝ) ≤ Real.log (garfinkleGamma d p) := by
  let z := Real.sqrt (p.2/p.1)
  have h : 0 < z := Real.sqrt_pos.mpr hz.1
  have hz2 : z^2 ≤ 1/4 := (Real.sq_sqrt hz.1.le).trans_le hz.2
  have hz1 : z ≤ 1/2 := by nlinarith only [hz2,h]
  let A := (1+z)^2/(4*z)
  have hA : 9/8 ≤ A := by
    apply (le_div_iff₀ (mul_pos (by norm_num) h)).2
    nlinarith only [mul_nonneg (sub_nonneg.mpr hz1) (show 0 ≤ 2-z by linarith)]
  have hA0 : 0 < A := (by norm_num : (0:ℝ) < 9/8).trans_le hA
  change _ ≤ Real.log (2*A^(2*d^2))
  rw [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hA0 _).ne',Real.log_rpow hA0]
  have hsq : (c/2)^2 ≤ d^2 := pow_le_pow_left₀ (half_pos hc).le hd 2
  exact add_le_add (le_refl (Real.log 2)) (mul_le_mul (mul_le_mul_of_nonneg_left hsq (by norm_num : (0:ℝ) ≤ 2))
    (Real.log_le_log (by norm_num) hA) (Real.log_nonneg (by norm_num)) (by positivity))

private theorem logGammaContraction {e l b g k : ℝ} (he : e ∈ Ioo (0:ℝ) 1)
    (hk : 0 < k) (hmodel : Real.log 2 + 4*k ≤ g) (hclose : |l-g| ≤ k)
    (hdiff : |l-(e*(2-e)*Real.log 2+(1-e)^2*b)| ≤ e*k) :
    l+k*e ≤ b := by
  let B := b-Real.log 2
  have hres := (abs_le.mp hdiff).2
  have hbase : 2*k ≤ (1-e)^2*B := by
    dsimp only [B]
    nlinarith only [hres,(abs_le.mp hclose).1,hmodel,mul_le_mul_of_nonneg_right he.2.le hk.le]
  have hB : 0 ≤ B := nonneg_of_mul_nonneg_right ((by positivity : 0 ≤ 2*k).trans hbase)
    (sq_pos_of_ne_zero (sub_pos.mpr he.2).ne')
  have hsmall : (1-e)^2 ≤ 1 := by nlinarith only [mul_nonneg he.1.le (sub_nonneg.mpr he.2.le),he.1]
  have hB2 : 2*k ≤ B := hbase.trans (mul_le_of_le_one_left hB hsmall)
  have hdrop := mul_le_mul_of_nonneg_left hB2 he.1.le
  have hmore := mul_nonneg (mul_nonneg he.1.le (sub_nonneg.mpr he.2.le)) hB
  dsimp only [B] at hdrop hmore
  nlinarith only [hres,hdrop,hmore]

/-- On the part of the perturbed Region I with v/u at most one quarter,
the normalized lapse has a signed logarithmic gap proportional to epsilon.
The cutoff in incoming time and the gap coefficient are uniform in the
background, epsilon and the chosen development with the prescribed data.
This compares the actual fields at the same paper label (L.2399, 2498–2526). -/
theorem mainNoncollapsing_regionIGammaOrder (hRegion : Skel.P_region_i_epsilon_proposition)
    {n : ℕ} (hn : 4 ≤ n) {Λ : ℝ} (hΛ : Λ < 0) :
    let c := b0c n
    ∃ U > 0, ∃ k > 0, ∀ a ∈ Ico (-U) 0, ∀ V₀ > (0:ℝ),
    ∃ e > 0, ∀ Cbg > (0:ℝ), ∀ Ob rb φb : ℝ × ℝ → ℝ,
    IsSection3to5Background n c Λ a V₀ Cbg (paperLapse n Ob) (rb ∘ toUV n) (φb ∘ toUV n) Ob rb φb →
    ∀ ε ∈ Ioo (0:ℝ) (min e (eps1 a)),
    let t := uEps ε
    let D := regionIEps a t c Λ ε
    ∀ O R Φ : ℝ × ℝ → ℝ, IsDoubleNullSolution 3 Λ D O R Φ →
    HasCenterData D (phiCenterLog (cEps c ε)) O R Φ →
    (∀ w ∈ Icc t (vCurveEps c Λ ε t), R (t,w) = rb (toUV n (t,w)) ∧ Φ (t,w) = (1-ε)*φb (toUV n (t,w))) →
    ∀ p ∈ D, p.2/p.1 ≤ 1/4 →
      Real.log (lapseGamma D O R p) + k*ε ≤
        Real.log (lapseGamma (b0D a) (paperLapse n Ob) (rb ∘ toUV n) p) := by
  intro c
  obtain ⟨η₀,hη₀,H⟩ := hRegion n hn Λ hΛ
  have hc := b0Par_c_pos n hn
  have hα : 0 < 2-alphaC c := by
    change 0 < 2-c^2*(c^2+1)
    nlinarith only [mul_pos (sub_pos.mpr (b0Par_c_sq_mem n hn).1.2) (show 0 < c^2+2 by positivity)]
  let η := min η₀ (2-alphaC c)
  have hη := lt_min hη₀ hα
  obtain ⟨UR,hUR,C,hC,build⟩ := H η ⟨hη,min_le_left _ _⟩
  let β := 2 - alphaC c - η/(10*(n:ℝ))
  have hnR : (4:ℝ) ≤ n := by exact_mod_cast hn
  have hβ : 0 < β := by
    apply sub_pos.mpr ((div_lt_iff₀ (by positivity : 0 < 10*(n:ℝ))).2 ?_)
    exact (min_le_right _ _).trans_lt (lt_mul_of_one_lt_right hα (by linarith))
  let k := 2*(c/2)^2*Real.log (9/8:ℝ)/4
  have hk : 0 < k := by dsimp [k]; positivity
  let A := (k/C)^β⁻¹
  have hA : 0 < A := Real.rpow_pos_of_pos (div_pos hk hC) _
  have hCut : C*A^β = k := by
    dsimp only [A]
    rw [← Real.rpow_mul (div_pos hk hC).le,inv_mul_cancel₀ hβ.ne',Real.rpow_one]
    field_simp
  let U := min UR (min (1/2:ℝ) A)
  refine ⟨U,lt_min hUR (lt_min (by norm_num) hA),k,hk,?_⟩
  intro a ha V₀ hV
  obtain ⟨_,_,row⟩ := build a ⟨(neg_le_neg (min_le_left _ _)).trans ha.1,ha.2⟩
  obtain ⟨e,he,_,row⟩ := row V₀ hV
  refine ⟨min e (1/2),lt_min he (by norm_num),?_⟩
  intro Cbg hCbg Ob rb φb hBg ε hε t D O R Φ hs hd hData
  have het : ε < min e (eps1 a) := hε.2.trans_le (min_le_min (min_le_left _ _) le_rfl)
  have heh : ε < 1/2 := hε.2.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have he1 : ε < 1 := heh.trans (by norm_num)
  have hdmin : c/2 ≤ cEps c ε := by
    change c/2 ≤ (1-ε)*c
    nlinarith only [mul_pos (sub_pos.mpr heh) hc]
  obtain ⟨src,_,hsD,_,hR,hP,_,hd',_,_,_,hNull,hDelt,_⟩ :=
    row Cbg hCbg Ob rb φb hBg ε ⟨hε.1,het⟩
  have ht := uEps_neg hε.1
  have hat : a < t := ((bn01_between_iff ha.2 (by
    have hU : U ≤ 1/2 := (min_le_right _ _).trans (min_le_left _ _)
    linarith only [ha.1,hU]) hε.1).mpr
      (hε.2.trans_le (min_le_right _ _))).1
  obtain ⟨ho,hr,_⟩ := mainNoncollapsing_regionIMatching_of_source hΛ ht hat.le src hsD hs hd hd' hR hP hData
  intro p hp hratio
  have hu := hp.2.1.trans_lt ht
  have hv := hp.2.2.2.trans_lt (vCurveEps_neg c Λ ε p.1 hΛ ((half_pos hc).trans_le hdmin).ne' hu)
  have hx : 0 < |p.1| := abs_pos.mpr hu.ne
  have hxU : |p.1| ≤ U := by rw [abs_of_neg hu]; linarith only [hp.1,ha.1]
  have hx1 : |p.1| ≤ 1 := (hxU.trans ((min_le_right _ _).trans (min_le_left _ _))).trans (by norm_num)
  have hxA := hxU.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hscale : C*|p.1|^β ≤ k := hCut ▸ mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hx.le hxA hβ.le) hC.le
  have hdmax : cEps c ε ≤ c := mul_le_of_le_one_left hc.le (by linarith only [hε.1])
  have hdsq := pow_le_pow_left₀ ((half_pos hc).trans_le hdmin).le hdmax 2
  have hβ' : β ≤ 2-alphaC (cEps c ε) := by
    dsimp only [β,alphaC]
    have hm := mul_le_mul hdsq (add_le_add hdsq (le_refl (1:ℝ))) (by positivity : 0 ≤ (cEps c ε)^2+1) (sq_nonneg c)
    linarith only [hm,div_nonneg hη.le (show 0 ≤ 10*(n:ℝ) by positivity)]
  have hmodel := garfinkleLogGap hc hdmin (p := p) ⟨div_pos_of_neg_of_neg hv hu,hratio⟩
  have hfield : lapseGamma D O R p = Model2.renormLapse D src.OmegaEpsSq src.radiusEps p := by
    change O p / partialV D R p = _
    rw [ho hp,partialV_congr hr hp]
    rfl
  rw [hfield]
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hLog,_⟩ := hNull p hp
  have hErr := (hDelt p hp).2.1
  apply logGammaContraction ⟨hε.1,he1⟩ hk (g := Real.log (garfinkleGamma (cEps c ε) p))
  · convert hmodel using 1
    dsimp [k]
    ring
  · exact hLog.trans ((mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hx hx1 hβ') hC.le).trans hscale)
  · exact hErr.trans (by simpa only [mul_left_comm,mul_assoc] using mul_le_mul_of_nonneg_left hscale hε.1.le)

end CriticalCollapse.Cond
