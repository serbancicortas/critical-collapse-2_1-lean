module

public import CriticalCollapse.Proofs.CondP_main_noncollapsing_proposition.RegionIRadiusForcing

@[expose] public section

namespace CriticalCollapse.Cond

open Set MeasureTheory B0 B0x287 DoubleNull Elem NCData

set_option autoImplicit false

private theorem sectionIntegralUpper {u v : ℝ} {f : ℝ → ℝ} {K : ℝ}
    (huv : u ≤ v) (hc : ContinuousOn f (Icc u v)) (h : ∀ z ∈ Icc u v, f z ≤ K) :
    (∫ z in u..v, f z) ≤ (v-u)*K := by
  have H := intervalIntegral.integral_mono_on (μ := volume) huv
    (hc.intervalIntegrable_of_Icc huv) (intervalIntegrable_const (b := v)) h
  simpa only [intervalIntegral.integral_const,smul_eq_mul] using H

private theorem sectionIntegralGap {u h k ε : ℝ} (hu : u < 0) (hh : u/8 ≤ h)
    (hk : 0 < k) (he : 0 < ε) (hsmall : k*ε ≤ 1)
    {f g G v r : ℝ → ℝ} (hc : ContinuousOn f (Icc u h))
    (hm : MonotoneOn G (Icc u h)) (hg0 : 1 ≤ G (u/4))
    (hg : ∀ z ∈ Icc u h, 0 ≤ g z ∧ g z = G z*v z*r z)
    (hv : ∀ z ∈ Icc u h, v z ∈ Icc (1/8:ℝ) 1)
    (hr : ∀ z ∈ Icc u h, (z-u)/8 ≤ r z ∧ r z ≤ -u)
    (hweak : ∀ z ∈ Icc u h, f z ≤ (Real.exp (k/16384*ε)-1)*g z)
    (hstrong : ∀ z ∈ Icc (u/4) h, f z ≤ (Real.exp (-(k*ε))-1)*g z) :
    (∫ z in u..h, f z) ≤ -(k/4096)*ε*|u|^2 := by
  let b := u/4
  let d := u/8
  let x := -u
  let B := G b
  have hx : 0 < x := neg_pos.mpr hu
  have hub : u ≤ b := by dsimp [b]; linarith
  have hbd : b ≤ d := by dsimp [b,d]; linarith
  have hbh := hbd.trans hh
  have inB : b ∈ Icc u h := ⟨hub,hbh⟩
  have hB : 0 < B := zero_lt_one.trans_le hg0
  have e := mul_pos hk he
  have w : Real.exp (k/16384*ε)-1 ≤ k*ε/8192 := by
    have hp : 0 ≤ k/16384*ε := by positivity
    have hbnd := Real.abs_exp_sub_one_le (x := k/16384*ε) (by rw [abs_of_nonneg hp]; linarith only [hsmall])
    rw [abs_of_nonneg hp] at hbnd
    linarith only [(le_abs_self _).trans hbnd]
  have s : Real.exp (-(k*ε))-1 ≤ -(k*ε)/2 := by
    rw [Real.exp_neg]
    have h := inv_anti₀ (by positivity : 0 < k*ε+1) (Real.add_one_le_exp (k*ε))
    have hl : (k*ε+1)⁻¹ ≤ 1-k*ε/2 := by
      rw [inv_le_iff_one_le_mul₀ (by positivity)]
      nlinarith only [mul_nonneg e.le (sub_nonneg.mpr hsmall)]
    linarith only [h.trans hl]
  have upper {l m : ℝ} (hl : u ≤ l) (hmh : m ≤ h) (hlm : l ≤ m) {K : ℝ}
      (H : ∀ z ∈ Icc l m, f z ≤ K) := sectionIntegralUpper hlm (hc.mono (Icc_subset_Icc hl hmh)) H
  have h₁ : (∫ z in u..b, f z) ≤ (b-u)*(k*ε/8192*(B*x)) := by
    apply upper le_rfl hbh hub
    intro z hz
    have hz' : z ∈ Icc u h := ⟨hz.1,hz.2.trans hbh⟩
    have hrz := hr z hz'
    have hr0 : 0 ≤ r z := by linarith only [hrz.1,hz.1]
    have hG := hm hz' inB hz.2
    have hgv := mul_le_mul hG (hv z hz').2 (by linarith only [(hv z hz').1]) hB.le
    have hgz : g z ≤ B*x := by
      rw [(hg z hz').2]
      simpa only [mul_one] using mul_le_mul hgv hrz.2 hr0 (by simpa using hB.le)
    exact (hweak z hz').trans (mul_le_mul w hgz (hg z hz').1 (by positivity))
  have h₂ : (∫ z in b..d, f z) ≤ (d-b)*(-(k*ε)/2*(B*(3*x/256))) := by
    apply upper hub hh hbd
    intro z hz
    have hz' : z ∈ Icc u h := ⟨hub.trans hz.1,hz.2.trans hh⟩
    have hG := hm inB hz' hz.1
    have hrz : 3*x/32 ≤ r z := by
      dsimp only [b] at hz
      dsimp only [x]
      linarith only [(hr z hz').1,hz.1]
    have hgv := mul_le_mul hG (hv z hz').1 (by norm_num) (hB.le.trans hG)
    have hgz : B*(3*x/256) ≤ g z := by
      rw [(hg z hz').2]
      calc
        _ = (B*(1/8))*(3*x/32) := by ring
        _ ≤ _ := mul_le_mul hgv hrz (by positivity) (mul_nonneg (hB.le.trans hG) (by linarith only [(hv z hz').1]))
    exact (hstrong z ⟨hz.1,hz'.2⟩).trans ((mul_le_mul_of_nonneg_right s (hg z hz').1).trans
      (mul_le_mul_of_nonpos_left hgz (by linarith only [e])))
  have h₃ : (∫ z in d..h, f z) ≤ 0 := by
    have H := upper (hub.trans hbd) le_rfl hh (K := 0) (fun z hz =>
      (hstrong z ⟨hbd.trans hz.1,hz.2⟩).trans (mul_nonpos_of_nonpos_of_nonneg
        (s.trans (by linarith only [e])) (hg z ⟨(hub.trans hbd).trans hz.1,hz.2⟩).1))
    simpa using H
  have int {l m : ℝ} (hl : u ≤ l) (hmh : m ≤ h) (hlm : l ≤ m) :=
    (hc.mono (Icc_subset_Icc hl hmh)).intervalIntegrable_of_Icc (μ := volume) hlm
  rw [← intervalIntegral.integral_add_adjacent_intervals (int le_rfl hh (hub.trans hbd)) (int (hub.trans hbd) le_rfl hh),
    ← intervalIntegral.integral_add_adjacent_intervals (int le_rfl hbh hub) (int hub hh hbd),abs_of_neg hu]
  have hex := mul_nonneg (mul_nonneg e.le (sq_nonneg u)) (sub_nonneg.mpr hg0)
  dsimp only [b,d,x,B] at h₁ h₂
  nlinarith only [h₁,h₂,h₃,hex,mul_nonneg e.le (sq_nonneg u)]

private theorem sectionBackgroundBounds {a u h c Λ : ℝ} {O r φ : ℝ × ℝ → ℝ}
    (hu : u < 0) (hh : u/8 ≤ h) (hneg : h < 0) (ha : a ≤ u)
    (hs : IsDoubleNullSolution 3 Λ (b0D a) O r φ) (hd : HasCenterData (b0D a) (phiCenterLog c) O r φ)
    (hv : ∀ z ∈ Icc u h, partialV (b0D a) r (u,z) ∈ Icc (1/8:ℝ) 1) :
    let G := fun z => lapseGamma (b0D a) O r (u,z)
    MonotoneOn G (Icc u h) ∧ 1 ≤ G (u/4) ∧
      ∀ z ∈ Icc u h, (z-u)/8 ≤ r (u,z) ∧ r (u,z) ≤ -u := by
  intro G
  have uh : u ≤ h := by linarith only [hu,hh]
  have line : MapsTo (fun z : ℝ => (u,z)) (Icc u h) (b0D a) :=
    fun _ hz => ⟨ha,hz.1,hz.2.trans_lt hneg⟩
  have ps (z : ℝ) (hz : z ∈ Icc u h) : 0 < partialV (b0D a) r (u,z) := (by norm_num : (0:ℝ)<1/8).trans_le (hv z hz).1
  have der (z : ℝ) (hz : z ∈ Icc u h) := GammaCe.solution_logGamma_derivative hs line ps hz
  have ml := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc u h)
    (fun z hz => (der z hz).continuousWithinAt) (fun z hz => (der z (interior_subset hz)).mono interior_subset)
    (fun z hz => div_nonneg (mul_nonneg (hd.1 _ (line (interior_subset hz))).1 (sq_nonneg _))
      (ps z (interior_subset hz)).le)
  have pos (z : ℝ) (hz : z ∈ Icc u h) : 0 < G z := div_pos (hs.2.2.2.2.2.1 _ (line hz)) (ps z hz)
  have mono : MonotoneOn G (Icc u h) := fun x hx y hy hxy =>
    (Real.log_le_log_iff (pos x hx) (pos y hy)).mp (ml hx hy hxy)
  have huI : u ∈ Icc u h := left_mem_Icc.mpr uh
  have hd0 := hd.2 (u,u) (line huI) rfl
  have g0 : G u = 2 := by change O (u,u) / _ = 2; rw [hd0.1,hd0.2.2.2.2.1]; norm_num
  have r0 := (hd.1 _ (line huI)).2.mpr rfl
  have ru (z : ℝ) (hz : z ∈ Icc u h) := Bnc181.hasDerivWithinAt_slice_v
    (hs.2.2.2.1.differentiableOn (by norm_num) _ (line hz)) line
  have inside (z : ℝ) (hz : z ∈ interior (Icc u h)) :=
    (ru z (interior_subset hz)).hasDerivAt (mem_interior_iff_mem_nhds.mp hz)
  refine ⟨mono,?_,?_⟩
  · have h := mono huI (show u/4 ∈ Icc u h by constructor <;> linarith only [hh,hu]) (by linarith only [hu])
    linarith only [h,g0]
  · intro z hz
    have C := fun w hw => (ru w hw).continuousWithinAt
    have diff : DifferentiableOn ℝ (fun w => r (u,w)) (interior (Icc u h)) := fun w hw => (inside w hw).differentiableAt.differentiableWithinAt
    have low := (convex_Icc u h).mul_sub_le_image_sub_of_le_deriv C diff
      (fun w hw => (inside w hw).deriv.symm ▸ (hv w (interior_subset hw)).1) u huI z hz hz.1
    have high := (convex_Icc u h).image_sub_le_mul_sub_of_deriv_le C diff
      (fun w hw => (inside w hw).deriv.symm ▸ (hv w (interior_subset hw)).2) u huI z hz hz.1
    dsimp only at r0 low high
    constructor <;> linarith only [r0,low,high,hz.2,hneg]

/-- The lapse times radius difference has a strictly negative outgoing integral
from the centre up to the actual perturbed matching curve. Its margin is
uniform on the entire time interval, including the fixed incoming slice
and the terminal slice (lower M4, L.2399, 2498–2526, 2626–29). -/
theorem mainNoncollapsing_regionIIntegralOrder (hRegion : Skel.P_region_i_epsilon_proposition)
    {n : ℕ} (hn : 4 ≤ n) {Λ : ℝ} (hΛ : Λ < 0) :
    let c := b0c n
    ∃ k > 0, ∀ Cbg > (0:ℝ), ∃ U > 0,
    ∀ a ∈ Ico (-U) 0, ∀ V₀ > (0:ℝ), ∃ e > 0, ∀ Ob rb φb : ℝ × ℝ → ℝ,
    IsSection3to5Background n c Λ a V₀ Cbg (paperLapse n Ob) (rb ∘ toUV n) (φb ∘ toUV n) Ob rb φb →
    IsDoubleNullSolution 3 Λ (b0P n a V₀) Ob rb φb →
    ∀ ε ∈ Ioo (0:ℝ) (min e (eps1 a)),
    let t := uEps ε
    let D := regionIEps a t c Λ ε
    let r := rb ∘ toUV n
    let Ω := paperLapse n Ob
    ∀ O R Φ : ℝ × ℝ → ℝ, IsDoubleNullSolution 3 Λ D O R Φ →
    HasCenterData D (phiCenterLog (cEps c ε)) O R Φ →
    (∀ w ∈ Icc t (vCurveEps c Λ ε t), R (t,w) = r (t,w) ∧ Φ (t,w) = (1-ε)*φb (toUV n (t,w))) →
    ∀ u ∈ Icc a t, (∫ z in u..vCurveEps c Λ ε u, (O (u,z)*R (u,z)-Ω (u,z)*r (u,z))) ≤
      -k*ε*|u|^2 := by
  intro c
  obtain ⟨k,hk,force⟩ := mainNoncollapsing_regionIForcingOrder hRegion hn hΛ
  refine ⟨k/4096,by positivity,?_⟩
  intro Cbg hCbg
  obtain ⟨UF,hUF,F⟩ := force Cbg hCbg (k/16384) (by positivity)
  obtain ⟨UR,hUR,E⟩ := mainNoncollapsing_regionIRadiusErrors hRegion hn hΛ Cbg hCbg (1/8) (by norm_num)
  obtain ⟨UD,hUD,dom⟩ := RiiOwnerA.riiBc_domain n hn Λ hΛ
  obtain ⟨_,_,K,hK,coef⟩ := RiEps.epsilonCurveCoefficient_bounds hn hΛ
  let U := min (min UF UR) (min UD (min 1 (1/(8*K))))
  refine ⟨U,lt_min (lt_min hUF hUR) (lt_min hUD (lt_min one_pos (by positivity))),?_⟩
  intro a ha V₀ hV
  have inside {v : ℝ} (hv : U ≤ v) : a ∈ Ico (-v) 0 := ⟨(neg_le_neg hv).trans ha.1,ha.2⟩
  obtain ⟨ef,hef,F⟩ := F a (inside ((min_le_left _ _).trans (min_le_left _ _))) V₀ hV
  obtain ⟨er,her,E⟩ := E a (inside ((min_le_left _ _).trans (min_le_right _ _))) V₀ hV
  have hDb := dom c (b0c_sq_eq n hn) a (inside ((min_le_right _ _).trans (min_le_left _ _)))
  change regionI c Λ a ∪ regionII c Λ a = b0D a at hDb
  let e := min (min ef er) (min (1/16) k⁻¹)
  refine ⟨e,lt_min (lt_min hef her) (lt_min (by norm_num) (inv_pos.mpr hk)),?_⟩
  intro Ob rb φb hb hs ε hε t D r Ω O R Φ hsol hd hdata u hu
  have he' {x : ℝ} (hx : e ≤ x) : ε ∈ Ioo (0:ℝ) (min x (eps1 a)) := ⟨hε.1,hε.2.trans_le (min_le_min hx le_rfl)⟩
  have he16 : ε ≤ 1/16 := hε.2.le.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have he1 : ε ≤ 1 := he16.trans (by norm_num)
  have heK : k*ε ≤ 1 := by
    have h : ε ≤ k⁻¹ := hε.2.le.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    simpa only [mul_inv_cancel₀ hk.ne'] using mul_le_mul_of_nonneg_left h hk.le
  have fu := F Ob rb φb hb hs ε (he' ((min_le_left _ _).trans (min_le_left _ _))) O R Φ hsol hd hdata
  have erows := E Ob rb φb hb hs ε (he' ((min_le_left _ _).trans (min_le_right _ _))) O R Φ hsol hd hdata
  have hpaper := (B0ChainB.paperChart_solutionAndPartialV hn ha.2 hV hs).1
  change IsDoubleNullSolution 3 Λ (b0D a) Ω r (φb ∘ toUV n) at hpaper
  have hcB := hDb ▸ hb.2.1
  have un := hu.2.trans_lt (uEps_neg hε.1)
  have hx := abs_pos.mpr un.ne
  have hxU : |u| ≤ U := by rw [abs_of_neg un]; linarith only [hu.1,ha.1]
  have hx1 := hxU.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hxK : |u| ≤ 1/(8*K) := hxU.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hd0 := mul_ne_zero (show 1-ε ≠ 0 by linarith only [he16]) (b0Par_c_pos n hn).ne'
  let h := vCurveEps c Λ ε u
  have hhneg : h < 0 := vCurveEps_neg c Λ ε u hΛ hd0 un
  have hh : u/8 ≤ h := by
    have hpow := Real.rpow_le_rpow_of_exponent_ge hx hx1 (le_add_of_nonneg_left (sq_nonneg (cEps c ε)) : (2:ℝ) ≤ _)
    rw [Real.rpow_two] at hpow
    have H := mul_le_mul (coef c ε (b0c_sq_eq n hn) hε.1.le he16).2 hpow (Real.rpow_nonneg hx.le _) hK.le
    have small := (le_div_iff₀ (by positivity : 0 < 8*K)).mp hxK
    change u/8 ≤ vCurveEps c Λ ε u
    rw [RrChainA.rrP_curveFormula hd0]
    have h := mul_le_mul_of_nonneg_right small hx.le
    rw [abs_of_neg un] at H h ⊢
    nlinarith only [H,h]
  have line : MapsTo (fun z : ℝ => (u,z)) (Icc u h) D := fun z hz => ⟨hu.1,hu.2,hz⟩
  have bline : MapsTo (fun z : ℝ => (u,z)) (Icc u h) (b0D a) := fun z hz => ⟨hu.1,hz.1,hz.2.trans_lt hhneg⟩
  let v := fun z => partialV (b0D a) r (u,z)
  let G := fun z => lapseGamma (b0D a) Ω r (u,z)
  have hv (z : ℝ) (hz : z ∈ Icc u h) : v z ∈ Icc (1/8:ℝ) 1 := by
    obtain ⟨hsl,herr,_⟩ := erows (u,z) (line hz)
    change |partialV D R (u,z)-v z| ≤ _ at herr
    constructor <;> linarith only [hsl.1,hsl.2,(abs_le.mp herr).1,(abs_le.mp herr).2,he1]
  obtain ⟨hm,hg₀,hr⟩ := sectionBackgroundBounds un hh hhneg hu.1 hpaper hcB hv
  have cont {f : ℝ × ℝ → ℝ} {B : Set (ℝ × ℝ)} (hc : ContinuousOn f B)
      (hB : MapsTo (fun z : ℝ => (u,z)) (Icc u h) B) :=
    hc.comp (continuous_const.prodMk continuous_id).continuousOn hB
  apply sectionIntegralGap (g := fun z => Ω (u,z)*r (u,z)) (G := G) (v := v) (r := fun z => r (u,z))
    un hh hk hε.1 heK
    (((cont hsol.2.2.1.continuousOn line).mul (cont hsol.2.2.2.1.continuousOn line)).sub
      ((cont hpaper.2.2.1.continuousOn bline).mul (cont hpaper.2.2.2.1.continuousOn bline))) hm hg₀ _ hv hr
  · intro z hz
    have row := (fu (u,z) (line hz)).1
    change O (u,z)*R (u,z)-Ω (u,z)*r (u,z) ≤ (_-1)*(Ω (u,z)*r (u,z))
    rw [sub_mul,one_mul]
    exact sub_le_sub_right row _
  · intro z hz
    have mem : z ∈ Icc u h := ⟨(show u ≤ u/4 by linarith only [un]).trans hz.1,hz.2⟩
    have rat : z/u ≤ 1/4 := (div_le_iff_of_neg un).mpr (by linarith only [hz.1])
    have row := (fu (u,z) (line mem)).2 rat
    change O (u,z)*R (u,z)-Ω (u,z)*r (u,z) ≤ (_-1)*(Ω (u,z)*r (u,z))
    rw [sub_mul,one_mul]
    exact sub_le_sub_right row _
  · intro z hz
    refine ⟨mul_nonneg (hpaper.2.2.2.2.2.1 _ (bline hz)).le (hcB.1 _ (bline hz)).1,?_⟩
    change _ = (Ω (u,z)/v z*v z)*r (u,z)
    rw [div_mul_cancel₀ _ ((by norm_num : (0:ℝ)<1/8).trans_le (hv z hz).1).ne']

end CriticalCollapse.Cond
