module

public import CriticalCollapse.Proofs.CondP_main_noncollapsing_proposition.RegionIGammaOrder
public import CriticalCollapse.Proofs.CondP_main_noncollapsing_proposition.ExteriorBackground
public import CriticalCollapse.Proofs.RrChainB.WeightGeometry

@[expose] public section

namespace CriticalCollapse.Cond

open Set B0 B0x287 DoubleNull Elem NCData

set_option autoImplicit false

private theorem paperRadiusUpper {n : ℕ} (hn : 4 ≤ n) {a V₀ Cbg Λ : ℝ}
    (hV : 0 < V₀) {O r φ : ℝ × ℝ → ℝ}
    (hb : IsSection3to5Background n (b0c n) Λ a V₀ Cbg
      (paperLapse n O) (r ∘ toUV n) (φ ∘ toUV n) O r φ)
    (hs : IsDoubleNullSolution 3 Λ (b0P n a V₀) O r φ)
    (hpos : ∀ p ∈ b0P n a V₀, 0 < partialV (b0P n a V₀) r p)
    {p : ℝ × ℝ} (hp : p ∈ b0D a) : r (toUV n p) ≤ Cbg*|p.1| := by
  let W := b0Vchart n p.2
  have hW : W < 0 := b0Vchart_neg hp.2.2
  have hu := hp.2.1.trans_lt hp.2.2
  have hl := (b0Vchart_le_iff (by omega : 1 ≤ n) hu hp.2.2).mpr hp.2.1
  have line : MapsTo (fun z : ℝ => (p.1,z)) (Icc W 0) (b0P n a V₀) :=
    fun _ hz => ⟨hp.1,hu,hl.trans hz.1,hz.2.trans hV.le⟩
  have der (z : ℝ) (hz : z ∈ Icc W 0) := Bnc181.hasDerivWithinAt_slice_v
    (hs.2.2.2.1.differentiableOn (by norm_num) _ (line hz)) line
  have mono := strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc W 0)
    (fun z hz => (der z hz).continuousWithinAt)
    (fun z hz => (der z (interior_subset hz)).mono interior_subset)
    (fun z hz => hpos _ (line (interior_subset hz)))
  have hE : (p.1,0) ∈ regionExt a V₀ := ⟨hp.1,hu,le_rfl,hV.le⟩
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,hsize,_⟩ := hb.2.2.2.2.2.2.2 (p.1,0) hE
  exact (mono (left_mem_Icc.mpr hW.le) (right_mem_Icc.mpr hW.le) hW).le.trans
    ((le_abs_self _).trans hsize)

private theorem powerCut {C β τ : ℝ} (hC : 0 < C) (hβ : 0 < β) (hτ : 0 < τ) :
    ∃ A > 0, ∀ x ∈ Ioc (0:ℝ) A, C*x^β ≤ τ := by
  let A := (τ/C)^β⁻¹
  have heq : C*A^β = τ := by
    dsimp only [A]
    rw [← Real.rpow_mul (div_pos hτ hC).le,inv_mul_cancel₀ hβ.ne',Real.rpow_one]
    field_simp
  exact ⟨A,Real.rpow_pos_of_pos (div_pos hτ hC) _,fun x hx =>
    heq ▸ mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hx.1.le hx.2 hβ.le) hC.le⟩

/-- Throughout Region I the outgoing slope error is arbitrarily small relative
to epsilon after shrinking the incoming-time cutoff. The radius error has
the same gain relative to epsilon times the background radius. The loss in
the audited powers is absorbed using the actual perturbed curve barrier. -/
theorem mainNoncollapsing_regionIRadiusErrors (hRegion : Skel.P_region_i_epsilon_proposition)
    {n : ℕ} (hn : 4 ≤ n) {Λ : ℝ} (hΛ : Λ < 0) :
    let c := b0c n
    ∀ Cbg > (0:ℝ), ∀ τ > (0:ℝ), ∃ U > 0, ∀ a ∈ Ico (-U) 0, ∀ V₀ > (0:ℝ),
    ∃ e > 0, ∀ Ob rb φb : ℝ × ℝ → ℝ,
    IsSection3to5Background n c Λ a V₀ Cbg (paperLapse n Ob) (rb ∘ toUV n) (φb ∘ toUV n) Ob rb φb →
    IsDoubleNullSolution 3 Λ (b0P n a V₀) Ob rb φb →
    ∀ ε ∈ Ioo (0:ℝ) (min e (eps1 a)),
    let t := uEps ε
    let D := regionIEps a t c Λ ε
    let r := rb ∘ toUV n
    ∀ O R Φ : ℝ × ℝ → ℝ, IsDoubleNullSolution 3 Λ D O R Φ →
    HasCenterData D (phiCenterLog (cEps c ε)) O R Φ →
    (∀ w ∈ Icc t (vCurveEps c Λ ε t), R (t,w) = r (t,w) ∧ Φ (t,w) = (1-ε)*φb (toUV n (t,w))) →
    ∀ p ∈ D,
      partialV D R p ∈ Icc (1/4 : ℝ) (3/4) ∧
      |partialV D R p - partialV (b0D a) r p| ≤ τ*ε ∧
      |R p - r p| ≤ (τ*ε)*r p ∧
      Real.log (lapseGamma D O R p) ≤
        Real.log (lapseGamma (b0D a) (paperLapse n Ob) r p) + τ*ε := by
  intro c Cbg hCbg τ hτ
  have hc := b0Par_c_pos n hn
  have hc1 := (b0Par_c_sq_mem n hn).1.2
  have hnR : (4:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : 0 < 10*(n:ℝ) := by positivity
  obtain ⟨η₀,hη₀,H⟩ := hRegion n hn Λ hΛ
  let η := min η₀ (1-c^2)
  have hη := lt_min hη₀ (sub_pos.mpr hc1)
  let σ := c^2+η/(10*(n:ℝ))
  have hσ : c^2 ≤ σ := le_add_of_nonneg_right (div_nonneg hη.le hn0.le)
  have hσ1 : σ < 1 := by
    have h := (div_lt_iff₀ hn0).2 ((min_le_right η₀ (1-c^2)).trans_lt
      (lt_mul_of_one_lt_right (sub_pos.mpr hc1) (by linarith only [hnR] : 1 < 10*(n:ℝ))))
    dsimp only [σ]
    linarith
  have hβ : 0 < 2-σ*(σ+1) := by
    nlinarith only [mul_pos (sub_pos.mpr hσ1) (by linarith only [hσ,sq_nonneg c] : 0 < σ+2)]
  have hlogβ : 0 < 2-alphaC c-η/(10*(n:ℝ)) := by
    change 0 < 2-c^2*(c^2+1)-η/(10*(n:ℝ))
    dsimp only [σ] at hσ1
    nlinarith only [hσ1,mul_nonneg (sub_nonneg.mpr hc1.le) (show 0 ≤ c^2+1 by positivity)]
  obtain ⟨UR,hUR,C,hC,build⟩ := H η ⟨hη,min_le_left _ _⟩
  obtain ⟨UD,hUD,dom⟩ := RiiOwnerA.riiBc_domain n hn Λ hΛ
  obtain ⟨K,hK,_,_,coef⟩ := RiEps.epsilonCurveCoefficient_bounds hn hΛ
  obtain ⟨A,hA,slopeSmall⟩ := powerCut (C := C*Cbg^2*K^(-σ)) (by positivity) hβ hτ
  obtain ⟨B,hB,radiusSmall⟩ := powerCut (C := C*Cbg) (by positivity) (by norm_num : (0:ℝ)<2) hτ
  obtain ⟨G,hG,gammaSmall⟩ := powerCut hC hlogβ hτ
  let U := min (min UR UD) (min (min A B) (min G (1/2)))
  refine ⟨U,lt_min (lt_min hUR hUD) (lt_min (lt_min hA hB) (lt_min hG (by norm_num))),?_⟩
  intro a ha V₀ hV
  have inside {u : ℝ} (h : U ≤ u) : a ∈ Ico (-u) 0 := ⟨(neg_le_neg h).trans ha.1,ha.2⟩
  obtain ⟨_,_,row⟩ := build a (inside ((min_le_left _ _).trans (min_le_left _ _)))
  obtain ⟨e,he,_,row⟩ := row V₀ hV
  have hDb := dom c (b0c_sq_eq n hn) a (inside ((min_le_left _ _).trans (min_le_right _ _)))
  change regionI c Λ a ∪ regionII c Λ a = b0D a at hDb
  refine ⟨min e (1/16),lt_min he (by norm_num),?_⟩
  intro Ob rb φb hb hs ε hε t D r O R Φ hsol hcentre hdata
  have heR := hε.2.trans_le (min_le_min (min_le_left _ _) le_rfl)
  have he16 : ε ≤ 1/16 := hε.2.le.trans ((min_le_left _ _).trans (min_le_right _ _))
  have half : U ≤ 1/2 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hat := ((bn01_between_iff ha.2 (by linarith only [ha.1,half]) hε.1).mpr
    (hε.2.trans_le (min_le_right _ _))).1
  have he1 : ε < 1 := he16.trans_lt (by norm_num)
  have hd0 : cEps c ε ≠ 0 := mul_ne_zero (sub_pos.mpr he1).ne' hc.ne'
  have hScope : D ⊆ b0D a := fun p hp => ⟨hp.1,hp.2.2.1,
    hp.2.2.2.trans_lt (vCurveEps_neg c Λ ε p.1 hΛ hd0 (hp.2.1.trans_lt (uEps_neg hε.1)))⟩
  obtain ⟨src,_,hsD,_,hR,hP,_,hd',_,hSlope,_,_,hDiff,hRows,_⟩ :=
    row Cbg hCbg Ob rb φb hb ε ⟨hε.1,heR⟩
  obtain ⟨ho,hr,_⟩ := mainNoncollapsing_regionIMatching_of_source hΛ (uEps_neg hε.1) hat.le
    src hsD hsol hcentre hd' hR hP hdata
  have hpos := hDb ▸ hb.2.2.2.2.2.1
  have fullPos := mainNoncollapsing_fullBackgroundSlope hn ha.2 hV hb hs hpos
  have hpaper := (B0ChainB.paperChart_solutionAndPartialV hn ha.2 hV hs).1
  have hcB := hDb ▸ hb.2.1
  intro p hp
  let x := |p.1|
  have hbp := hScope hp
  have hu := hp.2.1.trans_lt (uEps_neg hε.1)
  have hx : 0 < x := abs_pos.mpr hu.ne
  have hxU : x ≤ U := by dsimp [x]; rw [abs_of_neg hu]; linarith only [hp.1,ha.1]
  have hx1 : x ≤ 1 := (hxU.trans half).trans (by norm_num)
  have hbase := paperRadiusUpper hn hV hb hs fullPos hbp
  change r p ≤ Cbg*x at hbase
  have hr₀ : 0 ≤ r p := (hcB.1 p hbp).1
  change src.domainEps = D at hsD
  change IsDoubleNullSolution 3 Λ (b0D a) (paperLapse n Ob) r (φb ∘ toUV n) at hpaper
  have hSrc : IsDoubleNullSolution 3 Λ D src.OmegaEpsSq src.radiusEps src.phiEps := hsD ▸ src.solutionEps
  have hDer := (hDiff p hp).2.2
  change |partialV D (fun q => src.radiusEps q - r q) p| ≤ C*ε*r p^2*|p.1/p.2|^σ at hDer
  rw [partialV_sub (hsol.2.1 _ hp) (hSrc.2.2.2.1.differentiableOn (by norm_num) _ hp)
    ((hpaper.2.2.2.1.differentiableOn (by norm_num) _ hbp).mono hScope),
    Model2.partialV_subset hScope hsol.2.1 hp (hpaper.2.2.2.1.differentiableOn (by norm_num) _ hbp),
    ← partialV_congr hr hp] at hDer
  have hDsq : (cEps c ε)^2 ≤ c^2 := pow_le_pow_left₀ (by exact le_of_lt (mul_pos (sub_pos.mpr he1) hc))
    (mul_le_of_le_one_left hc.le (by linarith only [hε.1])) 2
  have hcurve : K*x^((cEps c ε)^2+2) ≤ |p.2| := by
    have h := hp.2.2.2
    rw [RrChainA.rrP_curveFormula hd0] at h
    rw [abs_of_neg hbp.2.2]
    exact (mul_le_mul_of_nonneg_right (coef c ε (b0c_sq_eq n hn) hε.1.le he16).1 (Real.rpow_nonneg hx.le _)).trans
      (by dsimp only [x]; linarith only [h])
  have hweight := RrChainB.rr63Dc2I2_smallWeight hx hx1 hK hx.le le_rfl
    ((sq_nonneg c).trans hσ) (hDsq.trans hσ) hcurve
  have hsl := slopeSmall x ⟨hx,hxU.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))⟩
  have hrsm := radiusSmall x ⟨hx,hxU.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))⟩
  rw [Real.rpow_two] at hrsm
  have hgsm := gammaSmall x ⟨hx,hxU.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))⟩
  refine ⟨partialV_congr hr hp ▸ (hSlope p hp).1,hDer.trans ?_,?_,?_⟩
  · change C*ε*r p^2*|p.1/p.2|^σ ≤ τ*ε
    rw [abs_div]
    have hb2 := pow_le_pow_left₀ hr₀ hbase 2
    rw [mul_pow] at hb2
    change r p^2 ≤ Cbg^2*x^2 at hb2
    calc
      _ ≤ C*ε*(Cbg^2*x^2)*(x/|p.2|)^σ := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb2 (mul_pos hC hε.1).le) (by positivity)
      _ = C*Cbg^2*ε*(x^2*(x/|p.2|)^σ) := by ring
      _ ≤ C*Cbg^2*ε*(K^(-σ)*x^(2-σ*(σ+1))) := mul_le_mul_of_nonneg_left hweight (mul_nonneg (mul_nonneg hC.le (sq_nonneg _)) hε.1.le)
      _ = (C*Cbg^2*K^(-σ)*x^(2-σ*(σ+1)))*ε := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hsl hε.1.le
  · obtain ⟨_,_,_,_,_,_,_,_,hval,_⟩ := hRows p hp
    rw [hr hp]
    have h := hval.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) (mul_pos hC hε.1).le)
    calc
      _ ≤ C*ε*(r p^2*x) := h
      _ = (C*(r p*x))*ε*r p := by ring
      _ ≤ (C*((Cbg*x)*x))*ε*r p := by
        gcongr
        exact hε.1.le
      _ = (C*Cbg*x^2)*ε*r p := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hrsm hε.1.le) hr₀
  · let Db := b0D a
    let g := lapseGamma Db (paperLapse n Ob) r
    have line : MapsTo (fun z => (p.1,z)) (Icc p.1 p.2) Db :=
      fun z hz => ⟨hbp.1,hz.1,hz.2.trans_lt hbp.2.2⟩
    have der (z : ℝ) (hz : z ∈ Icc p.1 p.2) := GammaCe.solution_logGamma_derivative hpaper
      line (fun w hw => hpos _ (line hw)) hz
    have mono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc p.1 p.2)
      (fun z hz => (der z hz).continuousWithinAt) (fun z hz => (der z (interior_subset hz)).mono interior_subset)
      (fun z hz => div_nonneg (mul_nonneg (hcB.1 _ (line (interior_subset hz))).1 (sq_nonneg _))
        (hpos _ (line (interior_subset hz))).le)
    have hdiag := hcB.2 (p.1,p.1) (line (left_mem_Icc.mpr hbp.2.1)) rfl
    have hg := mono (left_mem_Icc.mpr hbp.2.1) (right_mem_Icc.mpr hbp.2.1) hbp.2.1
    change Real.log (_ / _) ≤ Real.log (g p) at hg
    rw [hdiag.1,hdiag.2.2.2.2.1] at hg
    norm_num at hg
    have herr := (abs_le.mp (hDiff p hp).2.1).2
    change Real.log (src.OmegaEpsSq p / partialV D src.radiusEps p) -
      (ε*(2-ε)*Real.log 2+(1-ε)^2*Real.log (g p)) ≤ C*ε*x^(2-alphaC c-η/(10*(n:ℝ))) at herr
    change Real.log (O p / partialV D R p) ≤ Real.log (g p)+τ*ε
    rw [ho hp,partialV_congr hr hp]
    have hscale := mul_le_mul_of_nonneg_right hgsm hε.1.le
    nlinarith only [herr,hscale,mul_nonneg (mul_pos hε.1 (by linarith only [he1] : 0 < 2-ε)).le (sub_nonneg.mpr hg)]


private theorem radiusForcingFromLogs {θ ε L g ge v ve r re : ℝ}
    (hθ : 0 < θ) (hθsmall : θ ≤ 1/8) (he : ε ∈ Ioo (0:ℝ) 1)
    (hg : 0 < g) (hge : 0 < ge) (hve : 1/4 ≤ ve) (hr : 0 ≤ r) (hre : 0 ≤ re)
    (hlog : Real.log ge ≤ Real.log g+L)
    (hslope : |ve-v| ≤ θ*ε) (hrad : |re-r| ≤ θ*ε*r) :
    ge*ve*re ≤ Real.exp (L+9*θ*ε)*(g*v*r) := by
  have hsmall := (mul_le_of_le_one_right hθ.le he.2.le).trans hθsmall
  have hv : 1/8 ≤ v := by linarith only [hve,(abs_le.mp hslope).2,hsmall]
  have hG : ge ≤ Real.exp L*g := by
    have h := Real.exp_le_exp.mpr hlog
    rwa [Real.exp_log hge,Real.exp_add,Real.exp_log hg,mul_comm] at h
  have hV : ve ≤ Real.exp (8*θ*ε)*v := by
    have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (8*θ*ε)) (by linarith : 0 ≤ v)
    nlinarith only [(abs_le.mp hslope).2,h,mul_nonneg (mul_pos hθ he.1).le (sub_nonneg.mpr hv)]
  have hR : re ≤ Real.exp (θ*ε)*r := by
    nlinarith only [(abs_le.mp hrad).2,mul_le_mul_of_nonneg_right (Real.add_one_le_exp (θ*ε)) hr]
  have h := mul_le_mul (mul_le_mul hG hV (by linarith) (mul_pos (Real.exp_pos _) hg).le) hR hre
    (mul_nonneg (mul_pos (Real.exp_pos _) hg).le (mul_nonneg (Real.exp_pos _).le (by linarith)))
  convert h using 1
  rw [show L+9*θ*ε = (L+8*θ*ε)+θ*ε by ring,Real.exp_add,Real.exp_add]
  ring

/-- On Region I the positive error in the actual lapse times radius can be
made arbitrarily small relative to epsilon and the background product.
On the part with v/u at most one quarter the product is uniformly strictly
smaller off the centre. These bounds include the moving matching curve. -/
theorem mainNoncollapsing_regionIForcingOrder (hRegion : Skel.P_region_i_epsilon_proposition)
    {n : ℕ} (hn : 4 ≤ n) {Λ : ℝ} (hΛ : Λ < 0) :
    let c := b0c n
    ∃ k > 0, ∀ Cbg > (0:ℝ), ∀ τ > (0:ℝ), ∃ U > 0,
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
    ∀ p ∈ D, O p*R p ≤ Real.exp (τ*ε)*(Ω p*r p) ∧
      (p.2/p.1 ≤ 1/4 → O p*R p ≤ Real.exp (-(k*ε))*(Ω p*r p)) := by
  intro c
  obtain ⟨UG,hUG,k,hk,gap⟩ := mainNoncollapsing_regionIGammaOrder hRegion hn hΛ
  refine ⟨k/2,half_pos hk,?_⟩
  intro Cbg hCbg τ hτ
  let θ := min (1/8) (min (τ/10) (k/18))
  have hθ : 0 < θ := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  obtain ⟨UR,hUR,err⟩ := mainNoncollapsing_regionIRadiusErrors hRegion hn hΛ Cbg hCbg θ hθ
  obtain ⟨UD,hUD,dom⟩ := RiiOwnerA.riiBc_domain n hn Λ hΛ
  refine ⟨min UG (min UR UD),lt_min hUG (lt_min hUR hUD),?_⟩
  intro a ha V₀ hV
  have inside {u : ℝ} (h : min UG (min UR UD) ≤ u) : a ∈ Ico (-u) 0 := ⟨(neg_le_neg h).trans ha.1,ha.2⟩
  obtain ⟨eg,heg,G⟩ := gap a (inside (min_le_left _ _)) V₀ hV
  obtain ⟨er,her,E⟩ := err a (inside ((min_le_right _ _).trans (min_le_left _ _))) V₀ hV
  have hDb := dom c (b0c_sq_eq n hn) a (inside ((min_le_right _ _).trans (min_le_right _ _)))
  change regionI c Λ a ∪ regionII c Λ a = b0D a at hDb
  refine ⟨min (min eg er) 1,lt_min (lt_min heg her) one_pos,?_⟩
  intro Ob rb φb hb hs ε hε t D r Ω O R Φ hsol hcen hdata p hp
  have he1 := hε.2.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have he' {e : ℝ} (h : min (min eg er) 1 ≤ e) : ε ∈ Ioo (0:ℝ) (min e (eps1 a)) :=
    ⟨hε.1,hε.2.trans_le (min_le_min h le_rfl)⟩
  obtain ⟨hve,hv,hr,hlog⟩ := E Ob rb φb hb hs ε (he' ((min_le_left _ _).trans (min_le_right _ _))) O R Φ hsol hcen hdata p hp
  have strict := G Cbg hCbg Ob rb φb hb ε (he' ((min_le_left _ _).trans (min_le_left _ _))) O R Φ hsol hcen hdata p hp
  have hd := mul_ne_zero (sub_pos.mpr he1).ne' (b0Par_c_pos n hn).ne'
  have hpB : p ∈ b0D a := ⟨hp.1,hp.2.2.1,hp.2.2.2.trans_lt (vCurveEps_neg c Λ ε p.1 hΛ hd
    (hp.2.1.trans_lt (uEps_neg hε.1)))⟩
  have mem := hDb.symm ▸ hpB
  have slope := hb.2.2.2.2.2.1 p mem
  have vb : 0 < partialV (b0D a) r p := hDb ▸ slope
  have ve : 0 < partialV D R p := (by norm_num : (0:ℝ) < 1/4).trans_le hve.1
  have ob := (hb.1 3 (by norm_num)).2.2.2.2.2.1 p mem
  have oe := hsol.2.2.2.2.2.1 p hp
  have br := (hb.2.1.1 p mem).1
  have H {L : ℝ} (hL : Real.log (lapseGamma D O R p) ≤ Real.log (lapseGamma (b0D a) Ω r p)+L) :=
    radiusForcingFromLogs hθ (min_le_left _ _) ⟨hε.1,he1⟩ (div_pos ob vb) (div_pos oe ve)
      hve.1 br (hcen.1 p hp).1 hL hv hr
  have finish {L T : ℝ} (hL : Real.log (lapseGamma D O R p) ≤ Real.log (lapseGamma (b0D a) Ω r p)+L)
      (hT : L+9*θ*ε ≤ T) : O p*R p ≤ Real.exp T*(Ω p*r p) := by
    have h := H hL
    change O p / _ * _ * R p ≤ _ * (Ω p / _ * _ * r p) at h
    rw [div_mul_cancel₀ _ ve.ne', div_mul_cancel₀ _ vb.ne'] at h
    exact h.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hT) (mul_nonneg ob.le br))
  constructor
  · have small := mul_le_mul_of_nonneg_right
      (show θ ≤ τ/10 from (min_le_right _ _).trans (min_le_left _ _)) hε.1.le
    exact finish hlog (by linarith only [small])
  · intro hratio
    have h := strict hratio
    have small := mul_le_mul_of_nonneg_right
      (show θ ≤ k/18 from (min_le_right _ _).trans (min_le_right _ _)) hε.1.le
    exact finish (L := -(k*ε)) (by linarith only [h]) (by linarith only [small])

end CriticalCollapse.Cond
