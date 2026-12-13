module

public import CriticalCollapse.Proofs.Skel.P_region_i_epsilon_proposition_bondi_differences
public import CriticalCollapse.Proofs.Skel.P_region_i_epsilon_proposition_c2_pointwise_difference_in_uv
public import CriticalCollapse.Proofs.Skel.P_region_i_epsilon_proposition_existence_and_weighted_c3
public import CriticalCollapse.Proofs.Skel.P_region_i_epsilon_proposition_gamma_difference
public import CriticalCollapse.Proofs.CondP_region_i_epsilon_proposition_bondi_differences.EpsilonScalar
public import CriticalCollapse.Proofs.CondP_region_i_epsilon_proposition_bondi_differences.PairedValues
public import CriticalCollapse.Proofs.CondP_region_i_epsilon_proposition_bondi_differences.ExactEpsilonConversion
public import CriticalCollapse.Proofs.CondP_region_i_epsilon_proposition_bondi_differences.PairedSourceJets
public import CriticalCollapse.Proofs.CondP_region_i_epsilon_proposition_bondi_differences.PairedWeights

@[expose] public section

namespace CriticalCollapse.Cond

open Set NCData Elem B0 B0x287 GammaCe Ri211 DoubleNull RiEps
open scoped Function

/-- The paired Region I Bondi estimates, conditional on the three audited
double-null predecessor statements. -/
theorem P_region_i_epsilon_proposition_bondi_differences_of_skel
    (h_P_region_i_epsilon_proposition_c2_pointwise_difference_in_uv :
      Skel.P_region_i_epsilon_proposition_c2_pointwise_difference_in_uv)
    (h_P_region_i_epsilon_proposition_existence_and_weighted_c3 :
      Skel.P_region_i_epsilon_proposition_existence_and_weighted_c3)
    (h_P_region_i_epsilon_proposition_gamma_difference :
      Skel.P_region_i_epsilon_proposition_gamma_difference) :
    Skel.P_region_i_epsilon_proposition_bondi_differences := by
  let hC2 := h_P_region_i_epsilon_proposition_c2_pointwise_difference_in_uv
  let hExist := h_P_region_i_epsilon_proposition_existence_and_weighted_c3
  let hGamma := h_P_region_i_epsilon_proposition_gamma_difference
  intro n hn Λ hΛ
  obtain ⟨ηd,hηd,Hd⟩ := hC2 n hn Λ hΛ
  obtain ⟨ηg,hηg,Hg⟩ := hGamma n hn Λ hΛ
  obtain ⟨ηv,hηv,Hv⟩ := bondi_value_differences_of_skel hC2 hExist hGamma n hn Λ hΛ
  obtain ⟨Ub,hUb,Cb,hCb,HB⟩ := background_radius_margins hn hΛ
  obtain ⟨Us,hUs,hUs₁,HS⟩ := epsilonRegion_subset_original hn hΛ
  obtain ⟨Ur,hUr,er,her,hcap,_,_,HR⟩ := epsilon_radial_source_rows_of_skel hExist n hn Λ hΛ
  obtain ⟨Uε,hUε,eε,heε,_,Cε,hCε,HE⟩ := epsilon_scalar_radial_weights_of_skel hExist n hn Λ hΛ
  refine ⟨min ηd (min ηg ηv),lt_min hηd (lt_min hηg hηv),?_⟩
  intro η hη
  obtain ⟨Ud,hUd,ed,hed,_,Cd,hCd,HD⟩ := Hd η ⟨hη.1,hη.2.trans (by simp [min_le_iff])⟩
  obtain ⟨Ug,hUg,eg,heg,_,Cg,hCg,HG⟩ := Hg η ⟨hη.1,hη.2.trans (by simp [min_le_iff])⟩
  obtain ⟨Uv,hUv,ev,hev,_,Cv,hCv,HV⟩ := Hv η ⟨hη.1,hη.2.trans (by simp [min_le_iff])⟩
  let U := min Us (min Ub (min Ur (min Uε (min Ud (min Ug Uv)))))
  let e := min (1/16:ℝ) (min er (min eε (min ed (min eg ev))))
  let K₀ := curveCoeffEps (b0c n) Λ 0
  let A := K₀^(-(b0c n)^2)
  let M := 1+Cε+Cb*A
  let Dmax := Cd+Cg
  let L := 1+M+Dmax+Dmax*M*(1+A)
  let J := 64*L+128*L^2
  let K := 1+Cε+Cd+Cg+J
  let Cbar := |Λ| * (2*K+K^2)
  let C := K+Cv+Cbar
  have hK₀ : 0 < K₀ := by
    unfold K₀ curveCoeffEps
    exact mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (Real.rpow_pos_of_pos (abs_pos.mpr hΛ.ne) _)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hM : 0 < M := by dsimp [M]; positivity
  have hDmax : 0 < Dmax := by dsimp [Dmax]; positivity
  have hJ : 0 < J := by dsimp [J,L]; positivity
  have hK : 0 < K := by dsimp [K]; positivity
  have hCbar : 0 ≤ Cbar := by dsimp [Cbar]; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  have hεM : Cε ≤ M :=
    (le_add_of_nonneg_left (by norm_num : (0:ℝ) ≤ 1)).trans
      (le_add_of_nonneg_right (mul_nonneg hCb.le hA))
  have hDmaxd : Cd ≤ Dmax := le_add_of_nonneg_right hCg.le
  have hDmaxg : Cg ≤ Dmax := le_add_of_nonneg_left hCd.le
  have hεK : Cε ≤ K :=
    (((le_add_of_nonneg_left (by norm_num : (0:ℝ) ≤ 1)).trans
      (le_add_of_nonneg_right hCd.le)).trans (le_add_of_nonneg_right hCg.le)).trans
      (le_add_of_nonneg_right hJ.le)
  have hKd : Cd ≤ K :=
    ((le_add_of_nonneg_left (by positivity : 0 ≤ 1+Cε)).trans
      (le_add_of_nonneg_right hCg.le)).trans (le_add_of_nonneg_right hJ.le)
  have hKg : Cg ≤ K :=
    (le_add_of_nonneg_left (by positivity : 0 ≤ 1+Cε+Cd)).trans (le_add_of_nonneg_right hJ.le)
  have hJK : J ≤ K := le_add_of_nonneg_left (by positivity)
  have hKC : K ≤ C :=
    (le_add_of_nonneg_right hCv.le).trans (le_add_of_nonneg_right hCbar)
  have hCvC : Cv ≤ C :=
    (le_add_of_nonneg_left hK.le).trans (le_add_of_nonneg_right hCbar)
  have hbarC : Cbar ≤ C := le_add_of_nonneg_left (add_nonneg hK.le hCv.le)
  refine ⟨U,lt_min hUs (lt_min hUb (lt_min hUr (lt_min hUε (lt_min hUd (lt_min hUg hUv))))),
    e,lt_min (by norm_num) (lt_min her (lt_min heε (lt_min hed (lt_min heg hev)))),
    (show e ≤ er by simp [e,min_le_iff]).trans hcap,C,hC,?_⟩
  intro uIn hu
  have widenU {a : ℝ} (h : U ≤ a) : uIn ∈ Ico (-a) (0:ℝ) :=
    ⟨(neg_le_neg h).trans hu.1,hu.2⟩
  have hUₛ := widenU (by simp [U,min_le_iff] : U ≤ Us)
  obtain ⟨Cin,hCin,Hε⟩ := HE uIn (widenU (by simp [U,min_le_iff]))
  refine ⟨Cin,hCin,?_⟩
  intro V₀ hV₀ Ωb rb φb hsol hc ε hε c t ce D S hBd hEd hcB hcE hMatch hLog
    γ γε γbar γbarε chart chartε B Bε inv invε f fε g gε h hεb N Nε α loss
  have widenE {a : ℝ} (hh : e ≤ a) : ε ∈ Ioo (0:ℝ) (min a (eps1 uIn)) :=
    ⟨hε.1,hε.2.trans_le (min_le_min hh le_rfl)⟩
  have he₁₆ : ε ∈ Ioo (0:ℝ) (1/16) :=
    ⟨hε.1,hε.2.trans_le ((min_le_left _ _).trans (min_le_left _ _))⟩
  have he₀ : 0 ≤ ε := hε.1.le
  have growD {x : ℝ} (hx : 0 ≤ x) : Cd*ε*x ≤ Dmax*ε*x :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hDmaxd he₀) hx
  have hsub : D ⊆ S.domain := hBd.symm ▸ HS uIn hUₛ ε he₁₆
  have hBsol := S.solution
  have hEsol : IsDoubleNullSolution 3 Λ D S.OmegaEpsSq S.radiusEps S.phiEps := hEd ▸ S.solutionEps
  have hMatch' : ∀ v, (t,v) ∈ D → S.radius (t,v) = rb (toUV n (t,v)) ∧ S.phi (t,v) = φb (toUV n (t,v)) :=
    fun v hv => (hMatch v hv).2
  have Hrows := HR uIn (widenU (by simp [U,min_le_iff])) V₀ hV₀ Ωb rb φb hsol hc
    ε (widenE (by simp [e,min_le_iff])) S hEd hcE hMatch'
  obtain ⟨hRad,hNull,hVal,hCinRad⟩ := Hε V₀ hV₀ Ωb rb φb hsol hc ε
    (widenE (by simp [e,min_le_iff])) S hEd hcE hMatch'
  have hDiff := HD uIn (widenU (by simp [U,min_le_iff])) V₀ hV₀ Ωb rb φb hsol hc
    ε (widenE (by simp [e,min_le_iff])) S hBd hEd hcB hcE hMatch hLog
  have hGdiff := HG uIn (widenU (by simp [U,min_le_iff])) V₀ hV₀ Ωb rb φb hsol hc
    ε (widenE (by simp [e,min_le_iff])) S hBd hEd hcB hcE hMatch hLog
  have hValDiff := HV uIn (widenU (by simp [U,min_le_iff])) V₀ hV₀ Ωb rb φb hsol hc
    ε (widenE (by simp [e,min_le_iff])) S hBd hEd hcB hcE hMatch hLog
  have hbRows : ∀ p ∈ S.domain, partialV S.domain S.radius p ∈ Icc (1/4:ℝ) (3/4) ∧
      -partialU S.domain S.radius p ∈ Icc (1/4:ℝ) (3/4) ∧
      S.radius p ≤ 3*(p.2-p.1)/4 ∧
      |partialV S.domain (partialV S.domain S.radius) p| ≤ Cb*S.radius p*|p.1/p.2|^(c^2+1) := by
    rw [hBd]
    exact HB uIn (widenU (by simp [U,min_le_iff])) S.OmegaSq S.radius S.phi (hBd ▸ hBsol) (hBd ▸ hcB)
  have hBgP : ∀ p ∈ S.domain, 1/4 ≤ partialV S.domain S.radius p :=
    fun p hp => (hbRows p hp).1.1
  have heP : ∀ p ∈ D, 1/4 ≤ partialV D S.radiusEps p :=
    fun p hp => (Hrows p hp).1.1
  have hePpos : ∀ p ∈ D, 0 < partialV D S.radiusEps p := fun p hp => by linarith only [heP p hp]
  have hbPpos : ∀ p ∈ S.domain, 0 < partialV S.domain S.radius p := fun p hp => by linarith only [hBgP p hp]
  have hrB : ContDiffOn ℝ 3 S.radius S.domain := hBsol.2.2.2.1.of_le (by norm_num)
  have hrE : ContDiffOn ℝ 3 S.radiusEps D := hEsol.2.2.2.1.of_le (by norm_num)
  have hγB : ContDiffOn ℝ 3 γ S.domain := hBsol.2.2.1.div
    (contDiffOn_partialV hBsol.2.2.2.1 hBsol.2.1) (fun p hp => (hbPpos p hp).ne')
  have hγε : ContDiffOn ℝ 3 γε D := hEsol.2.2.1.div
    (contDiffOn_partialV hEsol.2.2.2.1 hEsol.2.1) (fun p hp => (hePpos p hp).ne')
  have hcβ : InjOn chart S.domain ∧ ContDiffOn ℝ 3 inv B := by
    simpa only [chart,inv,B,hBd] using
      (background_inverse_contDiffOn hK₀.le (by positivity : 0 ≤ c^2+2)
        (hBd ▸ hBsol.2.1) (hBd ▸ hrB) (hBd ▸ hbPpos))
  obtain ⟨hcompact,hsections⟩ := epsilonRegion_compact_slices uIn t c Λ ε
  have hcε := Gt36.gt36_compact_chart hEsol.2.1 hcompact hsections hrE hePpos
  have hIn : uIn < t := ((bn01_between_iff hu.2 (by linarith only [hUₛ.1,hUs₁]) he₁₆.1).mpr
    (hε.2.trans_le (min_le_right _ _))).1
  have hce₀ : ce ≠ 0 := mul_ne_zero (by linarith only [he₁₆.2])
      (sq_pos_iff.mp (lt_of_lt_of_le (by norm_num) (b0Par_c_sq_mem n hn).1.1))
  have ⟨hInterior,hClosure⟩ := epsilonRegion_denseInterior hIn (uEps_neg he₁₆.1) hΛ hce₀ S.hab
  have hbConv : Convex ℝ S.domain := by
    rw [hBd]
    exact Riasm275.MetricBridge.convex_region (sq_nonneg _) hK₀.le
  have hClosureB : S.domain ⊆ closure (interior S.domain) := fun q hq =>
    GT03.mem_closure_interior_of_convex hbConv (hInterior.mono (interior_mono hsub)) hq
  have ec := epsilon_bondi_conversions hEsol heP
  have Jg := bondi_radial_inverse_jets hBsol.2.1 hcβ.1 hcβ.2 hrB hγB hBgP
  have Jgε := bondi_radial_inverse_jets hEsol.2.1 hcε.1.injOn hcε.2.2.2.2 hrE hγε heP
  have Jf := bondi_radial_inverse_jets hBsol.2.1 hcβ.1 hcβ.2 hrB hBsol.2.2.2.2.1 hBgP
  have Jfε := bondi_radial_inverse_jets hEsol.2.1 hcε.1.injOn hcε.2.2.2.2 hrE hEsol.2.2.2.2.1 heP
  have JN := (bondi_oneN_on_image hBsol.2.1 hcβ.1 hcβ.2 hrB hBsol.2.2.2.2.1 hbPpos).2
  obtain ⟨hBdiffer,hBg,_,_,hBarEq⟩ := bondi_metric_first_equations hBsol hClosureB hcβ.1 hcβ.2 hBgP
  obtain ⟨hEdiffer,hEg,_,_,hBarEqε⟩ := bondi_metric_first_equations hEsol hClosure hcε.1.injOn hcε.2.2.2.2 heP
  refine ⟨?_,hCinRad⟩
  intro p hp q qε r u v X w
  have hpB := hsub hp
  obtain ⟨convert,n₀,n₁,n₂⟩ := ec p hp
  obtain ⟨g₀,h₀⟩ := hVal p hp
  obtain ⟨N₀,N₁,N₂⟩ := hNull p hp
  obtain ⟨_,hd₀,nd₀⟩ := hValDiff p hp
  have huP := hp.2.1.trans_lt (uEps_neg he₁₆.1)
  have hpOrig : p ∈ regionK (c^2) K₀ uIn := hBd ▸ hpB
  have hvP := hpOrig.2.2.2.trans_lt
    (neg_lt_zero.mpr (mul_pos hK₀ (Real.rpow_pos_of_pos (abs_pos.mpr huP.ne) _)))
  have hu₀ : 0 < u := abs_pos.mpr huP.ne
  have hv₀ : 0 < v := abs_pos.mpr hvP.ne
  have hvu : v ≤ u := by
    rw [show u = -p.1 from abs_of_neg huP, show v = -p.2 from abs_of_neg hvP]
    exact neg_le_neg hp.2.2.1
  have hXeq : X = u/v := abs_div _ _
  have hX : 1 ≤ X := hXeq.symm ▸ (one_le_div hv₀).mpr hvu
  have hu₁ : u ≤ 1 := by
    rw [show u = -p.1 from abs_of_neg huP]
    linarith only [hUₛ.1,hUs₁,hp.1]
  have hr₀ : 0 ≤ r := (hcB.1 p hpB).1
  have hru : r ≤ u := by
    have hh := (hbRows p hpB).2.2.1
    rw [show u = -p.1 from abs_of_neg huP]
    linarith only [hh,huP,hvP]
  let Y := X^(c^2+loss)
  let W := Real.sqrt u*Real.sqrt v
  let H := X^(1/2:ℝ)
  have hY : 0 ≤ Y := by dsimp [Y]; positivity
  have hH₀ : 0 ≤ H := Real.rpow_nonneg (zero_le_one.trans hX) _
  have hW : 0 < W := mul_pos (Real.sqrt_pos.mpr hu₀) (Real.sqrt_pos.mpr hv₀)
  have hw₀ : 0 ≤ w := by dsimp [w]; positivity
  have hpow : ce^2 ≤ c^2 := by
    change (cEps c ε)^2 ≤ c^2
    unfold cEps
    rw [mul_pow]
    exact mul_le_of_le_one_left (sq_nonneg _) (by nlinarith only [he₁₆.1,he₁₆.2])
  have hwC : w ≤ X^(c^2) := Real.rpow_le_rpow_of_exponent_le hX hpow
  have hLoss : 0 ≤ loss := by dsimp [loss]; positivity [hη.1]
  have hwY : w ≤ Y :=
    hwC.trans (Real.rpow_le_rpow_of_exponent_le hX (le_add_of_nonneg_right hLoss))
  have hgap : 0 ≤ 2-c^2*(c^2+1) := by
    have hh := (b0Par_c_sq_mem n hn).1.2
    nlinarith only [mul_nonneg (sub_nonneg.mpr hh.le) (show 0 ≤ c^2+2 by positivity)]
  have hScale : u^2*X^(c^2) ≤ A := calc
    _ ≤ epsilonK (c^2) K₀ p.1 := by
      rw [hXeq]
      exact riaEs_region_weight (sq_nonneg c) hK₀ hpOrig
    _ ≤ A := by
      unfold epsilonK A
      exact mul_le_of_le_one_right (Real.rpow_nonneg hK₀.le _)
        (Real.rpow_le_one (abs_nonneg _) hu₁ hgap)
  have hScalew : u^2*w ≤ A := (mul_le_mul_of_nonneg_left hwC (sq_nonneg u)).trans hScale
  let P := partialV S.domain S.radius p
  let Q := partialV D S.radiusEps p
  let a := partialV S.domain (partialV S.domain S.radius) p
  let b := partialV D (partialV D S.radiusEps) p
  have hScaleR : r*u*X^(c^2) ≤ A := calc
    _ ≤ u*u*X^(c^2) := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hru hu₀.le) (Real.rpow_nonneg (zero_le_one.trans hX) _)
    _ = u^2*X^(c^2) := by rw [pow_two u]
    _ ≤ _ := hScale
  have hAcoarse : |a| ≤ M/v := by
    calc
      _ ≤ Cb*r*X^(c^2+1) := (hbRows p hpB).2.2.2
      _ = Cb*(r*u*X^(c^2))/v := by
        rw [Real.rpow_add (zero_lt_one.trans_le hX),Real.rpow_one,hXeq]
        ring
      _ ≤ (Cb*A)/v := by
        apply div_le_div_of_nonneg_right _ hv₀.le
        exact mul_le_mul_of_nonneg_left hScaleR hCb.le
      _ ≤ _ := div_le_div_of_nonneg_right (le_add_of_nonneg_left (by positivity)) hv₀.le
  have dRows := hDiff p hp
  obtain ⟨_,_,dp₁,_,dpU,dp₂,_,_,dr,_,dr₁,_,dr₂,_,_⟩ := dRows
  have eR := paired_source_jets hsub hEsol.2.1 hBsol.2.1
    (hrB.of_le (by norm_num)) (hrE.of_le (by norm_num)) 1 p hp
  have eF := paired_source_jets hsub hEsol.2.1 hBsol.2.1
    (hBsol.2.2.2.2.1.of_le (by norm_num)) (hEsol.2.2.2.2.1.of_le (by norm_num)) (1-ε) p hp
  have eG := paired_source_jets hsub hEsol.2.1 hBsol.2.1
    (hγB.of_le (by norm_num)) (hγε.of_le (by norm_num)) 1 p hp
  let g₁ := partialV B g q
  let g₂ := partialV B (partialV B g) q
  let G₁ := partialV Bε gε qε
  let G₂ := partialV Bε (partialV Bε gε) qε
  let f₁ := (1-ε)*partialV B f q
  let f₂ := (1-ε)*partialV B (partialV B f) q
  let F₁ := partialV Bε fε qε
  let F₂ := partialV Bε (partialV Bε fε) qε
  let m₁ := (1-ε)*partialV B N q
  let M₁ := partialV Bε Nε qε
  have rΔ₁ : |Q-P| ≤ Dmax*ε*r^2*Y := by
    have hEq : partialV D (radiusDifference S.radius S.radiusEps) p = Q-P := by
      unfold radiusDifference
      simpa only [P,Q,one_mul] using eR.1
    rw [← hEq]
    exact dr₁.trans (mul_le_mul_of_nonneg_right (growD (sq_nonneg r)) hY)
  have rΔ₂ : |b-a| ≤ Dmax*ε*r*(u/v)*Y := by
    have hEq : partialV D (partialV D (radiusDifference S.radius S.radiusEps)) p = b-a := by
      unfold radiusDifference
      simpa only [a,b,one_mul] using eR.2.1
    rw [← hEq]
    refine dr₂.trans ?_
    rw [show c^2+1+loss = 1+(c^2+loss) by ring,
      Real.rpow_add (zero_lt_one.trans_le hX), Real.rpow_one]
    calc
      _ = Cd*ε*r*(u/v)*Y := by rw [← hXeq]; dsimp [Y]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (growD hr₀) (div_nonneg hu₀.le hv₀.le)) hY
  have ZEq : u^(c^2-1/2)*v^(-c^2-1/2)*X^loss = Y/W := by
    rw [show -c^2-1/2 = -(c^2+1/2) by ring, Real.rpow_sub hu₀,
      Real.rpow_neg hv₀.le, Real.rpow_add hv₀, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
    have hxC : X^(c^2) = u^(c^2)/v^(c^2) := by
      rw [hXeq, Real.div_rpow hu₀.le hv₀.le]
    have hy : Y = X^(c^2)*X^loss := Real.rpow_add (zero_lt_one.trans_le hX) _ _
    rw [hy,hxC]
    dsimp only [W]
    ring
  have Ja₁ : partialV S.domain γ p = P*g₁ := (Jg p hpB).1
  have Ja₂ : partialV S.domain (partialV S.domain γ) p = P^2*g₂+a*g₁ := (Jg p hpB).2
  have JA₁ : partialV D γε p = Q*G₁ := (Jgε p hp).1
  have JA₂ : partialV D (partialV D γε) p = Q^2*G₂+b*G₁ := (Jgε p hp).2
  have Gd₁ : |Q*G₁-P*g₁| ≤ Dmax*ε*Y/v := by
    have eg' : partialV D (fun q => γε q-γ q) p = Q*G₁-P*g₁ := by
      simpa only [one_mul, Ja₁, JA₁] using eG.1
    rw [← eg']
    have h' : |partialV D (fun q => γε q-γ q) p| ≤ Cg*ε*v⁻¹*Y := by
      simpa only [Function.iterate_one,Nat.cast_one,Real.rpow_neg_one] using hGdiff p hp 1 (by norm_num)
    exact h'.trans ((mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hDmaxg he₀) (inv_nonneg.mpr hv₀.le))
      hY).trans_eq (by ring))
  have Gd₂ : |(Q^2*G₂+b*G₁)-(P^2*g₂+a*g₁)| ≤ Dmax*ε*Y/v^2 := by
    have eg' : partialV D (partialV D (fun q => γε q-γ q)) p = (Q^2*G₂+b*G₁)-(P^2*g₂+a*g₁) := by
      simpa only [one_mul, Ja₂, JA₂] using eG.2.1
    rw [← eg']
    have h' : |partialV D (partialV D (fun q => γε q-γ q)) p| ≤ Cg*ε*(v^2)⁻¹*Y := by
      simpa only [Function.iterate_succ_apply',Function.iterate_zero_apply,Nat.cast_ofNat,
        Real.rpow_neg (abs_nonneg p.2),Real.rpow_two] using hGdiff p hp 2 (by norm_num)
    exact h'.trans ((mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hDmaxg he₀) (inv_nonneg.mpr (sq_nonneg v)))
      hY).trans_eq (by ring))
  have Jφ₁ : (1-ε)*partialV S.domain S.phi p = P*f₁ := by
    have hh : partialV S.domain S.phi p = P*partialV B f q := (Jf p hpB).1
    rw [hh]; dsimp [f₁]; ring
  have Jφ₂ : (1-ε)*partialV S.domain (partialV S.domain S.phi) p = P^2*f₂+a*f₁ := by
    have hh : partialV S.domain (partialV S.domain S.phi) p =
        P^2*partialV B (partialV B f) q+a*partialV B f q := (Jf p hpB).2
    rw [hh]; dsimp [f₁,f₂]; ring
  have JΦ₁ : partialV D S.phiEps p = Q*F₁ := (Jfε p hp).1
  have JΦ₂ : partialV D (partialV D S.phiEps) p = Q^2*F₂+b*F₁ := (Jfε p hp).2
  have Fd₁ : |Q*F₁-P*f₁| ≤ Dmax*ε*r^2*Y/W := by
    have ef' : partialV D (scalarDifference S.phi S.phiEps ε) p = Q*F₁-P*f₁ := by
      unfold scalarDifference
      simpa only [Jφ₁,JΦ₁] using eF.1
    rw [← ef']
    have dp' : |partialV D (scalarDifference S.phi S.phiEps ε) p| ≤
        Cd*ε*r^2*(u^(c^2-1/2)*v^(-c^2-1/2)*X^loss) := dp₁.trans_eq (by ring)
    rw [ZEq] at dp'
    exact dp'.trans ((mul_le_mul_of_nonneg_right (growD (sq_nonneg r))
      (div_nonneg hY hW.le)).trans_eq (by ring))
  have Fd₂ : |(Q^2*F₂+b*F₁)-(P^2*f₂+a*f₁)| ≤ Dmax*ε*r*Y/v := by
    have ef' : partialV D (partialV D (scalarDifference S.phi S.phiEps ε)) p =
        (Q^2*F₂+b*F₁)-(P^2*f₂+a*f₁) := by
      unfold scalarDifference
      simpa only [Jφ₂,JΦ₂] using eF.2.1
    rw [← ef']
    exact dp₂.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (growD hr₀) hY) hv₀.le)
  have eN₁ : m₁ = (1-ε)*(partialV S.domain (partialU S.domain S.phi) p/P) := by
    have hh : partialV B N q = _ := (JN p hpB).2.1
    dsimp only [m₁]; rw [hh]
  have eNε₁ : M₁ = partialV D (partialU D S.phiEps) p/Q := n₁
  have hNP : P ≠ 0 := (hbPpos p hpB).ne'
  have hNQ : Q ≠ 0 := (hePpos p hp).ne'
  have nD₁ : |Q*M₁-P*m₁| ≤ Dmax*ε*r*Y/W := by
    have eφ := Calc.partialV_partialU_comm hBsol.2.1 hClosureB
      (hBsol.2.2.2.2.1.of_le (by norm_num)) hpB
    have eφε := Calc.partialV_partialU_comm hEsol.2.1 hClosure
      (hEsol.2.2.2.2.1.of_le (by norm_num)) hp
    rw [eN₁,eNε₁,eφ,eφε]
    have ef' : partialU D (partialV D (scalarDifference S.phi S.phiEps ε)) p =
        Q*(partialU D (partialV D S.phiEps) p/Q) -
          P*((1-ε)*(partialU S.domain (partialV S.domain S.phi) p/P)) := by
      have hh := eF.2.2
      change partialU D (partialV D (scalarDifference S.phi S.phiEps ε)) p =
        partialU D (partialV D S.phiEps) p -
          (1-ε)*partialU S.domain (partialV S.domain S.phi) p at hh
      rw [hh]
      field_simp
    rw [← ef']
    have dp' : |partialU D (partialV D (scalarDifference S.phi S.phiEps ε)) p| ≤
        Cd*ε*r*(u^(c^2-1/2)*v^(-c^2-1/2)*X^loss) := dpU.trans_eq (by ring)
    rw [ZEq] at dp'
    exact dp'.trans ((mul_le_mul_of_nonneg_right (growD hr₀)
      (div_nonneg hY hW.le)).trans_eq (by ring))
  have Hrg₁ : |G₁| ≤ Cε*w/v := by
    simpa only [Function.iterate_one,pow_one] using (hRad p hp 1 le_rfl (by norm_num)).2.1
  have Hrg₂ : |G₂| ≤ Cε*w/v^2 := (hRad p hp 2 (by norm_num) (by norm_num)).2.1
  have Hrf₁ : |F₁| ≤ Cε/W := by
    simpa only [Function.iterate_one,Nat.sub_self,pow_zero,mul_one] using (hRad p hp 1 le_rfl (by norm_num)).1
  have Hrf₂ : |F₂| ≤ Cε/(W*v) := by
    simpa only [Function.iterate_succ_apply', Function.iterate_zero_apply,Nat.reduceSub,pow_one]
      using (hRad p hp 2 (by norm_num) (by norm_num)).1
  have hhN : |M₁| ≤ M/u^2*(u/v)^(1/2:ℝ) := by
    rw [← hXeq]
    exact N₁.trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hεM (sq_nonneg u)) hH₀)
  have growΓ {T z : ℝ} (hT : Cε ≤ T) (hz : 0 ≤ z) : Cε*w/z ≤ T*w/z :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hT hw₀) hz
  have Js : |G₁-g₁| ≤ J*ε*Y/v ∧ |G₂-g₂| ≤ J*ε*Y/v^2 ∧
      |F₁-f₁| ≤ J*ε*r*Y*(u/v)^(1/2:ℝ) ∧
      |F₂-f₂| ≤ J*ε*r*Y*(u/v)^(1/2:ℝ)/v ∧
      |M₁-m₁| ≤ J*ε*Y*(u/v)^(1/2:ℝ) :=
    paired_bondi_jet_weights (hbRows p hpB).1 (Hrows p hp).1
      hr₀ hru hu₀ hv₀ hvu hw₀ hY he₀ hM.le hDmax.le hA hScalew
      hAcoarse rΔ₁ rΔ₂ (Hrg₁.trans (growΓ hεM hv₀.le)) (Hrg₂.trans (growΓ hεM (sq_nonneg v)))
      (Hrf₁.trans (div_le_div_of_nonneg_right hεM hW.le))
      (Hrf₂.trans (div_le_div_of_nonneg_right hεM (mul_nonneg hW.le hv₀.le))) hhN Gd₁ Gd₂ Fd₁ Fd₂ nD₁
  obtain ⟨ag₁,ag₂,af₁,af₂,an₁⟩ := Js
  have widenJ {x : ℝ} (hx : 0 ≤ x) : J*ε*x ≤ K*ε*x :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hJK he₀) hx
  have dg₁ : |G₁-g₁| ≤ K*ε*Y/v :=
    ag₁.trans (div_le_div_of_nonneg_right (widenJ hY) hv₀.le)
  have dg₂ : |G₂-g₂| ≤ K*ε*Y/v^2 :=
    ag₂.trans (div_le_div_of_nonneg_right (widenJ hY) (sq_nonneg _))
  have hHX : H = (u/v)^(1/2:ℝ) := congrArg (· ^ (1/2:ℝ)) hXeq
  have df₁ : |F₁-f₁| ≤ K*ε*r*Y*H := by
    rw [← hHX] at af₁
    exact af₁.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (widenJ hr₀) hY) hH₀)
  have df₂ : |F₂-f₂| ≤ K*ε*r*Y*H/v := by
    rw [← hHX] at af₂
    exact af₂.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (widenJ hr₀) hY) hH₀) hv₀.le)
  have dn₁ : |M₁-m₁| ≤ K*ε*Y*H := by
    rw [← hHX] at an₁
    exact an₁.trans (mul_le_mul_of_nonneg_right (widenJ hY) hH₀)
  have radiusΔ : |S.radiusEps p-r| ≤ K*ε*r^2*u := by
    have hrΔ : |S.radiusEps p-r| ≤ Cd*ε*min (r^3*Y) (r^2*u) := dr
    calc
      _ ≤ Cd*ε*(r^2*u) := hrΔ.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) (mul_nonneg hCd.le he₀))
      _ ≤ K*ε*(r^2*u) := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hKd he₀) (mul_nonneg (sq_nonneg _) hu₀.le)
      _ = _ := by rw [← mul_assoc]
  have gValε : |gε qε| ≤ K*w := g₀.trans (mul_le_mul_of_nonneg_right hεK hw₀)
  have gValD : |gε qε-g q| ≤ K*ε*Y := by
    have qg : g q = γ p := congrArg γ (hcβ.1.leftInvOn_invFunOn hpB)
    have qgε : gε qε = γε p := congrArg γε (hcε.1.injOn.leftInvOn_invFunOn hp)
    rw [qg,qgε]
    have hh : |γε p-γ p| ≤ Cg*ε*Y := by
      simpa only [Function.iterate_zero,id_eq,Nat.cast_zero,neg_zero,Real.rpow_zero,mul_one]
        using hGdiff p hp 0 (by norm_num)
    exact hh.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hKg he₀) hY)
  obtain ⟨bar₁,bar₂⟩ := paired_gammabar_weights hu₀ hv₀ hvu hu₁ hr₀ hru hε.1.le hK.le
    hw₀ hwY radiusΔ gValε (Hrg₁.trans (growΓ hεK hv₀.le)) gValD dg₁ (Λ := Λ)
  have hbar₁ : partialV B h q = -Λ*(g q*r) := hBarEq (mem_image_of_mem chart hpB)
  have hbarε₁ : partialV Bε hεb qε = -Λ*(gε qε*S.radiusEps p) :=
    hBarEqε (mem_image_of_mem chartε hp)
  have hbar₂ : partialV B (partialV B h) q = -Λ*(g₁*r+g q) :=
    (bondi_gammabar_higher_equations hBdiffer (hBg.of_le (by norm_num)) hBarEq
      (mem_image_of_mem chart hpB)).1
  have hbarε₂ : partialV Bε (partialV Bε hεb) qε = -Λ*(G₁*S.radiusEps p+gε qε) :=
    (bondi_gammabar_higher_equations hEdiffer (hEg.of_le (by norm_num)) hBarEqε
      (mem_image_of_mem chartε hp)).1
  have hYH : Y*H = X^(c^2+(1/2:ℝ)+loss) := by
    dsimp [Y,H]
    rw [← Real.rpow_add (zero_lt_one.trans_le hX)]
    congr 1
    ring
  have hYX : Y*(u/v) = X^(c^2+1+loss) := by
    rw [← hXeq]
    calc
      Y*X = X^(c^2+loss)*X^(1:ℝ) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add (zero_lt_one.trans_le hX)]; congr 1; ring
  have hεC := hεK.trans hKC
  have widenK {x : ℝ} (hx : 0 ≤ x) : K*ε*x ≤ C*ε*x :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hKC he₀) hx
  have widenV {x : ℝ} (hx : 0 ≤ x) : Cv*ε*x ≤ C*ε*x :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCvC he₀) hx
  have weighX₁ : 0 ≤ X^(1/2:ℝ) := hH₀
  have weighX₂ : 0 ≤ X^(3/2:ℝ) := Real.rpow_nonneg (zero_le_one.trans hX) _
  have hd₀' : |hεb qε-h q| ≤ C*ε*r*u^(1-loss) :=
    hd₀.trans (mul_le_mul_of_nonneg_right (widenV hr₀) (Real.rpow_nonneg hu₀.le _))
  have nd₀' : |Nε qε-(1-ε)*N q| ≤ C*ε*u^(1+α/(2*c^2)-α-loss) :=
    nd₀.trans (widenV (Real.rpow_nonneg hu₀.le _))
  refine ⟨convert, ?_, n₀,n₁,n₂,gValε.trans (mul_le_mul_of_nonneg_right hKC hw₀),h₀.trans hεC,
    N₀.trans (div_le_div_of_nonneg_right hεC hu₀.le),
    N₁.trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hεC (sq_nonneg u)) weighX₁),
    N₂.trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hεC (pow_nonneg hu₀.le (3:ℕ))) weighX₂),
    ?_,hd₀',?_,nd₀',?_⟩
  · intro k hk₁ hk₃
    obtain ⟨sₖ,gₖ,bₖ⟩ := hRad p hp k hk₁ hk₃
    exact ⟨sₖ.trans (div_le_div_of_nonneg_right hεC (by positivity)),
      gₖ.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hεC hw₀) (by positivity)),
      bₖ.trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hεC hw₀) hu₀.le) (by positivity))⟩
  · intro i hi
    interval_cases i
    · simpa only [Function.iterate_zero,id_eq,Nat.cast_zero,neg_zero,Real.rpow_zero,mul_one]
        using gValD.trans (widenK hY)
    · simp only [Function.iterate_one,Nat.cast_one,Real.rpow_neg_one]
      refine dg₁.trans ((div_le_div_of_nonneg_right (widenK hY) hv₀.le).trans_eq ?_)
      change C*ε*Y/v = C*ε*v⁻¹*Y
      rw [div_eq_mul_inv]
      ac_rfl
    · simp only [Function.iterate_succ_apply',Function.iterate_zero_apply,Nat.cast_ofNat,
        Real.rpow_neg hv₀.le,Real.rpow_two]
      refine dg₂.trans ((div_le_div_of_nonneg_right (widenK hY) (sq_nonneg _)).trans_eq ?_)
      change C*ε*Y/v^2 = C*ε*(v^2)⁻¹*Y
      rw [div_eq_mul_inv]
      ac_rfl
  · intro j hj hj'
    interval_cases j
    · norm_num only [Function.iterate_one,Nat.sub_self,show 2-1=1 by decide,pow_one,
        Nat.cast_one, sub_self,Real.rpow_zero,mul_one]
      rw [hbar₁,hbarε₁]
      refine ⟨bar₁.trans ?_,df₁.trans ?_⟩
      · rw [show c^2+1-1+loss = c^2+loss by ring]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hbarC he₀) hr₀) hY
      · calc
          _ ≤ C*ε*r*Y*H := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (widenK hr₀) hY) hH₀
          _ = C*ε*r*(Y*H) := by rw [← mul_assoc]
          _ = _ := by rw [hYH]
    · simp only [Function.iterate_succ_apply',Function.iterate_zero_apply,Nat.reduceSub,
        pow_zero,mul_one,Nat.cast_ofNat]
      rw [hbar₂,hbarε₂]
      refine ⟨bar₂.trans ?_,df₂.trans ?_⟩
      · calc
          _ ≤ C*ε*(u/v)*Y := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hbarC he₀) (div_nonneg hu₀.le hv₀.le)) hY
          _ = C*ε*(Y*(u/v)) := by ac_rfl
          _ = _ := by
            rw [hYX, show c^2+(2:ℝ)-1+loss = c^2+1+loss by ring]
      · calc
          _ ≤ C*ε*r*Y*H/v := div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (widenK hr₀) hY) hH₀) hv₀.le
          _ = C*ε*r*v⁻¹*(Y*H) := by rw [div_eq_mul_inv]; ac_rfl
          _ = _ := by rw [hYH,show (1:ℝ)-2 = -1 by norm_num,Real.rpow_neg_one]
  · calc
      _ ≤ K*ε*Y*H := dn₁
      _ ≤ C*ε*Y*H := mul_le_mul_of_nonneg_right (widenK hY) hH₀
      _ = C*ε*(Y*H) := by rw [← mul_assoc]
      _ = _ := by rw [hYH]

end CriticalCollapse.Cond
