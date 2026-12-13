module

public import CriticalCollapse.Proofs.CondRR_F1_RI.CommutedRadius
public import CriticalCollapse.Proofs.CondRR_F1_RI.InheritedRange
public import CriticalCollapse.Proofs.CondRR_F1_RI.LapseControl
public import CriticalCollapse.Proofs.CondRR_F1_RI.SignedLapse
public import CriticalCollapse.Proofs.RiEps.EpsilonRadiusLower
public import CriticalCollapse.Proofs.RrChainA.FirstRadiusMajorants
public import CriticalCollapse.Proofs.RrChainA.SecondLapseCrude

@[expose] public section

namespace CriticalCollapse.Cond

open Set MeasureTheory DoubleNull Elem GarfExact GammaCe NCData Ri211 RiEps Rij276 RrChainA RrChainB Rrx294

set_option autoImplicit false

private theorem outgoingRadius_le_lapseHalf {G : Set (ℝ × ℝ)}
    {Ω r φ : ℝ × ℝ → ℝ} {Λ u v : ℝ}
    (hs : IsDoubleNullSolution 3 Λ G Ω r φ) (huv : u ≤ v)
    (hseg : ∀ t ∈ Icc u v, (u,t) ∈ G)
    (hr : ∀ p ∈ G, 0 ≤ r p) (hΩc : Ω (u,u) = 1)
    (hVc : partialV G r (u,u) = 1/2) :
    partialV G r (u,v) ≤ Ω (u,v)/2 := by
  let f := fun q => (Ω q)⁻¹*partialV G r q
  have hdiff : DifferentiableOn ℝ f G :=
    ((hs.2.2.1.differentiableOn (by norm_num)).inv (fun p hp => (hs.2.2.2.2.2.1 p hp).ne')).mul
      ((contDiffOn_partialV (n := 1) (hs.2.2.2.1.of_le (by norm_num)) hs.2.1).differentiableOn one_ne_zero)
  have hD (t : ℝ) (ht : t ∈ Icc u v) :
      HasDerivWithinAt (fun x => f (u,x)) (partialV G f (u,t)) (Icc u v) t :=
    trace_hasDerivWithinAt hseg (hdiff (u,t) (hseg t ht))
  have hmono : AntitoneOn (fun x => f (u,x)) (Icc u v) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc u v)
    · exact fun t ht => (hD t ht).continuousWithinAt
    · intro t ht
      exact ((hD t (interior_subset ht)).hasDerivAt
        (mem_interior_iff_mem_nhds.mp ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have hp := hseg t (interior_subset ht)
      rw [((hD t (interior_subset ht)).hasDerivAt (mem_interior_iff_mem_nhds.mp ht)).deriv]
      change partialV G (fun q => (Ω q)⁻¹*partialV G r q) (u,t) ≤ 0
      rw [(hs.2.2.2.2.2.2 (u,t) hp).2.2.2.2]
      exact neg_nonpos.mpr
        (mul_nonneg (mul_nonneg (inv_nonneg.mpr (hs.2.2.2.2.2.1 _ hp).le) (hr _ hp)) (sq_nonneg _))
  have h := hmono ⟨le_rfl,huv⟩ ⟨huv,le_rfl⟩ huv
  change (Ω (u,v))⁻¹*partialV G r (u,v) ≤ (Ω (u,u))⁻¹*partialV G r (u,u) at h
  rw [hΩc, hVc, inv_one, one_mul, ← div_eq_inv_mul] at h
  exact ((div_le_iff₀ (hs.2.2.2.2.2.1 _ (hseg v ⟨huv,le_rfl⟩))).mp h).trans_eq (by ring)

private theorem radiusMixed_from_lapse {G : Set (ℝ × ℝ)}
    {Ω r φ : ℝ × ℝ → ℝ} {Λ d A B : ℝ}
    (hs : IsDoubleNullSolution 3 Λ G Ω r φ) (hCl : G ⊆ closure (interior G))
    (hd₁ : d < 1) (hA : 0 ≤ A) {u v : ℝ} (huv : u ≤ v) (hv : v < 0)
    (hseg : ∀ t ∈ Icc u v, (u,t) ∈ G)
    (hr : ∀ p ∈ G, 0 ≤ r p) (hrc : r (u,u) = 0)
    (hΩc : Ω (u,u) = 1) (hVc : partialV G r (u,u) = 1/2)
    (hVpos : 0 ≤ partialV G r (u,v))
    (hΩ : ∀ t ∈ Icc u v, Ω (u,t) ≤ A*(|u|/|t|)^d)
    (hΩv : |partialV G Ω (u,v)| ≤ B*(|u|/|v|)^d/|v|) :
    |partialU G (partialV G (partialV G r)) (u,v)| ≤
      (|Λ|/2)*(A*B/(2*(1-d))+A^2/2)*(|u|/|v|)^(d+1) := by
  let X := |u|/|v|
  have hu := huv.trans_lt hv
  have hU := abs_pos.mpr hu.ne
  have hV := abs_pos.mpr hv.ne
  have hp := hseg v ⟨huv,le_rfl⟩
  have hX : 0 < X := div_pos hU hV
  have hX1 : 1 ≤ X := (le_div_iff₀ hV).2 (by
    rw [one_mul, abs_of_neg hv, abs_of_neg hu]
    exact neg_le_neg huv)
  have hRay (t : ℝ) (ht : t ∈ Icc u v) :
      partialV G r (u,t) ≤ (A/2)*(|u|/|t|)^d := by
    have H := outgoingRadius_le_lapseHalf hs ht.1
      (fun x hx => hseg x ⟨hx.1,hx.2.trans ht.2⟩) hr hΩc hVc
    exact (H.trans (div_le_div_of_nonneg_right (hΩ t ht)
      (by norm_num : (0:ℝ) ≤ 2))).trans_eq (by ring)
  have hInt := Energy2.integral_partialV_segment (a := u) (b := v) (u := u) hs.2.1
    (hs.2.2.2.1.of_le (by norm_num)) (by simpa only [uIcc_of_le huv] using hseg)
  have hMaj : ContinuousOn (fun t : ℝ => (|u|/|t|)^d) (Icc u v) :=
    (continuousOn_const.div continuous_abs.continuousOn
      (fun t ht => (abs_pos.mpr (ht.2.trans_lt hv).ne).ne')).rpow_const
      (fun t ht => Or.inl (div_pos hU (abs_pos.mpr (ht.2.trans_lt hv).ne)).ne')
  have hJet : ContDiffOn ℝ 1 (partialV G r) G :=
    contDiffOn_partialV (hs.2.2.2.1.of_le (by norm_num)) hs.2.1
  have hComp := intervalIntegral.integral_mono_on huv
    ((hJet.continuousOn.comp (by fun_prop) hseg).intervalIntegrable_of_Icc (μ := volume) huv)
    ((hMaj.const_mul (A/2)).intervalIntegrable_of_Icc (μ := volume) huv) hRay
  simp only [Function.comp_apply] at hComp
  rw [hInt, hrc, sub_zero, intervalIntegral.integral_const_mul] at hComp
  have hR : r (u,v) ≤ (A/(2*(1-d)))*|u| := by
    refine hComp.trans ((mul_le_mul_of_nonneg_left (LocRi191.improveA3_power_integral huv hv hd₁)
      (by positivity : 0 ≤ A/2)).trans_eq ?_)
    field_simp [ne_of_gt (sub_pos.mpr hd₁)]
  have hTermV : |r (u,v)*partialV G Ω (u,v)| ≤ (A*B/(2*(1-d)))*X^(d+1) := by
    rw [abs_mul, abs_of_nonneg (hr _ hp), Real.rpow_add hX, Real.rpow_one]
    refine (mul_le_mul hR hΩv (abs_nonneg _) (by positivity)).trans_eq ?_
    simp only [X]
    ring
  have hTermR : |Ω (u,v)*partialV G r (u,v)| ≤ (A^2/2)*X^(d+1) := by
    rw [abs_mul, abs_of_pos (hs.2.2.2.2.2.1 _ hp), abs_of_nonneg hVpos]
    calc
      _ ≤ (A*X^d)*((A/2)*X^d) :=
        mul_le_mul (hΩ v ⟨huv,le_rfl⟩) (hRay v ⟨huv,le_rfl⟩) hVpos (by positivity)
      _ = (A^2/2)*X^(d+d) := by rw [Real.rpow_add hX]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)) (by positivity)
  rw [(radiusWave_derivatives (LocRi191.gtContU_solution_two hs) hCl _ hp).1,
    abs_mul, abs_div, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  exact (mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add hTermV hTermR))
    (by positivity)).trans_eq (by ring)

private theorem secondRadiusBeforeCone {c Λ uIn a eps C : ℝ}
    {Ω r φ : ℝ × ℝ → ℝ} (hce : cEps c eps ≠ 0) (ha : a < 0) (hC : 0 ≤ C) :
    let G := regionIEps uIn a c Λ eps
    let d := (cEps c eps)^2
    IsDoubleNullSolution 3 Λ G Ω r φ →
    HasCenterData G (phiCenterLog (cEps c eps)) Ω r φ →
    (∀ p ∈ G, |partialU G (partialV G (partialV G r)) p| ≤ C*(|p.1|/|p.2|)^(d+1)) →
    ∀ p ∈ G, p.2 ≤ a → p.2-p.1 ≤ 2*r p →
      |partialV G (partialV G r) p| ≤ 2*C*r p*(|p.1|/|p.2|)^(d+1) := by
  intro G d hs hd hMixed p hp hpA hGap
  have hpv := hpA.trans_lt ha
  have huv := hp.2.2.1
  have hHor (s : ℝ) (ht : s ∈ Icc p.1 p.2) : (s,p.2) ∈ G :=
    rr63Dc2I2_triangleInRegion hce ha hp ⟨ht.1,ht.2.trans hpA,ht.2,le_rfl⟩
  have hPc := hHor p.2 ⟨huv,le_rfl⟩
  have hZero := (r63b4_radiusSecondCentre (LocRi191.gtContU_solution_two hs) hd hPc).2
  have hTr := r63b4_outgoingRadiusSecondTransport (d := d) hs.2.1
    (hs.2.2.2.1.of_le (by norm_num)) huv le_rfl hpv (by dsimp [d]; positivity) hC hHor
    (fun s ht => hMixed (s,p.2) (hHor s ⟨ht.1.le,ht.2.le⟩))
  rw [hZero,abs_zero,zero_add,Prod.mk.eta] at hTr
  exact hTr.trans (by
    calc
      _ ≤ C*(2*r p)*(|p.1|/|p.2|)^(d+1) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hGap hC) (by positivity)
      _ = _ := by ring)

/-- The mixed radius jet throughout the fixed range, and the second
outgoing jet on the portion where the incoming endpoint is the centre. -/
theorem rrF1RI_radiusDerivativesOnInheritedRange {n : ℕ} {Λ η : ℝ}
    (hn : 4 ≤ n) (hΛ : Λ < 0) (hη : η ∈ Ioc (0 : ℝ) 1) :
    let L1 := rrF1L1_source hn hΛ
    let params := rrP_source hn hΛ hη.1
    let cut := params.choose_spec.2.2.choose_spec.2.choose_spec.2.choose_spec.2
    let U := min params.choose L1.choose_spec.2.choose
    let e := min cut.choose L1.choose_spec.2.choose_spec.2.choose
    ∃ C > 0, ∃ A > 0, ∃ B > 0, ∃ R > 0, ∀ c : ℝ, c^2 = (2*(n : ℝ)-1)/(2*(n : ℝ)) →
    ∀ uIn ∈ Ico (-U) 0, ∀ eps ∈ Ioo (0 : ℝ) (min e (eps1 uIn)),
      let a := uEps eps
      let z := epsilonSeam c Λ eps
      let G := regionIEps uIn a c Λ eps
      let ce := cEps c eps
      ∀ D : NonCollapsingSolutionData a z eps Λ,
        D.domain = regionK (c^2) (curveCoeffEps c Λ 0) uIn → D.domainEps = G →
        HasCenterData D.domain (phiCenterLog c) D.OmegaSq D.radius D.phi →
        HasCenterData G (phiCenterLog ce) D.OmegaEpsSq D.radiusEps D.phiEps →
        ∀ p ∈ G,
          |partialU G (partialV G (partialV G D.radiusEps)) p| ≤
            C*(|p.1|/|p.2|)^(ce^2+1) ∧
          (p.2 ≤ a → |partialV G (partialV G D.radiusEps) p| ≤
            2*C*D.radiusEps p*(|p.1|/|p.2|)^(ce^2+1)) ∧
          D.OmegaEpsSq p ≤ A*(|p.1|/|p.2|)^(ce^2) ∧
          |partialV G D.OmegaEpsSq p| ≤ B*(|p.1|/|p.2|)^(ce^2)/|p.2| ∧
          |partialV G (partialV G D.OmegaEpsSq) p| ≤ R*(|p.1|/|p.2|)^(ce^2)/|p.2|^2 ∧
          D.radiusEps p ≤ R*|p.1| ∧
          |partialV G D.radiusEps p| ≤ (A/2)*(|p.1|/|p.2|)^(ce^2) := by
  intro L1 params cut U e
  let M := L1.choose
  let A := Real.exp (M*(2+4*Real.log 2))
  let B := A*(1+M+M)
  let C := (|Λ|/2)*(A*B*(n:ℝ)+A^2/2)
  let P := 1+M+M
  let R := A*(M+M+|Λ|/2+1+P^2)+A*n
  have hM : 0 < M := L1.choose_spec.1
  have hA : 0 < A := Real.exp_pos _
  have hB : 0 < B := by dsimp [B]; positivity
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hΛabs : 0 < |Λ| := abs_pos.mpr hΛ.ne
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨C,hC,A,hA,B,hB,R,by dsimp [R,P]; positivity,?_⟩
  obtain ⟨_,hU1,_,heCap,_,hNum⟩ := rrF1RI_inheritedRange hn hΛ hη
  intro c hc uIn hu eps he a z G ce D hDB hDG hdB hdG
  let Ω := D.OmegaEpsSq
  let r := D.radiusEps
  let F := eps*|a|^(2-c^2*(c^2+1))
  let anomaly := fun v => if a < v then eps*(2-eps)*
    (partialV D.domain (partialV D.domain D.radius) (a,v)/partialV D.domain D.radius (a,v)) else 0
  let anomaly₂ := fun v => if a < v then eps*(2-eps)*
    (partialV D.domain (partialV D.domain (partialV D.domain D.radius)) (a,v)/
      partialV D.domain D.radius (a,v)-
      (partialV D.domain (partialV D.domain D.radius) (a,v)/partialV D.domain D.radius (a,v))^2) else 0
  have hu1 : -1 ≤ uIn := (neg_le_neg hU1).trans hu.1
  have he' := he.2.trans_le (min_le_left _ _)
  have he16 := he'.le.trans heCap
  have hIn := rrF1RI_beforeEpsilonEnd hu1 hu.2 he.1 (he.2.trans_le (min_le_right _ _))
  have hUL := min_le_right params.choose L1.choose_spec.2.choose
  have heL := he'.trans_le (min_le_right cut.choose L1.choose_spec.2.choose_spec.2.choose)
  have huL : |uIn| ≤ L1.choose_spec.2.choose := by
    rw [abs_of_neg hu.2]
    exact (show -uIn ≤ U by simpa only [neg_neg] using neg_le_neg hu.1).trans hUL
  have hRows := rrF1RI_signedLapseOnPrescribedFields hn hΛ c hc uIn hu.2
    huL eps he.1 heL hIn D hDB hDG hdB hdG
  obtain ⟨hc₀,hc₁⟩ := rrP_sourceParameterBounds hn hc
  have hShift := rrP_parameterShifts hc₀ hc₁ he.1.le he16
  have hce₁ : ce^2 < 1 := hShift.2.2.2.2.1.trans_lt hc₁
  have hce : ce ≠ 0 := sq_pos_iff.mp ((by norm_num : (0:ℝ) < 3/4).trans hShift.2.2.2.1)
  obtain ⟨hFe,hLog⟩ := hNum c eps hc he.1 he'.le
  have ha := uEps_neg he.1
  have hCl : G ⊆ closure (interior G) := regionI_subset_closure_interior hIn ha hΛ hce D.hab
  have hG0 : G ⊆ D0 := by
    intro x hx
    exact ⟨hx.2.2.1, hx.2.2.2.trans_lt (vCurveEps_neg c Λ eps x.1 hΛ hce (hx.2.1.trans_lt ha))⟩
  have hs : IsDoubleNullSolution 3 Λ G Ω r D.phiEps := hDG ▸ D.solutionEps
  have hLower : ∀ p ∈ G, 1/2 ≤ partialV G r p ∧ (p.2-p.1)/2 ≤ r p := by
    have h := epsilon_radiusLower_from_sourceData hΛ.le (rrP_curveCoefficient_pos hΛ)
      hce ha D hDB hDG rfl hdB (hDG.symm ▸ hdG)
    rw [hDG] at h
    exact h
  have hDen : (2*(1-ce^2))⁻¹ ≤ (n : ℝ) := by
    have hEq : (n:ℝ)*(2*(1-c^2)) = 1 := by rw [hc]; field_simp; ring
    refine (inv_le_iff_one_le_mul₀ (mul_pos (by norm_num) (sub_pos.mpr hce₁))).2 ?_
    calc
      1 = (n:ℝ)*(2*(1-c^2)) := hEq.symm
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (sub_le_sub_left hShift.2.2.2.2.1 1) (by norm_num)) (by positivity)
  have hBounds (p : ℝ × ℝ) (hp : p ∈ G) :
      Ω p ≤ A*(|p.1|/|p.2|)^(ce^2) ∧
      |partialV G Ω p| ≤ B*(|p.1|/|p.2|)^(ce^2)/|p.2| ∧
      |partialV G (partialV G Ω) p| ≤ R*(|p.1|/|p.2|)^(ce^2)/|p.2|^2 := by
    have hp0 := hG0 hp
    have hpu : |p.1| ≤ 1 := by
      rw [abs_of_neg (hp0.1.trans_lt hp0.2)]
      simpa only [neg_neg] using neg_le_neg (hu1.trans hp.1)
    have hseg (x : ℝ) (hx : x ∈ Icc p.1 p.2) : (p.1,x) ∈ G :=
      ⟨hp.1,hp.2.1,hx.1,hx.2.trans hp.2.2.2⟩
    have hCentre := hdG.2 _ (hseg p.1 ⟨le_rfl,hp0.1⟩) rfl
    have hLog' : F*Real.log (|p.1|/|p.2|) ≤ 4*Real.log 2 :=
      (mul_le_mul_of_nonneg_right hFe (Real.log_nonneg ((one_le_div (abs_pos.mpr hp0.2.ne)).2
        (by rw [abs_of_neg hp0.2, abs_of_neg (hp0.1.trans_lt hp0.2)]; exact neg_le_neg hp0.1)))).trans
        (hLog uIn hu p hp)
    have hErr (q : ℝ × ℝ) (hq : q ∈ G) :
        |partialV G (logLapseError Ω ce) q| ≤
          M*(|q.1|^((1-ce^2)*(3+2*ce^2)/2)*Real.sqrt (|q.1|/|q.2|)) + M*F*|q.2|⁻¹ := by
      obtain ⟨h1,_,_,_,_,hA1,_⟩ := hRows.2 q hq
      have htri := abs_add_le (partialV G (logLapseError Ω ce) q-anomaly q.2) (anomaly q.2)
      rw [sub_add_cancel] at htri
      exact htri.trans (add_le_add h1 hA1)
    have hΩbound : Ω p ≤ A*(|p.1|/|p.2|)^(ce^2) :=
      rrF1RI_crudeLapseFromSignedJet hs hG0 hM.le hce₁.le hp0.1 hp0.2 hpu hseg
        hCentre.2.2.2.2.1 hLog' (fun t ht => hErr _ (hseg t ht))
    have hF₁ : F ≤ 1 := hFe.trans (he16.trans (by norm_num))
    have hMF : M*F ≤ M := mul_le_of_le_one_right hM.le hF₁
    have hFirst := r63b4_crudeFirstOutgoingLapse (H := M) (LocRi191.gtContU_solution_two hs)
      hG0 hce₁.le hM.le hp hpu hΩbound (by
        simpa only [div_eq_mul_inv] using (hErr p hp).trans
          (add_le_add le_rfl (mul_le_mul_of_nonneg_right hMF (by positivity))))
    have hErr₂ : |partialV G (partialV G (logLapseError Ω ce)) p+Λ/2| ≤
        M*(|p.1|/|p.2|)^(ce^2+1)+M/|p.2|^2 := by
      obtain ⟨_,_,h₂,_,_,_,hA₂⟩ := hRows.2 p hp
      have htri := abs_add_le
        (partialV G (partialV G (logLapseError Ω ce)) p+Λ/2-anomaly₂ p.2) (anomaly₂ p.2)
      rw [sub_add_cancel] at htri
      have hv : 0 < |p.2| := abs_pos.mpr hp0.2.ne
      have hA₂' : |anomaly₂ p.2| ≤ M/|p.2|^2 := by
        have hW : |p.2|^(-2:ℝ) = (|p.2|^2)⁻¹ := by
          rw [show (-2:ℝ) = -(2:ℝ) by norm_num,Real.rpow_neg hv.le,Real.rpow_two]
        calc
          _ ≤ M*F*|p.2|^(-2:ℝ) := hA₂
          _ ≤ M*|p.2|^(-2:ℝ) := mul_le_mul_of_nonneg_right hMF (by positivity)
          _ = _ := by rw [hW,div_eq_mul_inv]
      exact htri.trans (add_le_add h₂ hA₂')
    have hSecond := (r63b4_crudeSecondOutgoingLapse (C := P) (B := M) (H := M)
      (LocRi191.gtContU_solution_two hs) hG0 hce₁.le hM.le hp hpu
      hΩbound hFirst.1 hErr₂).2
    refine ⟨hΩbound,hFirst.2,hSecond.trans ?_⟩
    have hCoef : A*(M+M+|Λ|/2+1+P^2) ≤ R :=
      le_add_of_nonneg_right (by positivity)
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hCoef (by positivity)) (by positivity)
  have hMixed (p : ℝ × ℝ) (hp : p ∈ G) :
      |partialU G (partialV G (partialV G r)) p| ≤ C*(|p.1|/|p.2|)^(ce^2+1) := by
    obtain ⟨huv,hv⟩ := hG0 hp
    have hseg (t : ℝ) (ht : t ∈ Icc p.1 p.2) : (p.1,t) ∈ G :=
      ⟨hp.1,hp.2.1,ht.1,ht.2.trans hp.2.2.2⟩
    have hpc := hseg p.1 ⟨le_rfl,huv⟩
    have hCentre := hdG.2 _ hpc rfl
    have h := radiusMixed_from_lapse hs hCl hce₁ hA.le huv hv hseg
      (fun q hq => (hdG.1 q hq).1) ((hdG.1 _ hpc).2.mpr rfl) hCentre.2.2.2.2.1
      hCentre.1 ((by norm_num : (0:ℝ) ≤ 1/2).trans (hLower p hp).1)
      (fun t ht => (hBounds _ (hseg t ht)).1) (hBounds p hp).2.1
    refine h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (add_le_add ?_ le_rfl) (by positivity)) (by positivity))
    simpa only [div_eq_mul_inv] using mul_le_mul_of_nonneg_left hDen (mul_nonneg hA.le hB.le)
  intro p hp
  obtain ⟨huv,hv⟩ := hG0 hp
  have hseg (t : ℝ) (ht : t ∈ Icc p.1 p.2) : (p.1,t) ∈ G :=
    ⟨hp.1,hp.2.1,ht.1,ht.2.trans hp.2.2.2⟩
  have hpc := hseg p.1 ⟨le_rfl,huv⟩
  have hCentre := hdG.2 _ hpc rfl
  have hRv (t : ℝ) (ht : t ∈ Icc p.1 p.2) :
      partialV G r (p.1,t) ≤ (A/2)*(|p.1|/|t|)^(ce^2) := by
    have H := outgoingRadius_le_lapseHalf hs ht.1
      (fun x hx => hseg x ⟨hx.1,hx.2.trans ht.2⟩)
      (fun q hq => (hdG.1 q hq).1) hCentre.2.2.2.2.1 hCentre.1
    exact (H.trans (div_le_div_of_nonneg_right (hBounds _ (hseg t ht)).1
      (by norm_num : (0:ℝ) ≤ 2))).trans_eq (by ring)
  have hRpos : 0 ≤ partialV G r p := (by norm_num : (0:ℝ) ≤ 1/2).trans (hLower p hp).1
  refine ⟨hMixed p hp,fun hpA => secondRadiusBeforeCone hce ha hC.le hs hdG hMixed p hp hpA
    (by simpa only [mul_comm] using (div_le_iff₀ (by norm_num : (0:ℝ) < 2)).mp (hLower p hp).2),
    (hBounds p hp).1,(hBounds p hp).2.1,(hBounds p hp).2.2,?_,?_⟩
  · have hInt := Energy2.integral_partialV_segment (a := p.1) (b := p.2) (u := p.1) hs.2.1
      (hs.2.2.2.1.of_le (by norm_num)) (by simpa only [uIcc_of_le huv] using hseg)
    have hMaj : ContinuousOn (fun t : ℝ => (|p.1|/|t|)^(ce^2)) (Icc p.1 p.2) :=
      (continuousOn_const.div continuous_abs.continuousOn
        (fun t ht => (abs_pos.mpr (ht.2.trans_lt hv).ne).ne')).rpow_const
        (fun t ht => Or.inl (div_pos (abs_pos.mpr (huv.trans_lt hv).ne)
          (abs_pos.mpr (ht.2.trans_lt hv).ne)).ne')
    have hJet : ContDiffOn ℝ 1 (partialV G r) G :=
      contDiffOn_partialV (hs.2.2.2.1.of_le (by norm_num)) hs.2.1
    have hComp := intervalIntegral.integral_mono_on huv
      ((hJet.continuousOn.comp (by fun_prop) hseg).intervalIntegrable_of_Icc (μ := volume) huv)
      ((hMaj.const_mul (A/2)).intervalIntegrable_of_Icc (μ := volume) huv) hRv
    simp only [Function.comp_apply] at hComp
    have hrc : r (p.1,p.1) = 0 := (hdG.1 _ hpc).2.mpr rfl
    rw [hInt,hrc,sub_zero,intervalIntegral.integral_const_mul,Prod.mk.eta] at hComp
    refine hComp.trans ((mul_le_mul_of_nonneg_left (LocRi191.improveA3_power_integral huv hv hce₁)
      (by positivity : 0 ≤ A/2)).trans ?_)
    calc
      _ = A*(2*(1-ce^2))⁻¹*|p.1| := by rw [mul_inv]; ring
      _ ≤ (A*n)*|p.1| := by gcongr
      _ ≤ R*|p.1| := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (abs_nonneg _)
  · rw [abs_of_nonneg hRpos]
    exact hRv _ ⟨huv,le_rfl⟩

end CriticalCollapse.Cond
