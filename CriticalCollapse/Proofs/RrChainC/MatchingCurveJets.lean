module

public import CriticalCollapse.Proofs.RrChainC.MatchingCurveChartFibre
public import CriticalCollapse.Proofs.RrChainC.MatchingCurveLapseFibre
public import CriticalCollapse.Proofs.RrChainC.MatchingCurveRemainderWeights
public import CriticalCollapse.Proofs.RrChainC.MatchingCurveSideFibre
public import CriticalCollapse.Proofs.RrChainC.CurveNormalizedJetPullback
public import CriticalCollapse.Proofs.RrChainC.CurveRadiusScalarTransfer

@[expose] public section

namespace CriticalCollapse.RrChainC
open Set Elem NCData GammaCe Ri211 Ria279 Rrx294 RrChainA RrChainB

/-- Graph node RR-F1-T2 (RR-F1-DOWNSTREAM §3.4, T2).
The actual corrected outgoing chart carries the three lapse reads and
the first three radius and weighted scalar jets on one RR-64-A matching
development. At the anomaly seam this export uses the left within-fibre
derivatives. -/
theorem rrF1T2_matchingCurveJets {n : ℕ} {Λ : ℝ} (hn : 4 ≤ n) (hΛ : Λ < 0) :
    ∀ η ∈ Ioc (0 : ℝ) 1,
    ∃ U > 0, ∃ e > 0, ∃ C > 0,
    ∀ c : ℝ, c^2 = (2*(n:ℝ)-1)/(2*(n:ℝ)) →
    ∀ uIn ∈ Ico (-U) 0,
    ∀ eps ∈ Ioo (0:ℝ) (min e (eps1 uIn)),
    let a := uEps eps
    let b := epsilonSeam c Λ eps
    let ce := cEps c eps
    let m := firstStripIndex c eps
    let G := regionIEps uIn a c Λ eps
    ∃ D : NonCollapsingSolutionData a b eps Λ,
      D.domain = regionK (c^2) (curveCoeffEps c Λ 0/4) uIn ∧ D.domainEps = G ∧
      HasCenterData D.domain (phiCenterLog c) D.OmegaSq D.radius D.phi ∧
      HasCenterData G (phiCenterLog ce) D.OmegaEpsSq D.radiusEps D.phiEps ∧
      let Q := fun v : ℝ => -|v|^(1/(2*m))
      let v := outgoingPowerInverse m
      let H := fun t => eps*(2-eps)*Real.log (2*partialV D.domain D.radius (a,t))
      let E := fun t => if Q a < t then H (v t) else H (v (Q a))
      let F := renormalizedV E (Q b)
      ∀ u ∈ Icc uIn a,
        let p := (u,vCurveEps c Λ eps u)
        let l := if a < p.2 then a else u
        let V := Q p.2
        let J := Icc (Q l) V
        let K := Icc (F (Q l)) (F V)
        let w := Function.invFunOn F J
        let L := fun t => Real.log ((2*m*|t|^(2*m-1)*D.OmegaEpsSq (u,v t))*Real.exp (-E t))
        let R := fun t => D.radiusEps (u,v t)
        let P := fun t => D.phiEps (u,v t)
        let h₁ := derivWithin E J V
        let h₂ := iteratedDerivWithin 2 E J V
        let X := |u|
        let W := |V|
        let lead := 4*ce^2*iteratedDerivWithin 3
          (fun t => Real.log (1+|t|^m*X^(-1/2:ℝ))) J V
        p ∈ G ∧
        |derivWithin (L ∘ w) K (F V)| ≤ C*X^(-1/2:ℝ)*W^(m-1) ∧
        |iteratedDerivWithin 2 L J V| ≤ C*X^(-1/2:ℝ)*W^(m-2) ∧
        |iteratedDerivWithin 3 L J V-lead| ≤ C*W^(m-2) ∧
        |iteratedDerivWithin 3 (L ∘ w) K (F V)-Real.exp (-3*E V)*lead| ≤
          C*X^(-1/2:ℝ)*W^(m-2) ∧
        (∀ f : ℝ → ℝ, (f = L ∨ f = R ∨ f = P) →
          derivWithin (f ∘ w) K (F V) = Real.exp (-E V)*derivWithin f J V ∧
          iteratedDerivWithin 2 (f ∘ w) K (F V) =
            Real.exp (-2*E V)*(iteratedDerivWithin 2 f J V-h₁*derivWithin f J V) ∧
          iteratedDerivWithin 3 (f ∘ w) K (F V) =
            Real.exp (-3*E V)*(iteratedDerivWithin 3 f J V-
              3*h₁*iteratedDerivWithin 2 f J V+(2*h₁^2-h₂)*derivWithin f J V)) ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
          |iteratedDerivWithin j (R ∘ w) K (F V)| ≤ C*W^(2*m-j) ∧
          Real.sqrt (D.radiusEps p)*|iteratedDerivWithin j (P ∘ w) K (F V)| ≤ C*W^(m-j)) := by
  obtain ⟨B,hB,HB⟩ := rrF1T2_matchingCurveChartFibre hn hΛ
  intro η hη
  obtain ⟨U₀,hU₀,e₀,he₀,C₀,hC₀,HD⟩ := rrF1T2_matchingCurveRemainderWeights hn hΛ η hη
  let uA := ((2:ℝ)^(33/20:ℝ)*curveCoeffEps
    (Real.sqrt ((2*(n:ℝ)-1)/(2*(n:ℝ)))) Λ 0)^(-4/7:ℝ)
  let U₁ := min (rr63RegionICutoff hn hΛ) (min 1 uA)
  let e₁ := min (1/16:ℝ) (1/(16*(1+|Real.log |Λ|/Real.log 4|)))
  let U := min U₀ U₁
  let e := min e₀ e₁
  let M := 4*(n:ℝ)+4*(2*(n:ℝ))^2+C₀
  let C := 8*(2+4*B+2*B^2)*M
  have hn₀ : (0:ℝ) ≤ n := by positivity
  have hM : 0 < M := by dsimp only [M]; positivity
  have hM₁ : 4*(n:ℝ)+C₀ ≤ M := by dsimp only [M]; linarith only [sq_nonneg (2*(n:ℝ))]
  have hM₂ : 4*(2*(n:ℝ))^2+C₀ ≤ M := by dsimp only [M]; linarith only [hn₀]
  have hM₀ : C₀ ≤ M := (le_add_of_nonneg_left (by positivity)).trans hM₁
  have hC : 0 < C := by dsimp only [C]; positivity
  have hTC : 8*(2+4*B+2*B^2)*M ≤ C := le_rfl
  have hT0 : 16 ≤ 8*(2+4*B+2*B^2) := by nlinarith only [hB,sq_nonneg B]
  have hMC : M ≤ C := by
    exact (le_mul_of_one_le_left hM.le (by linarith only [hT0])).trans hTC
  have hCP : 0 < uA := by
    dsimp only [uA]
    exact Real.rpow_pos_of_pos (mul_pos (by positivity) (rrP_curveCoefficient_pos hΛ)) _
  have hCutPos : 0 < rr63RegionICutoff hn hΛ :=
    (Classical.choose_spec (rrF1ChDef_uniformRegionIAnomaly hn hΛ)).1
  refine ⟨U,lt_min hU₀ (lt_min hCutPos (lt_min one_pos hCP)),
    e,lt_min he₀ (by dsimp only [e₁]; positivity),C,hC,?_⟩
  intro c hc uIn huIn eps he a b ce m G
  have hU₀' : uIn ∈ Ico (-U₀) 0 := ⟨(neg_le_neg (min_le_left _ _)).trans huIn.1,huIn.2⟩
  have hU₁' : uIn ∈ Ico (-U₁) 0 := ⟨(neg_le_neg (min_le_right _ _)).trans huIn.1,huIn.2⟩
  have hU₂' : uIn ∈ Ico (-(min 1 uA)) 0 := ⟨(neg_le_neg (min_le_right _ _)).trans hU₁'.1,huIn.2⟩
  have he₀' : eps ∈ Ioo 0 (min e₀ (eps1 uIn)) :=
    ⟨he.1,he.2.trans_le (min_le_min_right _ (min_le_left _ _))⟩
  have he₁' : eps ∈ Ioo 0 (min e₁ (eps1 uIn)) :=
    ⟨he.1,he.2.trans_le (min_le_min_right _ (min_le_right _ _))⟩
  have he₂' : eps ∈ Ioc 0 e₁ := ⟨he.1,(he₁'.2.trans_le (min_le_left _ _)).le⟩
  have he16 : eps ≤ 1/16 := he₂'.2.trans (min_le_left _ _)
  obtain ⟨hc0,hc1⟩ := rrP_sourceParameterBounds hn hc
  have hPar := rrP_parameterShifts hc0 hc1 he.1.le he16
  have hxlo : (3/4:ℝ) < ce^2 := hPar.2.2.2.1
  have hxhi : ce^2 < 1 := hPar.2.2.2.2.1.trans_lt hc1
  have hDen : 0 < 2*(1-ce^2) := by linarith only [hxhi]
  have hm : 1 ≤ m := (le_div_iff₀ hDen).2 (by linarith only [hxlo])
  have hmN : m ≤ n := by
    apply (div_le_iff₀ hDen).2
    have ht : (n:ℝ)*(2*(1-c^2)) = 1 := by rw [hc]; field_simp; ring
    have hg : 2*(1-c^2) ≤ 2*(1-ce^2) := by linarith only [hPar.2.2.2.2.1]
    calc
      (1:ℝ) = (n:ℝ)*(2*(1-c^2)) := ht.symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hg hn₀
  have hIdx : 2*m*ce^2 = 2*m-1 := by
    have hi : 2*m*(1-ce^2) = 1 := by
      change 2*(1/(2*(1-ce^2)))*(1-ce^2) = 1
      field_simp [ne_of_gt (sub_pos.mpr hxhi)]
    linarith only [hi]
  have hmPow : 0 ≤ 1/(2*m) := by positivity
  obtain ⟨D,hDB,hDG,hDC,hDE,hRows⟩ := HD c hc uIn hU₀' eps he₀'
  refine ⟨D,hDB,hDG,hDC,hDE,?_⟩
  intro Q v H E F u hu p l V J K w L R P h₁ h₂ X W lead
  obtain ⟨hul,hlp,hp0,hpb,hJV,hFibre,hG0,hErr,hR,hP,hEqJets⟩ :=
    rrF1T2_matchingCurveSideFibre hn hΛ hc hU₂' he₂' hu D hDG
  have hChartSide : V ≤ Q a ∨ Q a ≤ Q l := by
    by_cases hr : a < p.2
    · right
      simp only [l,ite_eq_left hr,le_refl]
    · left
      apply neg_le_neg
      have ha := uEps_neg he.1
      rw [abs_of_neg ha,abs_of_neg hp0]
      exact Real.rpow_le_rpow (neg_nonneg.mpr ha.le) (neg_le_neg (le_of_not_gt hr)) hmPow
  have hChartEnd : V ≤ Q b := by
    apply neg_le_neg
    have hb : b < 0 := vCurveEps_neg c Λ eps a hΛ
      (sq_pos_iff.mp (by linarith only [hxlo])) (uEps_neg he.1)
    rw [abs_of_neg hb,abs_of_neg hp0]
    exact Real.rpow_le_rpow (neg_nonneg.mpr hb.le) (neg_le_neg hpb) hmPow
  obtain ⟨hE,HE⟩ := HB c hc uIn hU₁' eps he₁' D hDB hDC (Q l) V hJV hChartEnd hChartSide
  have hV : V ∈ J := ⟨hJV.le,le_rfl⟩
  have hF x (hx : x ∈ J) : HasDerivWithinAt F (Real.exp (E x)) J x := (HE x hx).1
  obtain ⟨_,hE₀,hE₁,hE₂⟩ := HE V hV
  have hE₁' : |h₁| ≤ B := hE₁.trans (mul_le_of_le_one_right hB.le (he16.trans (by norm_num)))
  have hE₂' : |h₂| ≤ B/W :=
    hE₂.trans (div_le_div_of_nonneg_right (mul_le_of_le_one_right hB.le
      (he16.trans (by norm_num))) (abs_nonneg _))
  have ha := uEps_neg he.1
  have hu0 := hu.2.trans_lt ha
  have hX : 0 < X := abs_pos.mpr hu0.ne
  have hX₁ : X ≤ 1 := by
    have hlo := hU₂'.1.trans hu.1
    change |u| ≤ 1
    rw [abs_of_neg hu0]
    linarith only [hlo,min_le_left (1:ℝ) uA]
  have hpSize : |p.2| ≤ 1 := by
    have hHalf := ((rr64A_sourceCurveCutoff hn hΛ).2 c hc uIn hU₂' eps he₂' u hu).2
    linarith only [hHalf,hX₁]
  have hVW : W = -V := abs_of_neg (neg_lt_zero.mpr
    (Real.rpow_pos_of_pos (abs_pos.mpr hp0.ne) _))
  have hW : 0 < W := abs_pos.mpr (neg_lt_zero.mpr
    (Real.rpow_pos_of_pos (abs_pos.mpr hp0.ne) _)).ne
  have hW₁ : W ≤ 1 := by
    rw [hVW]
    change -(-|p.2|^(1/(2*m))) ≤ 1
    rw [neg_neg]
    exact Real.rpow_le_one (abs_nonneg _) hpSize (by positivity)
  have hs : IsDoubleNullSolution 3 Λ G D.OmegaEpsSq D.radiusEps D.phiEps := by
    change D.domainEps = G at hDG
    rw [← hDG]
    exact D.solutionEps
  obtain ⟨hp,hB₁,hB₂,hB₃,hr₁,hr₂,hr₃,hφ⟩ := hRows u hu
  have hPhysSide : p.2 ≤ a ∨ a ≤ l := by
    by_cases hr : a < p.2
    · exact Or.inr (by simp only [l,hr,ite_true,le_refl])
    · exact Or.inl (le_of_not_gt hr)
  have hb0 : b < 0 := vCurveEps_neg c Λ eps a hΛ
    (sq_pos_iff.mp (by linarith only [hxlo])) ha
  obtain ⟨hL,hL₁,hL₂,hL₃⟩ := rrF1T2_matchingCurveLapseFibre D ha hb0 hpb hlp hul hPhysSide
    hm hmN hIdx hX₁ hpSize hC₀.le hs.2.1 hG0 hs.2.2.2.2.2.1 hErr hFibre
    (by simpa only [neg_neg,m,firstStripIndex,ce,G] using hB₁) (by simpa only [neg_neg,m,firstStripIndex,ce,G] using hB₂)
    (by simpa only [neg_neg,m,firstStripIndex,ce,G] using hB₃)
  have grow {s t f q : ℝ} (h : s ≤ t) (hq : 0 ≤ q) (hf : f ≤ s*q) :
      f ≤ t*q := hf.trans (mul_le_mul_of_nonneg_right h hq)
  change |derivWithin L J V| ≤ (4*(n:ℝ)+C₀)*X^(-1/2:ℝ)*(-V)^(m-1) at hL₁
  change |iteratedDerivWithin 2 L J V| ≤ (4*(2*(n:ℝ))^2+C₀)*X^(-1/2:ℝ)*(-V)^(m-2) at hL₂
  change |iteratedDerivWithin 3 L J V-lead| ≤ C₀*(-V)^(m-2) at hL₃
  rw [← hVW] at hL₁ hL₂ hL₃
  have hL₁' : |derivWithin L J V| ≤ M*X^(-1/2:ℝ)*W^(m-1) := by
    rw [mul_assoc]
    exact grow hM₁ (by positivity) (by rwa [← mul_assoc])
  have hL₂' : |iteratedDerivWithin 2 L J V| ≤ M*X^(-1/2:ℝ)*W^(m-2) := by
    rw [mul_assoc]
    exact grow hM₂ (by positivity) (by rwa [← mul_assoc])
  have hL₃' : |iteratedDerivWithin 3 L J V-lead| ≤ M*W^(m-2) :=
    grow hM₀ (by positivity) hL₃
  have hNorm := rrF1T2_normalizedLapseCurveWeights hJV hV hE hF hL
    hX hX₁ hW hW₁ hM.le hB.le hE₀ hE₁' hE₂' hL₁' hL₂' hL₃'
  have hCoef (k : ℝ) (hk : k ≤ 8*(2+4*B+2*B^2)) : k*M ≤ C :=
    (mul_le_mul_of_nonneg_right hk hM.le).trans hTC
  have hFirstCoef : 2*M ≤ C := hCoef 2 (by linarith only [hT0])
  have hThirdCoef : 8*(1+4*B+2*B^2)*M ≤ C := hCoef _ (by linarith)
  refine ⟨hp,?_,?_,grow hMC (by positivity) hL₃',?_,?_,?_⟩
  · have hx : |derivWithin (L ∘ w) K (F V)| ≤ 2*M*X^(-1/2:ℝ)*W^(m-1) := hNorm.1
    rw [mul_assoc]
    exact grow hFirstCoef (by positivity) (by rwa [← mul_assoc])
  · rw [mul_assoc]
    exact grow hMC (by positivity) (by simpa only [mul_assoc] using hL₂')
  · have hx : |iteratedDerivWithin 3 (L ∘ w) K (F V)-Real.exp (-3*E V)*lead| ≤
        8*(1+4*B+2*B^2)*M*X^(-1/2:ℝ)*W^(m-2) := hNorm.2.2.2
    have hc₃ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hThirdCoef (Real.rpow_nonneg hX.le (-1/2:ℝ)))
      (Real.rpow_nonneg hW.le (m-2))
    exact hx.trans hc₃
  · intro f hf
    have hSmooth : ContDiffOn ℝ 3 f J := by
      rcases hf with rfl | rfl | rfl
      · exact hL
      · exact hR
      · exact hP
    obtain ⟨d₁,d₂,d₃⟩ := rrF1T2_normalizedJetPullback hJV hV hE hF hSmooth
    refine ⟨d₁,?_,?_⟩
    · refine d₂.trans ?_
      have eq : iteratedDerivWithin 2 f J V = derivWithin (derivWithin f J) J V := by
        rw [iteratedDerivWithin_succ,iteratedDerivWithin_one]
      rw [eq]
      exact rrF1ChDef_second (uniqueDiffOn_Icc hJV) (hE.of_le (by norm_num))
          (hSmooth.of_le (by norm_num)) hV
    · exact (rrF1ChDef_subintervalThird hJV hE hF hSmooth hV).2
  · have hPos : 0 < D.radiusEps p := by
      refine lt_of_le_of_ne (hDE.1 p hp).1 ?_
      intro hz
      have hz' := (hDE.1 p hp).2.mp hz.symm
      exact (hul.trans_lt hlp).ne hz'
    let S := Real.sqrt (D.radiusEps p)
    have hS : 0 < S := Real.sqrt_pos.mpr hPos
    let J₀ := Icc (Q u) V
    have hR₀ (j : ℕ) (hj : 1 ≤ j) (hj' : j ≤ 3) :
        |iteratedDerivWithin j R J V| ≤ C₀*W^(2*m-j) := by
      have hEq : iteratedDerivWithin j R J V = iteratedDerivWithin j R J₀ V :=
        (hEqJets j hj').1
      rw [hEq,hVW]
      interval_cases j
      · simpa only [iteratedDerivWithin_one,Nat.cast_one,neg_neg,R,J₀,V,Q,p,v,m,firstStripIndex,ce] using hr₁
      · simpa only [Nat.cast_ofNat,neg_neg,R,J₀,V,Q,p,v,m,firstStripIndex,ce] using hr₂
      · simpa only [Nat.cast_ofNat,neg_neg,R,J₀,V,Q,p,v,m,firstStripIndex,ce] using hr₃
    have hP₀ (j : ℕ) (hj : 1 ≤ j) (hj' : j ≤ 3) :
        |iteratedDerivWithin j P J V| ≤ (C₀/S)*W^(m-j) := by
      have hEq : iteratedDerivWithin j P J V = iteratedDerivWithin j P J₀ V :=
        (hEqJets j hj').2
      rw [hEq,hVW,div_mul_eq_mul_div]
      apply (le_div_iff₀ hS).mpr
      rw [mul_comm _ S]
      simpa only [neg_neg,S,P,J₀,V,Q,p,v,m,firstStripIndex,ce] using hφ j hj hj'
    have hWeights {f : ℝ → ℝ} {q K₀ : ℝ} (hK₀ : 0 ≤ K₀)
        (hf : ContDiffOn ℝ 3 f J)
        (hRaw : ∀ j : ℕ, 1 ≤ j → j ≤ 3 → |iteratedDerivWithin j f J V| ≤ K₀*W^(q-j))
        (j : ℕ) (hj : 1 ≤ j) (hj' : j ≤ 3) :
        |iteratedDerivWithin j (f ∘ w) K (F V)| ≤
          (8*(2+4*B+2*B^2)*K₀)*W^(q-j) := by
      have h₂' : |derivWithin (derivWithin E J) J V| ≤ B/W := by
        have hEq : iteratedDerivWithin 2 E J V = derivWithin (derivWithin E J) J V := by
          rw [iteratedDerivWithin_succ,iteratedDerivWithin_one]
        change |iteratedDerivWithin 2 E J V| ≤ B/W at hE₂'
        exact hEq ▸ hE₂'
      have t₁ : |derivWithin f J V| ≤ K₀*W^(q-1) := by
        simpa only [iteratedDerivWithin_one,Nat.cast_one] using hRaw 1 (by norm_num) (by norm_num)
      have t₂ : |derivWithin (derivWithin f J) J V| ≤ K₀*W^(q-2) := by
        simpa only [iteratedDerivWithin_succ,iteratedDerivWithin_zero,Nat.cast_ofNat]
          using hRaw 2 (by norm_num) (by norm_num)
      have t₃ : |derivWithin (derivWithin (derivWithin f J) J) J V| ≤ K₀*W^(q-3) := by
        simpa only [iteratedDerivWithin_succ,iteratedDerivWithin_zero,Nat.cast_ofNat]
          using hRaw 3 (by norm_num) (by norm_num)
      obtain ⟨g₁,g₂,_,g₃⟩ := rrF1T2_curveRadiusScalarTransfer (uniqueDiffOn_Icc hJV) hE hf hV
        hW hW₁ hK₀ hB.le hE₀ hE₁' h₂' t₁ t₂ t₃
      obtain ⟨d₁,d₂,d₃⟩ := rrF1T2_normalizedJetPullback hJV hV hE hF hf
      interval_cases j
      · change |iteratedDerivWithin 1 (f ∘ w) K (F V)| ≤ _
        rw [iteratedDerivWithin_one,Nat.cast_one]
        have d : derivWithin (f ∘ w) K (F V) = hatDerivative E J f V := d₁
        rw [d]
        exact grow (mul_le_mul_of_nonneg_right (by linarith only [hT0]) hK₀)
          (by positivity) g₁
      · change |iteratedDerivWithin 2 (f ∘ w) K (F V)| ≤ _
        have d : iteratedDerivWithin 2 (f ∘ w) K (F V) =
            hatDerivative E J (hatDerivative E J f) V := d₂
        rw [d,Nat.cast_ofNat]
        exact grow (mul_le_mul_of_nonneg_right (by nlinarith only [hB,sq_nonneg B]) hK₀)
          (by positivity) g₂
      · change |iteratedDerivWithin 3 (f ∘ w) K (F V)| ≤ _
        have d : iteratedDerivWithin 3 (f ∘ w) K (F V) =
            hatDerivative E J (hatDerivative E J (hatDerivative E J f)) V := d₃
        rw [d,Nat.cast_ofNat]
        exact g₃
    intro j hj hj'
    have hCR : 8*(2+4*B+2*B^2)*C₀ ≤ C :=
      (mul_le_mul_of_nonneg_left hM₀ (by positivity)).trans hTC
    refine ⟨grow hCR (by positivity) (hWeights hC₀.le hR hR₀ j hj hj'),?_⟩
    have hMul := mul_le_mul_of_nonneg_left
      (hWeights (div_nonneg hC₀.le hS.le) hP hP₀ j hj hj') hS.le
    have hprod : S * ((8*(2+4*B+2*B^2)*(C₀/S))*W^(m-j)) =
        (8*(2+4*B+2*B^2)*C₀)*W^(m-j) := by field_simp
    exact grow hCR (by positivity) (hMul.trans_eq hprod)

end CriticalCollapse.RrChainC
