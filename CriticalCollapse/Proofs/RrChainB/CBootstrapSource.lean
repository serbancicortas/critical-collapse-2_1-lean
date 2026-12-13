module

public import CriticalCollapse.Proofs.RrChainB.CSourceRadius
public import CriticalCollapse.Proofs.RrChainB.CSourceEnergy
public import CriticalCollapse.Proofs.RrChainB.CSourceLog
public import CriticalCollapse.Proofs.RrChainB.CSourceNormalization

@[expose] public section
namespace CriticalCollapse.RrChainB
open Set MeasureTheory DoubleNull NCData GammaCe Ri211 RiEps Elem

private theorem div_le_half_of_le_half_mul {x w : ℝ} (hw : 0 ≤ w)
    (h : x ≤ (1/2)*w) : x/w ≤ 1/2 := by
  rcases lt_or_eq_of_le hw with hw' | hw'
  · exact (div_le_iff₀ hw').2 h
  · rw [← hw',div_zero]
    norm_num

private theorem le_mul_of_div_le_when_zero {x w k : ℝ} (hw : 0 ≤ w)
    (hz : w = 0 → x = 0) (h : x/w ≤ k) : x ≤ k*w := by
  rcases lt_or_eq_of_le hw with hw' | hw'
  · exact (div_le_iff₀ hw').1 h
  · rw [hz hw'.symm,← hw',mul_zero]

/-- Graph node RR-63-C (P63-65-RERUNS §3.3):
the full I-c, I-d and I-e estimates hold on the prescribed solutions
with one constant before the admissible cone and epsilon. The exact
equations, centre and cone data, radius and forcing estimates, and
bootstrap initialization and closure are consumed internally. -/
theorem rr63C_sourceContract {n : ℕ} {L theta : ℝ}
    (hn : 4 ≤ n) (hL : L < 0) (ht : theta ∈ Ioc (0:ℝ) (1/(40*(n:ℝ)))) :
    ∃ C > 0, ∃ uRR > 0, ∃ epsRR > 0, ∀ c : ℝ,
      c^2 = (2*(n:ℝ)-1)/(2*(n:ℝ)) →
      ∀ uIn ∈ Ico (-uRR) (0:ℝ),
      ∀ eps ∈ Ioo (0:ℝ) (min epsRR (eps1 uIn)),
      ∀ S : NonCollapsingSolutionData (uEps eps) (vCurveEps c L eps (uEps eps)) eps L,
      S.domain = regionK (c^2) (curveCoeffEps c L 0/4) uIn →
      S.domainEps = regionIEps uIn (uEps eps) c L eps →
      HasCenterData S.domain (phiCenterLog c) S.OmegaSq S.radius S.phi →
      HasCenterData S.domainEps (phiCenterLog ((1-eps)*c)) S.OmegaEpsSq S.radiusEps S.phiEps →
      let D := S.domainEps
      let g := fun q => S.OmegaSq q/partialV S.domain S.radius q
      let ge := fun q => S.OmegaEpsSq q/partialV D S.radiusEps q
      let df := scalarDifference S.phi S.phiEps eps
      let dr := radiusDifference S.radius S.radiusEps
      let dl := logarithmicGammaDifference g ge eps
      let alpha := c^2*(c^2+1)
      ∀ p ∈ D,
        deltaEnergy D df (uEps eps) p ≤ C*eps^2*S.radius p*|p.1|^(2-alpha+alpha*(1-c^2)/c^2-4*theta) ∧
        |dl p| ≤ C*eps*|p.1|^(2-alpha-4*theta) ∧
        |partialV D dr p| ≤ C*eps*(S.radius p)^2*|p.1/p.2|^(c^2+theta) ∧
        |partialU D dr p| ≤ C*eps*S.radius p*|p.1| ∧
        |dr p| ≤ C*eps*(S.radius p)^2*|p.1| := by
  obtain ⟨N,hN,UR,hUR,eR,heR,HR⟩ := rr63C_sourceRadiusBootstrap hn hL ht
  let d := (2*(n:ℝ)-1)/(2*(n:ℝ))
  let a := d+theta
  have hnR : (4:ℝ) ≤ n := by exact_mod_cast hn
  have hd0 : 0 < d := div_pos (by linarith only [hnR]) (by positivity)
  have hdn : d*(2*(n:ℝ)) = 2*(n:ℝ)-1 := by dsimp [d]; field_simp
  have htn := (le_div_iff₀ (show 0 < 40*(n:ℝ) by positivity)).mp ht.2
  have ha : a < 1 := by
    apply (mul_lt_mul_iff_right₀ (show 0 < 2*(n:ℝ) by positivity)).mp
    dsimp only [a]
    nlinarith only [hdn,htn]
  have ha0 : 0 ≤ a := add_nonneg hd0.le ht.1.le
  let K := N+N/(1-a)
  have hK : 0 ≤ K := add_nonneg hN.le (div_nonneg hN.le (sub_pos.mpr ha).le)
  have hNK : N ≤ K := le_add_of_nonneg_right (div_nonneg hN.le (sub_pos.mpr ha).le)
  have hNK' : N/(1-a) ≤ K := le_add_of_nonneg_left hN.le
  obtain ⟨M,hM,UE,hUE,eE,heE,HE⟩ := rr63C_sourceEnergyBootstrap hn hL ht K hK
  obtain ⟨UL,hUL,eL,heL,HL⟩ := rr63C_sourceLogBootstrap hn hL ht K M hK hM.le
  obtain ⟨UN,hUN,eN,heN,HN⟩ := rr63C_sourceBootstrapNormalization hn hL
  let U := min UR (min UE (min UL (min UN 1)))
  let eP := 1/(16*(1+|Real.log (|L|)/Real.log 4|))
  let eB := min eR (min eE (min eL (min eN (min (1/16 : ℝ) eP))))
  let C := 1+M+K
  refine ⟨C,by dsimp [C]; positivity,U,
    lt_min hUR (lt_min hUE (lt_min hUL (lt_min hUN (by norm_num)))),eB,
    lt_min heR (lt_min heE (lt_min heL (lt_min heN (lt_min (by norm_num) (by dsimp [eP]; positivity))))),?_⟩
  intro c hc uIn hu eps he S hdomB hdomE hdB hdE D g ge df dr dl alpha p hp
  have hU₂ : U ≤ min UE (min UL (min UN 1)) := min_le_right _ _
  have hU₃ := hU₂.trans (min_le_right UE (min UL (min UN 1)))
  have hU₄ := hU₃.trans (min_le_right UL (min UN 1))
  have hU1 := hU₄.trans (min_le_right UN (1:ℝ))
  have he₂ : eB ≤ min eE (min eL (min eN (min (1/16:ℝ) eP))) := min_le_right _ _
  have he₃ := he₂.trans (min_le_right eE (min eL (min eN (min (1/16:ℝ) eP))))
  have he₄ := he₃.trans (min_le_right eL (min eN (min (1/16:ℝ) eP)))
  have he₅ := he₄.trans (min_le_right eN (min (1/16:ℝ) eP))
  have liftU {W : ℝ} (hW : U ≤ W) : uIn ∈ Ico (-W) (0:ℝ) :=
    ⟨by linarith only [hu.1,hW],hu.2⟩
  have liftE {e : ℝ} (he' : eB ≤ e) : eps ∈ Ioo 0 (min e (eps1 uIn)) :=
    ⟨he.1,lt_min ((he.2.trans_le (min_le_left _ _)).trans_le he') (he.2.trans_le (min_le_right _ _))⟩
  have HRadius := HR c uIn eps hc (liftU (min_le_left _ _)) (liftE (min_le_left _ _))
    S hdomB hdomE hdB hdE
  have HEnergy := HE c uIn eps hc (liftU (hU₂.trans (min_le_left _ _))) (liftE (he₂.trans (min_le_left _ _)))
    S hdomB hdomE hdB hdE
  have HLog := HL c uIn eps hc (liftU (hU₃.trans (min_le_left _ _))) (liftE (he₃.trans (min_le_left _ _)))
    S hdomB hdomE hdB hdE
  have HNorm := HN c uIn eps hc (liftU (hU₄.trans (min_le_left _ _))) (liftE (he₄.trans (min_le_left _ _)))
    S hdomB hdomE hdB hdE
  have he0 := he.1.le
  have hu1 : -1 ≤ uIn := by linarith only [hu.1,hU1]
  have he16 : eps ≤ 1/16 := ((he.2.trans_le (min_le_left _ _)).le).trans (he₅.trans (min_le_left _ _))
  have heP' : eps ≤ eP := ((he.2.trans_le (min_le_left _ _)).le).trans (he₅.trans (min_le_right _ _))
  obtain ⟨hc0,hc1⟩ := RrChainA.rrP_sourceParameterBounds hn hc
  have hce : cEps c eps ≠ 0 := sq_pos_iff.mp (by
    linarith only [(Rrx294.rrP_parameterShifts hc0 hc1 he.1.le he16).2.2.2.1])
  have hcommon : D ⊆ S.domain := by
    change S.domainEps ⊆ S.domain
    rw [hdomB,hdomE]
    exact RrChainA.rrP_enlargedRegionInclusion hL hc0 hc1 he.1 he16 hu1 heP'
  have hpR : p ∈ regionIEps uIn (uEps eps) c L eps := hdomE ▸ hp
  let T := deltaTriangle (uEps eps) p
  have hsub : T ⊆ D := by
    change T ⊆ S.domainEps
    rw [hdomE]
    exact rr63Dc2I2_triangleInRegion hce (uEps_neg he.1) hpR
  have hpT : p ∈ T := ⟨le_rfl,hpR.2.1,hpR.2.2.1,le_rfl⟩
  have hpv : p.2 < 0 := hpR.2.2.2.trans_lt (vCurveEps_neg c L eps p.1 hL hce
    (hpR.2.1.trans_lt (uEps_neg he.1)))
  have hbeta : (2-alpha+alpha*(1-c^2)/c^2-4*theta) = 3-c^2-2*(c^2)^2-4*theta := by
    have hcne : c ≠ 0 := sq_pos_iff.mp (by linarith only [hc0])
    dsimp only [alpha]
    field_simp [hcne]
    ring
  let β := 2-alpha+alpha*(1-c^2)/c^2-4*theta
  let γ := 2-alpha-4*theta
  have ha_eq : a = c^2+theta := by dsimp [a,d]; rw [hc]
  let gD := fun q => S.OmegaSq q/partialV D S.radius q
  let dlD := logarithmicGammaDifference gD ge eps
  let WE := fun q : ℝ × ℝ => M*eps^2*S.radius q*|q.1|^β
  let WV := fun q : ℝ × ℝ => N*eps*(S.radius q)^2*|q.1/q.2|^a
  let WL := fun q : ℝ × ℝ => eps*|q.1|^γ
  let E := fun q => deltaEnergy D df (uEps eps) q
  let V := fun q => |partialV D dr q|
  let J := fun q => |dlD q|
  have hWE (q : ℝ × ℝ) (hq : q ∈ T) : 0 ≤ WE q := by
    have hr := (hdB.1 q (hcommon (hsub hq))).1
    dsimp [WE]
    positivity
  have hWV (q : ℝ × ℝ) : 0 ≤ WV q := by dsimp [WV]; positivity
  have hWL (q : ℝ × ℝ) (hq : q ∈ T) : 0 < WL q := by
    have hqu := (hq.2.2.1.trans hq.2.2.2).trans_lt hpv
    exact mul_pos he.1 (Real.rpow_pos_of_pos (abs_pos.mpr hqu.ne) _)
  have hRzero (q : ℝ × ℝ) (hq : q ∈ T) : q.1 = q.2 → S.radius q = 0 :=
    fun h => (hdB.1 q (hcommon (hsub hq))).2.mpr h
  have hVzero (q : ℝ × ℝ) (hq : q ∈ T) (h : q.1 = q.2) : V q = 0 := by
    have hqD := hsub hq
    have hqB := hcommon hqD
    have hb := S.solution.2.2.2.1.differentiableOn (by norm_num) q hqB
    have he' := S.solutionEps.2.2.2.1.differentiableOn (by norm_num) q hqD
    change |partialV D (fun q' => S.radiusEps q'-S.radius q') q| = 0
    rw [partialV_sub (S.solutionEps.2.1 q hqD) he' (hb.mono hcommon),
      Model2.partialV_subset hcommon S.solutionEps.2.1 hqD hb,
      (hdE.2 q hqD h).1,(hdB.2 q hqB h).1,sub_self,abs_zero]
  have hEzero (q : ℝ × ℝ) (hq : q ∈ T) (h : q.1 = q.2) : E q = 0 := by
    have hh : q.2 ≤ uEps eps := h ▸ hq.2.1
    simp only [E,deltaEnergy,h,min_eq_left hh,intervalIntegral.integral_same,zero_add]
  have hRofWE (q : ℝ × ℝ) (hq : q ∈ T) (hw : WE q = 0) : S.radius q = 0 := by
    have hqu := (hq.2.2.1.trans hq.2.2.2).trans_lt hpv
    have hw' : (M*eps^2)*S.radius q*|q.1|^β = 0 := hw
    exact (mul_eq_zero.mp ((mul_eq_zero.mp hw').resolve_right
      (Real.rpow_pos_of_pos (abs_pos.mpr hqu.ne) _).ne')).resolve_left
      (mul_pos hM (sq_pos_of_pos he.1)).ne'
  have hRofWV (q : ℝ × ℝ) (hq : q ∈ T) (hw : WV q = 0) : S.radius q = 0 := by
    have hqv := hq.2.2.2.trans_lt hpv
    have hqu := hq.2.2.1.trans_lt hqv
    have hw' : (N*eps)*(S.radius q)^2*|q.1/q.2|^a = 0 := hw
    have H := (mul_eq_zero.mp ((mul_eq_zero.mp hw').resolve_right
      (Real.rpow_pos_of_pos (abs_pos.mpr (div_ne_zero hqu.ne hqv.ne)) _).ne')).resolve_left
      (mul_pos hN he.1).ne'
    rw [pow_two] at H
    exact (mul_eq_zero.mp H).elim id id
  have hzWE (q : ℝ × ℝ) (hq : q ∈ T) (hw : WE q = 0) : E q = 0 :=
    hEzero q hq ((hdB.1 q (hcommon (hsub hq))).2.mp (hRofWE q hq hw))
  have hzWV (q : ℝ × ℝ) (hq : q ∈ T) (hw : WV q = 0) : V q = 0 :=
    hVzero q hq ((hdB.1 q (hcommon (hsub hq))).2.mp (hRofWV q hq hw))
  have hNorm := HNorm p hp a β γ M N ha0 hM hN
  have hStep (q : ℝ × ℝ) (hq : q ∈ T)
      (hZ : ∀ z ∈ deltaTriangle (uEps eps) q, E z/WE z ≤ 1 ∧ J z/WL z ≤ 1 ∧ V z/WV z ≤ 1) :
      E q/WE q ≤ 1/2 ∧ J q/WL q ≤ 1/2 ∧ V q/WV q ≤ 1/2 := by
    have hnest := rr63Dc2I2_triangleNested hq
    have hI (z : ℝ × ℝ) (hz : z ∈ deltaTriangle (uEps eps) q) :
        E z ≤ WE z ∧ J z ≤ WL z ∧ V z ≤ WV z := by
      obtain ⟨hE,hL,hV⟩ := hZ z hz
      refine ⟨?_,?_,?_⟩
      · rw [← one_mul (WE z)]
        exact le_mul_of_div_le_when_zero (hWE z (hnest hz)) (hzWE z (hnest hz)) hE
      · rw [← one_mul (WL z)]
        exact (div_le_iff₀ (hWL z (hnest hz))).1 hL
      · rw [← one_mul (WV z)]
        exact le_mul_of_div_le_when_zero (hWV z) (hzWV z (hnest hz)) hV
    have hR (z : ℝ × ℝ) (hz : z ∈ deltaTriangle (uEps eps) q) :=
      HRadius z (hsub (hnest hz)) (fun y hy => by
        have H := hI y (rr63Dc2I2_triangleNested hz hy)
        exact ⟨H.2.1,by simpa only [WV,ha_eq] using H.2.2⟩)
    have hRadius (z : ℝ × ℝ) (hz : z ∈ deltaTriangle (uEps eps) q) :
        |dr z| ≤ K*eps*(S.radius z)^2*|z.1| ∧
        |partialU D dr z| ≤ K*eps*S.radius z*|z.1| ∧
        |partialU D dr z| ≤ K*eps*(S.radius z)^2*|z.1/z.2|^(c^2+theta) ∧
        |partialV D dr z| ≤ K*eps*(S.radius z)^2*|z.1/z.2|^(c^2+theta) := by
      obtain ⟨hV',hU',hd,hU''⟩ := hR z hz
      rw [← ha_eq] at hV' hU' hd hU''
      have hr := (hdB.1 z (hcommon (hsub (hnest hz)))).1
      have hKa : (N/8)/(1-a) ≤ K := by
        exact ((div_le_div_iff_of_pos_right (sub_pos.mpr ha)).2 (by linarith only [hN])).trans hNK'
      have hKn : N/2 ≤ K := (by linarith only [hN] : N/2 ≤ N).trans hNK
      refine ⟨hd.trans ?_,hU'.trans ?_,?_,?_⟩
      · have H := mul_le_mul_of_nonneg_right hNK'
          (show 0 ≤ eps*(S.radius z)^2*|z.1| by positivity)
        convert H using 1 <;> ring
      · have H := mul_le_mul_of_nonneg_right hKa
          (show 0 ≤ eps*S.radius z*|z.1| by positivity)
        convert H using 1 <;> ring
      · rw [← ha_eq]
        exact hU''.trans (by gcongr)
      · rw [← ha_eq]
        exact hV'.trans (by gcongr)
    have hEnergy := HEnergy q (hsub hq) hRadius (fun z hz => (hI z hz).1)
    have hLog := HLog q (hsub hq) (fun z hz => ⟨(hRadius z hz).1,(hRadius z hz).2.2.2⟩)
      (by simpa only [WE,β,hbeta,E] using (hI q ⟨le_rfl,hq.2.1,hq.2.2.1,le_rfl⟩).1)
    have hOut := (hR q ⟨le_rfl,hq.2.1,hq.2.2.1,le_rfl⟩).1
    refine ⟨div_le_half_of_le_half_mul (hWE q hq) ?_,
      div_le_half_of_le_half_mul (hWL q hq).le ?_,div_le_half_of_le_half_mul (hWV q) ?_⟩
    · exact hEnergy.trans_eq (by dsimp [WE,β,alpha]; ring)
    · exact hLog.trans_eq (by dsimp [WL,γ,alpha]; ring)
    · rw [← ha_eq] at hOut
      exact hOut.trans_eq (by dsimp [WV]; ring)
  have hClosed := rr63C_closeThreeBootstrap (A := fun q => E q/WE q)
    (B := fun q => J q/WL q) (C := fun q => V q/WV q) hNorm.1 hNorm.2.2.1 hNorm.2.1
    (fun q hq => by
      have hs : (q.1,q.1) ∈ T := rr63Dc2I2_triangleVertical hq ⟨le_rfl,hq.2.2.1⟩
      have hr := hRzero _ hs rfl
      have hzeroE : WE (q.1,q.1) = 0 := by simp [WE,hr]
      have hzeroV : WV (q.1,q.1) = 0 := by simp [WV,hr]
      have hzeroL : J (q.1,q.1) = 0 := by
        change |dlD (q.1,q.1)| = 0
        have H : dlD (q.1,q.1) = 0 := hNorm.2.2.2 q hq
        rw [H,abs_zero]
      rw [hzeroE,hzeroV,hzeroL,div_zero,div_zero,zero_div]
      norm_num) hStep
  have hFinal (q : ℝ × ℝ) (hq : q ∈ T) : E q ≤ WE q ∧ J q ≤ WL q ∧ V q ≤ WV q := by
    obtain ⟨hE,hL,hV⟩ := hClosed q hq
    refine ⟨?_,?_,?_⟩
    · have H := le_mul_of_div_le_when_zero (hWE q hq) (hzWE q hq) hE
      exact H.trans (by linarith only [hWE q hq])
    · have H := (div_le_iff₀ (hWL q hq)).1 hL
      exact H.trans (by linarith only [(hWL q hq).le])
    · have H := le_mul_of_div_le_when_zero (hWV q) (hzWV q hq) hV
      exact H.trans (by linarith only [hWV q])
  have hRp := HRadius p hp (fun q hq => ⟨(hFinal q hq).2.1,
    by simpa only [WV,ha_eq] using (hFinal q hq).2.2⟩)
  have hlg : dl p = dlD p := by
    have H := Model2.partialV_subset hcommon S.solutionEps.2.1 hp
      (S.solution.2.2.2.1.differentiableOn (by norm_num) p (hcommon hp))
    dsimp only [dl,dlD,logarithmicGammaDifference,g,gD]
    rw [H]
  have hr := (hdB.1 p (hcommon hp)).1
  have hMC : M ≤ C := by dsimp [C]; linarith only [hK]
  have hKC : K ≤ C := by dsimp [C]; linarith only [hM]
  have hNC : N ≤ C := hNK.trans hKC
  have h1C : 1 ≤ C := by dsimp [C]; linarith only [hM,hK]
  refine ⟨(hFinal p hpT).1.trans ?_,?_,?_,?_,?_⟩
  · dsimp only [WE,β]
    gcongr
  · rw [hlg]
    refine (hFinal p hpT).2.1.trans ?_
    dsimp only [WL,γ]
    have H := mul_le_mul_of_nonneg_right h1C he0
    rw [one_mul] at H
    exact mul_le_mul_of_nonneg_right H (Real.rpow_nonneg (abs_nonneg _) _)
  · exact (hFinal p hpT).2.2.trans (by dsimp only [WV]; rw [ha_eq]; gcongr)
  · have H := hRp.2.1
    rw [← ha_eq] at H
    have HK := mul_le_mul_of_nonneg_right (show (N/8)/(1-a) ≤ C from
      ((div_le_div_iff_of_pos_right (sub_pos.mpr ha)).2 (by linarith only [hN])).trans
        (hNK'.trans hKC)) (show 0 ≤ eps*S.radius p*|p.1| by positivity)
    exact H.trans (by convert HK using 1 <;> ring)
  · have H := hRp.2.2.1
    rw [← ha_eq] at H
    have HK := mul_le_mul_of_nonneg_right (hNK'.trans hKC)
      (show 0 ≤ eps*(S.radius p)^2*|p.1| by positivity)
    exact H.trans (by convert HK using 1 <;> ring)


/-- Graph node RR-63-DC2-I2 (RR-63D-C2 §§2.3–2.6):
on the prescribed source family, the I2-prime energy and all I3 and I4
pointwise estimates follow at the exact absorption threshold. The full
RR-63-C conclusion is supplied by the closed difference bootstrap. -/
theorem rr63Dc2I2_sourceContract {n : ℕ} {L theta : ℝ}
    (hn : 4 ≤ n) (hL : L < 0) (ht : theta ∈ Ioc (0:ℝ) (1/(40*(n:ℝ)))) :
    ∃ uRR > 0, ∃ epsRR > 0, ∀ c : ℝ,
      c^2 = (2*(n:ℝ)-1)/(2*(n:ℝ)) →
      ∀ (S : ∀ uIn, uIn ∈ Ico (-uRR) (0:ℝ) →
        ∀ eps, eps ∈ Ioo (0:ℝ) (min epsRR (eps1 uIn)) →
          NonCollapsingSolutionData (uEps eps) (vCurveEps c L eps (uEps eps)) eps L),
      (∀ uIn (hu : uIn ∈ Ico (-uRR) (0:ℝ)),
        ∀ eps (he : eps ∈ Ioo (0:ℝ) (min epsRR (eps1 uIn))),
        let T := S uIn hu eps he
        T.domain = regionK (c^2) (curveCoeffEps c L 0/4) uIn ∧
        T.domainEps = regionIEps uIn (uEps eps) c L eps ∧
        HasCenterData T.domain (phiCenterLog c) T.OmegaSq T.radius T.phi ∧
        HasCenterData T.domainEps (phiCenterLog ((1-eps)*c)) T.OmegaEpsSq T.radiusEps T.phiEps) →
      ∃ C > 0, ∃ C2 > 0,
        ∀ uIn (hu : uIn ∈ Ico (-uRR) (0:ℝ)), |uIn|^(2-c^2*(c^2+1)) ≤ 1/(2*C2) →
        ∀ eps (he : eps ∈ Ioo (0:ℝ) (min epsRR (eps1 uIn))),
        let T := S uIn hu eps he
        let D := T.domainEps
        let f := scalarDifference T.phi T.phiEps eps
        let Z := fun q : ℝ × ℝ => |q.1|^(c^2-1/2+theta)*|q.2|^(-c^2-1/2-theta)
        ∀ p ∈ D,
          deltaEnergy D f (uEps eps) p ≤ C*theta⁻¹^2*eps^2*(T.radius p)^5*(Z p)^2 ∧
          |f p| ≤ C*eps*theta⁻¹*min ((T.radius p)^3*Z p) ((T.radius p)^2*Z p*|p.2|) ∧
          |partialV D f p| ≤ C*eps*theta⁻¹*(T.radius p)^2*Z p ∧
          |partialU D f p| ≤ C*eps*theta⁻¹*(T.radius p)^2*Z p ∧
          |partialU D (partialV D f) p| ≤ C*eps*theta⁻¹*T.radius p*Z p := by
  obtain ⟨B,hB,uRR,huRR,epsRR,heRR,HB⟩ := rr63C_sourceContract hn hL ht
  refine ⟨uRR,huRR,epsRR,heRR,?_⟩
  intro c hc S hData
  apply rr63Dc2I2_of_fullC hn hL hc ht huRR S hData
  refine ⟨B,hB,?_⟩
  intro uIn hu eps he
  obtain ⟨hB,hE,hBc,hEc⟩ := hData uIn hu eps he
  exact HB c hc uIn hu eps he (S uIn hu eps he) hB hE hBc hEc

end CriticalCollapse.RrChainB
