module

public import CriticalCollapse.Proofs.RrChainB.GammaBackground
public import CriticalCollapse.Proofs.RiEps.Gamma
public import CriticalCollapse.Proofs.RrChainB.MixedRadiusIntegration
public import CriticalCollapse.Proofs.Prio7.NormalizedBackground
public import CriticalCollapse.Proofs.RrChainB.ShiftedEnergyWeight
public import CriticalCollapse.Proofs.RrChainB.I2Threshold
public import CriticalCollapse.Proofs.RrChainA.RegionGeometry
public import CriticalCollapse.Proofs.RrChainB.AdmissibleRange
public import CriticalCollapse.Proofs.RrChainB.SourceRadiusMixed
public import CriticalCollapse.Proofs.RrChainB.ShiftedSourceEnergy
public import CriticalCollapse.Proofs.RrChainB.CentreFullRange
public import CriticalCollapse.Proofs.RrChainB.FirstJetsTriangle

@[expose] public section
namespace CriticalCollapse.RrChainB
open Set MeasureTheory DoubleNull RiEps NCData GammaCe Elem Ri211

/-- Graph node RR-63-DB, first D2r (RR-63D-64C1 section 1.5):
the zeroth gamma difference needs only the logarithmic remainder,
background log size and the source epsilon-log width. No first scalar
or logarithmic jet estimate is used. The coefficient precedes all points. -/
theorem rr63Db_gammaZeroFromLog (BG BL BC W : ℝ)
    (hBG : 0 ≤ BG) (hBL : 0 ≤ BL) (hBC : 0 ≤ BC) :
    ∃ C > 0, ∀ g ge theta eps X s : ℝ,
      0 < g → 0 < ge → theta ∈ Ioc (0 : ℝ) 1 → eps ∈ Icc (0 : ℝ) 1 →
      1 ≤ X → eps*Real.log X ≤ W →
      |g| ≤ BG*X^s → |Real.log (g/2)| ≤ BL*(1+Real.log X) →
      |Real.log ge-(eps*(2-eps)*Real.log 2+(1-eps)^2*Real.log g)| ≤ BC*eps →
      |ge-g| ≤ C*eps*theta⁻¹*X^(s+theta) := by
  let A := BC+2*BL
  let M := A*(1+W)
  let C := 1+BG*Real.exp M*A
  have hA : 0 ≤ A := by dsimp [A]; positivity
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  intro g ge theta eps X s hg hge ht he hX hwidth hgamma hlog hell
  have he0 : 0 ≤ eps := he.1
  have ht0 : 0 < theta := ht.1
  have hti : 0 ≤ theta⁻¹ := (inv_pos.mpr ht0).le
  have hx : 0 < X := zero_lt_one.trans_le hX
  have hlX : 0 ≤ Real.log X := Real.log_nonneg hX
  have hscale : |eps*(2-eps)| ≤ 2*eps := by
    rw [abs_of_nonneg (mul_nonneg he.1 (by linarith only [he.2]))]
    nlinarith only [sq_nonneg eps]
  have hXi : |Real.log ge-Real.log g| ≤ A*eps*(1+Real.log X) := by
    rw [(gamma_log_conversion (eps := eps) hg hge).1]
    calc
      _ ≤ |Real.log ge-(eps*(2-eps)*Real.log 2+(1-eps)^2*Real.log g)|+
          |eps*(2-eps)*Real.log (g/2)| := abs_sub _ _
      _ ≤ BC*eps+(2*eps)*(BL*(1+Real.log X)) := by rw [abs_mul]; gcongr
      _ ≤ _ := by dsimp [A]; nlinarith only [mul_nonneg (mul_nonneg hBC he.1) hlX]
  have hM : |Real.log ge-Real.log g| ≤ M := hXi.trans (by
    dsimp [M]
    have H : eps*(1+Real.log X) ≤ 1+W := by nlinarith only [he.2,hwidth]
    nlinarith only [mul_le_mul_of_nonneg_left H hA])
  have hExp : |Real.exp (Real.log ge-Real.log g)-1| ≤
      Real.exp M*A*eps*theta⁻¹*X^theta := by
    calc
      _ ≤ Real.exp M*|Real.log ge-Real.log g| := exp_sub_one_le_of_abs_le hM
      _ ≤ Real.exp M*(A*eps*(1+Real.log X)) := by gcongr
      _ ≤ Real.exp M*(A*eps*(theta⁻¹*X^theta)) := by
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (one_add_log_le_rpow hX ht.1 ht.2)
            (mul_nonneg hA he0)) (Real.exp_pos M).le
      _ = _ := by ring
  have hcoef : BG*Real.exp M*A ≤ C := by dsimp [C]; linarith
  rw [(gamma_log_conversion (eps := eps) hg hge).2,abs_mul]
  calc
    _ ≤ (BG*X^s)*(Real.exp M*A*eps*theta⁻¹*X^theta) := by gcongr
    _ = (BG*Real.exp M*A)*eps*theta⁻¹*X^(s+theta) := by rw [Real.rpow_add hx]; ring
    _ ≤ _ := by gcongr

/-- Graph node RR-63-DB, first D2r (RR-63D-64C1 section 1.5):
a division-free product majorant for the radius wave difference. It also
holds at zero radius. The two smallness products are precisely the
background similarity weight and r times the incoming coordinate size. -/
theorem rr63Db_radiusWaveMajorant {r re rv rve g ge U S P eps t BG BC CG : ℝ}
    (hr : 0 ≤ r) (_hU : 0 ≤ U) (hS : 0 ≤ S) (hP : 0 ≤ P)
    (hSP : S ≤ P) (he : 0 ≤ eps) (ht : 1 ≤ t)
    (hBG : 0 ≤ BG) (hBC : 0 ≤ BC) (hCG : 0 ≤ CG)
    (hre : |re| ≤ 3*r) (hrv : |rv| ≤ 1) (hrve : |rve| ≤ 1)
    (hg : |g| ≤ BG*S) (hdg : |ge-g| ≤ CG*eps*t*P)
    (hdrv : |rve-rv| ≤ BC*eps*r^2*P)
    (hdr : |re-r| ≤ BC*eps*r^2*U)
    (hsmall : r^2*S ≤ 1) (hrU : r*U ≤ 1) :
    |ge*rve*re-g*rv*r| ≤ (3*CG+4*BG*BC)*eps*t*r*P := by
  have ht0 : 0 ≤ t := zero_le_one.trans ht
  have h1 : |(ge-g)*rve*re| ≤ 3*CG*eps*t*r*P := by
    rw [abs_mul,abs_mul]
    calc
      _ ≤ (CG*eps*t*P)*1*(3*r) := by gcongr
      _ = _ := by ring
  have h2 : |g*(rve-rv)*re| ≤ 3*BG*BC*eps*t*r*P := by
    rw [abs_mul,abs_mul]
    calc
      _ ≤ (BG*S)*(BC*eps*r^2*P)*(3*r) := by gcongr
      _ = (3*BG*BC*eps*r*P)*(r^2*S) := by ring
      _ ≤ (3*BG*BC*eps*r*P)*1 := by gcongr
      _ ≤ (3*BG*BC*eps*r*P)*t := by gcongr
      _ = _ := by ring
  have h3 : |g*rv*(re-r)| ≤ BG*BC*eps*t*r*P := by
    rw [abs_mul,abs_mul]
    calc
      _ ≤ (BG*S)*1*(BC*eps*r^2*U) := by gcongr
      _ = (BG*BC*eps*r*S)*(r*U) := by ring
      _ ≤ (BG*BC*eps*r*S)*1 := by gcongr
      _ ≤ (BG*BC*eps*r*P)*t := by gcongr
      _ = _ := by ring
  have hid : ge*rve*re-g*rv*r = (ge-g)*rve*re+g*(rve-rv)*re+g*rv*(re-r) := by ring
  rw [hid]
  exact ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans
    (by linarith only [h1,h2,h3])


/-- Graph node RR-63-DB, I1 (RR-63D-64C1 section 1.7a):
integrating the outgoing first radius difference from the regular centre
improves the radius difference to cubic order. All endpoints use the
frozen within-domain derivative on the actual null segment. -/
theorem rr63Db_radiusCubicFromFirst {D : Set (ℝ × ℝ)}
    {dr r P : ℝ × ℝ → ℝ} {K : ℝ} {p : ℝ × ℝ}
    (hD : UniqueDiffOn ℝ D) (hdr : ContDiffOn ℝ 2 dr D)
    (huv : p.1 ≤ p.2) (hK : 0 ≤ K) (_hr : 0 ≤ r p) (hP : 0 ≤ P p)
    (hgap : p.2-p.1 ≤ 4*r p)
    (hseg : ∀ t ∈ Icc p.1 p.2, (p.1,t) ∈ D)
    (hz : dr (p.1,p.1) = 0)
    (hmono : ∀ t ∈ Icc p.1 p.2,
      0 ≤ r (p.1,t) ∧ r (p.1,t) ≤ r p ∧
      0 ≤ P (p.1,t) ∧ P (p.1,t) ≤ P p)
    (hfirst : ∀ t ∈ Icc p.1 p.2,
      |partialV D dr (p.1,t)| ≤ K*(r (p.1,t))^2*P (p.1,t)) :
    |dr p| ≤ 4*K*(r p)^3*P p := by
  have hcont := ((contDiffOn_partialV (n := 1) hdr hD).continuousOn.comp
    (by fun_prop) hseg).abs
  have hFTC := Energy2.integral_partialV_segment hD (hdr.of_le (by norm_num))
    (a := p.1) (b := p.2) (u := p.1) (by simpa only [uIcc_of_le huv] using hseg)
  rw [hz,sub_zero] at hFTC
  have H := intervalIntegral.integral_mono_on huv
    (hcont.intervalIntegrable_of_Icc (μ := volume) huv)
    (intervalIntegrable_const (c := K*(r p)^2*P p))
    (fun t ht => (hfirst t ht).trans (by
      have hrpow := pow_le_pow_left₀ (hmono t ht).1 (hmono t ht).2.1 2
      exact mul_le_mul (mul_le_mul_of_nonneg_left hrpow hK) (hmono t ht).2.2.2
        (hmono t ht).2.2.1 (by positivity)))
  rw [intervalIntegral.integral_const] at H
  simp only [smul_eq_mul] at H
  calc
    _ = |∫ t in p.1..p.2, partialV D dr (p.1,t)| := by rw [hFTC]
    _ ≤ ∫ t in p.1..p.2, |partialV D dr (p.1,t)| := intervalIntegral.abs_integral_le_integral_abs huv
    _ ≤ (p.2-p.1)*(K*(r p)^2*P p) := H
    _ ≤ (4*r p)*(K*(r p)^2*P p) := mul_le_mul_of_nonneg_right hgap (by positivity)
    _ = _ := by ring

/-- Graph node RR-63-DB, I1 (RR-63D-64C1 section 1.7a):
the three products in the scalar forcing use only cubic radius difference
and quadratic first radius differences. No second outgoing radius jet,
first scalar difference jet or differentiated log-gamma bound occurs. -/
theorem rr63Db_improvedForcingMajorant {r P H E B K dr dru drv fu fv fuv : ℝ}
    (hr : 0 < r) (hP : 0 ≤ P) (_hH : 0 ≤ H) (hE : 0 ≤ E)
    (_hB : 0 ≤ B) (hK : 0 ≤ K)
    (hdr : |dr| ≤ 16*K*E*r^3*P)
    (hdru : |dru| ≤ 4*K*E*r^2*P)
    (hdrv : |drv| ≤ 4*K*E*r^2*P)
    (hfu : |fu| ≤ B*H) (hfv : |fv| ≤ B*H) (hfuv : |fuv| ≤ B/r*H) :
    |-(2*dr*fuv+dru*fv+drv*fu)| ≤ 40*B*K*E*r^2*P*H := by
  have h1 : |2*dr*fuv| ≤ 32*B*K*E*r^2*P*H := by
    rw [abs_mul,abs_mul]
    norm_num only [show |(2 : ℝ)| = 2 by norm_num]
    calc
      _ ≤ 2*(16*K*E*r^3*P)*(B/r*H) := by gcongr
      _ = _ := by field_simp; ring
  have h2 : |dru*fv| ≤ 4*B*K*E*r^2*P*H := by
    rw [abs_mul]
    calc
      _ ≤ (4*K*E*r^2*P)*(B*H) := by gcongr
      _ = _ := by ring
  have h3 : |drv*fu| ≤ 4*B*K*E*r^2*P*H := by
    rw [abs_mul]
    calc
      _ ≤ (4*K*E*r^2*P)*(B*H) := by gcongr
      _ = _ := by ring
  rw [abs_neg]
  exact ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans
    (by linarith only [h1,h2,h3])


/-- Graph node RR-63-DB, first D2r (RR-63D-64C1 section 1.5):
on the prescribed source domain the mixed radius difference follows from
the three displayed zeroth-log/first-radius analytic bounds from C.
Every background, gamma and radius-wave supplier is proved internally.
This is an analytic component; the full-C interface is exported separately. -/
theorem rr63Db_sourceMixedFromCBounds {n : ℕ} {L : ℝ}
    (hn : 4 ≤ n) (hL : L < 0) (BC theta : ℝ) (hBC : 0 ≤ BC)
    (ht : theta ∈ Ioc (0 : ℝ) (1/(40*(n : ℝ)))) :
    ∃ K > 0, ∃ U > 0, ∃ eB > 0, ∀ c uIn eps : ℝ,
      c^2 = (2*(n : ℝ)-1)/(2*(n : ℝ)) →
      uIn ∈ Ico (-U) 0 → eps ∈ Ioo 0 (min eB (eps1 uIn)) →
      ∀ S : NonCollapsingSolutionData (uEps eps) (vCurveEps c L eps (uEps eps)) eps L,
      S.domain = regionK (c^2) (curveCoeffEps c L 0/4) uIn →
      S.domainEps = regionIEps uIn (uEps eps) c L eps →
      HasCenterData S.domain (phiCenterLog c) S.OmegaSq S.radius S.phi →
      HasCenterData S.domainEps (phiCenterLog ((1-eps)*c)) S.OmegaEpsSq S.radiusEps S.phiEps →
      let D := S.domainEps
      let g := fun q => S.OmegaSq q/partialV S.domain S.radius q
      let ge := fun q => S.OmegaEpsSq q/partialV D S.radiusEps q
      let dr := radiusDifference S.radius S.radiusEps
      (∀ p ∈ D,
        |logarithmicGammaDifference g ge eps p| ≤ BC*eps ∧
        |partialV D dr p| ≤ BC*eps*(S.radius p)^2*|p.1/p.2|^(c^2+theta) ∧
        |dr p| ≤ BC*eps*(S.radius p)^2*|p.1|) →
      ∀ p ∈ D,
        |partialU D (partialV D dr) p| ≤ K*eps*theta⁻¹*S.radius p*|p.1/p.2|^(c^2+theta) := by
  have ht0 : 0 < theta := ht.1
  obtain ⟨B,hB,UG,hUG,hUG1,HG⟩ := rr63E_backgroundGammaBounds hn hL
  obtain ⟨C0,hC0,BR,hBR,UB,hUB,hUB1,HB⟩ := Ria279.rr63aU_estimates7 hn hL
  obtain ⟨UR,hUR,hUR1,HR⟩ := rr63Dc2I2_backgroundRadiusUpper hn hL
  obtain ⟨CS,hCS,HS⟩ := rr63Dc2I2_shiftedSmallWeight hn hL
  obtain ⟨eW,heW,heW16,HW⟩ := RrChainA.rrP_regionWidths hn hL
  have hB0 : 0 ≤ B := zero_le_one.trans hB
  obtain ⟨CG,hCG,HCG⟩ := rr63Db_gammaZeroFromLog B B BC (4*Real.log 2) hB0 hB0 hBC
  let d := (2*(n : ℝ)-1)/(2*(n : ℝ))
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith only [hnR]
  have hd0 : 0 ≤ d := div_nonneg (by linarith only [hnR]) (by positivity)
  have hdprod : d*(2*(n : ℝ)) = 2*(n : ℝ)-1 := by dsimp [d]; field_simp
  have htn := (le_div_iff₀ (show 0 < 40*(n : ℝ) by positivity)).mp ht.2
  have htop : d+theta < 1 := by
    apply (mul_lt_mul_iff_right₀ (show 0 < 2*(n : ℝ) by positivity)).mp
    nlinarith only [hdprod,htn]
  have htau : 0 < 2-(d+theta)*(d+theta+1) := by
    nlinarith only [mul_pos (sub_pos.mpr htop) (show 0 < d+theta+2 by positivity),ht.1]
  obtain ⟨UA,hUA,HA⟩ := LocRi191.improveA3_small_rpow
    (4*(BC+1)*CS) (2-(d+theta)*(d+theta+1)) (by positivity) htau
  obtain ⟨UD,hUD,HD⟩ := LocRi191.improveA3_small_rpow BC 2 hBC (by norm_num)
  let U := min UG (min UB (min UR (min UA UD)))
  let eB := min eW (1/(16*(1+|Real.log (|L|)/Real.log 4|)))
  let K := 1+(|L|/2)*(3*CG+4*B*BC)
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨K,hK,U,lt_min hUG (lt_min hUB (lt_min hUR (lt_min hUA hUD))),eB,
    lt_min heW (by positivity),?_⟩
  intro c uIn eps hc hu he S hdomB hdomE hdB hdE D g ge dr HC p hp
  have hcut : |uIn| ≤ U := by rw [abs_of_neg hu.2]; linarith only [hu.1]
  have huG : |uIn| ≤ UG := hcut.trans (min_le_left _ _)
  have huB : |uIn| ≤ UB := hcut.trans ((min_le_right _ _).trans (min_le_left _ _))
  have huR : |uIn| ≤ UR := hcut.trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _)))
  have huA : |uIn| ≤ UA := hcut.trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have huD : |uIn| ≤ UD := hcut.trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
  have hu1 : -1 ≤ uIn := by linarith only [neg_abs_le uIn,huG,hUG1]
  have heW' : eps ≤ eW := (he.2.trans_le (min_le_left _ _)).le.trans (min_le_left _ _)
  have he16 : eps ≤ 1/16 := heW'.trans heW16
  have he1 : eps ≤ 1 := he16.trans (by norm_num)
  have he0 : 0 ≤ eps := he.1.le
  have hecut : eps ≤ 1/(16*(1+|Real.log (|L|)/Real.log 4|)) :=
    (he.2.trans_le (min_le_left _ _)).le.trans (min_le_right _ _)
  obtain ⟨hc0,hc1⟩ := RrChainA.rrP_sourceParameterBounds hn hc
  have hce : cEps c eps ≠ 0 := sq_pos_iff.mp (by
    linarith only [(Rrx294.rrP_parameterShifts hc0 hc1 he0 he16).2.2.2.1])
  have hcommon : D ⊆ S.domain := by
    change S.domainEps ⊆ S.domain
    rw [hdomB,hdomE]
    exact RrChainA.rrP_enlargedRegionInclusion hL hc0 hc1 he.1 he16 hu1 hecut
  have hsB := S.solution
  have hdBj := hdB
  rw [hdomB] at hsB hdBj
  have hs2 : IsDoubleNullSolution 2 L
      (regionK (c^2) (curveCoeffEps c L 0/4) uIn) S.OmegaSq S.radius S.phi :=
    ⟨le_rfl,hsB.2.1,hsB.2.2.1.of_le (by norm_num),hsB.2.2.2.1.of_le (by norm_num),
      hsB.2.2.2.2.1.of_le (by norm_num),hsB.2.2.2.2.2⟩
  have HBG := HB c (curveCoeffEps c L 0/4) uIn (rr63Dc2I2_backgroundParameter hn hc)
    hu.2 huB S.OmegaSq S.radius S.phi hs2 hdBj
  obtain ⟨_hg,hgpos,Hgamma⟩ := HG c uIn hc hu.2 huG S.OmegaSq S.radius S.phi hsB hdBj
  rw [← hdomB] at hgpos Hgamma
  have hpB := hcommon hp
  have hpBK : p ∈ regionK (c^2) (curveCoeffEps c L 0/4) uIn := hdomB ▸ hpB
  have hpR : p ∈ regionIEps uIn (uEps eps) c L eps := hdomE ▸ hp
  obtain ⟨huP,hvP,_,_,hUone,_,_,hwidth⟩ := HW c eps uIn hc he.1 heW' hu1 p hpR
  have hV : 0 < |p.2| := abs_pos.mpr hvP.ne
  have hX : 1 ≤ |p.1/p.2| := by
    rw [abs_div,le_div_iff₀ hV,one_mul,abs_of_neg huP,abs_of_neg hvP]
    linarith only [hpR.2.2.1]
  have hti : 1 ≤ theta⁻¹ := (one_le_inv₀ ht.1).mpr
    (ht.2.trans ((div_le_one (by positivity)).mpr (by linarith only [hnR])))
  have hr0 : 0 ≤ S.radius p := (hdB.1 p hpB).1
  have hrU : S.radius p ≤ |p.1| := (HR c uIn hc hu.2 huR S.OmegaSq S.radius S.phi hs2 hdBj p hpBK).2
  have hUU : |p.1| ≤ |uIn| := by rw [abs_of_neg huP,abs_of_neg hu.2]; linarith only [hpR.1]
  have hSmallWeight := HS c eps uIn (c^2+theta) hc (by linarith only [ht.1])
    (by simpa only [hc] using htop.le) he.1 he16 hu1 p hpR (S.radius p) hr0 hrU
  have hSmall := HA |uIn| ⟨abs_nonneg _,huA⟩
  dsimp only [d] at hSmall
  rw [← hc] at hSmall
  have hSmallR : (BC+1)*(S.radius p)^2*|p.1/p.2|^(c^2+theta) ≤ 1/4 := by
    have H := mul_le_mul_of_nonneg_left hSmallWeight (show 0 ≤ 4*(BC+1) by positivity)
    nlinarith only [H,hSmall]
  have hSS : (S.radius p)^2*|p.1/p.2|^(c^2) ≤ 1 := by
    have hP : |p.1/p.2|^(c^2) ≤ |p.1/p.2|^(c^2+theta) :=
      Real.rpow_le_rpow_of_exponent_le hX (by linarith only [ht.1])
    have H := mul_le_mul_of_nonneg_left hP (sq_nonneg (S.radius p))
    have HBC := mul_nonneg hBC (show 0 ≤ (S.radius p)^2*|p.1/p.2|^(c^2+theta) by positivity)
    nlinarith only [H,HBC,hSmallR]
  have hru : S.radius p*|p.1| ≤ 1 := by
    nlinarith only [mul_le_mul_of_nonneg_right hrU (abs_nonneg p.1),sq_nonneg (|p.1|-1),
      mul_le_mul_of_nonneg_left hUone (abs_nonneg p.1),hUone]
  have hruBC : BC*S.radius p*|p.1| ≤ 1 := by
    have H := HD |uIn| ⟨abs_nonneg _,huD⟩
    have Hsq := pow_le_pow_left₀ (abs_nonneg p.1) hUU 2
    have Hr := mul_le_mul_of_nonneg_right hrU (abs_nonneg p.1)
    have H1 := mul_le_mul_of_nonneg_left Hsq hBC
    have H2 := mul_le_mul_of_nonneg_left Hr hBC
    norm_num only [Real.rpow_two] at H
    nlinarith only [H,H1,H2]
  have hdrv := (HC p hp).2.1
  have hdr := (HC p hp).2.2
  have hrv := ((HBG.2.2.1.1 p hpBK).1).1
  have hrvHi := ((HBG.2.2.1.1 p hpBK).1).2.1
  rw [← hdomB] at hrv hrvHi
  have hdv : partialV D dr p = partialV D S.radiusEps p-partialV S.domain S.radius p := by
    change partialV S.domainEps (fun q => S.radiusEps q-S.radius q) p = _
    rw [partialV_sub (S.solutionEps.2.1 p hp)
      (S.solutionEps.2.2.2.1.differentiableOn (by norm_num) p hp)
      ((S.solution.2.2.2.1.differentiableOn (by norm_num) p hpB).mono hcommon),
      Model2.partialV_subset hcommon S.solutionEps.2.1 hp
        (S.solution.2.2.2.1.differentiableOn (by norm_num) p hpB)]
  rw [hdv] at hdrv
  have hdrvSmall : |partialV D S.radiusEps p-partialV S.domain S.radius p| ≤ 1/4 := by
    apply hdrv.trans
    calc
      BC*eps*(S.radius p)^2*|p.1/p.2|^(c^2+theta) ≤
          BC*1*(S.radius p)^2*|p.1/p.2|^(c^2+theta) := by gcongr
      _ ≤ (BC+1)*(S.radius p)^2*|p.1/p.2|^(c^2+theta) := by gcongr; linarith
      _ ≤ _ := hSmallR
  have hRE := rr63Dc2I2_epsilonRadiusLower hL.le
    (div_pos (RrChainA.rrP_curveCoefficient_pos hL) (by norm_num)) hce (uEps_neg he.1)
    S hdomB hdomE rfl hdB hdE p hp
  have hrve : |partialV D S.radiusEps p| ≤ 1 := abs_le.mpr
    ⟨by linarith only [hRE.1],by linarith only [hrvHi,(abs_le.mp hdrvSmall).2]⟩
  have hrvAbs : |partialV S.domain S.radius p| ≤ 1 := abs_le.mpr
    ⟨by linarith only [hrv],by linarith only [hrvHi]⟩
  have hre : |S.radiusEps p| ≤ 3*S.radius p := by
    have H := (le_abs_self (dr p)).trans hdr
    have Hsmall := mul_le_mul_of_nonneg_right hruBC hr0
    have He := mul_le_mul_of_nonneg_left he1 (show 0 ≤ BC*(S.radius p)^2*|p.1| by positivity)
    have hrE0 := (hdE.1 p hp).1
    rw [abs_of_nonneg hrE0]
    dsimp only [dr,radiusDifference] at H
    nlinarith only [H,Hsmall,He,hr0]
  have hge : 0 < ge p := div_pos (S.solutionEps.2.2.2.2.2.1 p hp)
    (by linarith only [hRE.1])
  have hgamma := Hgamma p hpB
  have hwidth' : eps*Real.log |p.1/p.2| ≤ 4*Real.log 2 := by simpa only [abs_div] using hwidth
  have hdiff := HCG (g p) (ge p) theta eps |p.1/p.2| (c^2) (hgpos p hpB) hge
    ⟨ht.1,(one_le_inv₀ ht.1).mp hti⟩ ⟨he0,he1⟩ hX hwidth'
    hgamma.1 hgamma.2.1 (HC p hp).1
  have hProduct := rr63Db_radiusWaveMajorant hr0 (abs_nonneg p.1)
    (Real.rpow_nonneg (abs_nonneg _) (c^2)) (Real.rpow_nonneg (abs_nonneg _) (c^2+theta))
    (Real.rpow_le_rpow_of_exponent_le hX (by linarith only [ht.1])) he0 hti hB0 hBC hCG.le
    hre hrvAbs hrve hgamma.1 hdiff hdrv hdr hSS hru
  have hWave : partialU D (partialV D dr) p = (L/2)*(S.OmegaEpsSq p*S.radiusEps p-S.OmegaSq p*S.radius p) := by
    have hsD := Model2.isDoubleNullSolution_mono S.solution hcommon S.solutionEps.2.1
    have H : EqOn (partialV D dr) (fun q => partialV D S.radiusEps q-partialV D S.radius q) D := by
      intro q hq
      exact partialV_sub (S.solutionEps.2.1 q hq)
        (S.solutionEps.2.2.2.1.differentiableOn (by norm_num) q hq)
        (hsD.2.2.2.1.differentiableOn (by norm_num) q hq)
    rw [partialU_congr H hp,partialU_sub (S.solutionEps.2.1 p hp)
      (differentiableWithinAt_partialV (S.solutionEps.2.2.2.1.of_le (by norm_num)) S.solutionEps.2.1 hp)
      (differentiableWithinAt_partialV (hsD.2.2.2.1.of_le (by norm_num)) S.solutionEps.2.1 hp)]
    linarith only [(S.solutionEps.2.2.2.2.2.2 p hp).2.1,(hsD.2.2.2.2.2.2 p hp).2.1]
  have hrv0 : partialV S.domain S.radius p ≠ 0 := ne_of_gt (by linarith only [hrv])
  have hrve0 : partialV D S.radiusEps p ≠ 0 := ne_of_gt (by linarith only [hRE.1])
  have hO : S.OmegaSq p = g p*partialV S.domain S.radius p := by
    dsimp [g]; field_simp [hrv0]
  have hOE : S.OmegaEpsSq p = ge p*partialV D S.radiusEps p := by
    dsimp [ge]; field_simp [hrve0]
  rw [hWave,hO,hOE,abs_mul,abs_div,abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  calc
    _ ≤ (|L|/2)*((3*CG+4*B*BC)*eps*theta⁻¹*S.radius p*|p.1/p.2|^(c^2+theta)) :=
      mul_le_mul_of_nonneg_left hProduct (by positivity)
    _ ≤ K*eps*theta⁻¹*S.radius p*|p.1/p.2|^(c^2+theta) := by
      have ht0 : 0 ≤ theta⁻¹ := (inv_pos.mpr ht.1).le
      dsimp only [K]
      nlinarith only [show 0 ≤ eps*theta⁻¹*S.radius p*|p.1/p.2|^(c^2+theta) by positivity]


/-- Graph node RR-63-DB, first D2r (RR-63D-64C1 section 1.5):
the complete original-range RR-63-C conclusion implies the mixed radius
estimate. No DB estimate, log derivative, epsilon-radius comparison or
source forcing is assumed. The original full C premise is restricted
only inside the proof. Source-family realization and C remain obligations. -/
theorem rr63Db_mixed_of_fullC {n : ℕ} {Lambda c theta uRR epsRR : ℝ}
    (hn : 4 ≤ n) (hLambda : Lambda < 0)
    (hc : c^2 = (2*(n : ℝ)-1)/(2*(n : ℝ)))
    (ht : theta ∈ Ioc (0 : ℝ) (1/(40*(n : ℝ)))) (huRR : 0 < uRR)
    (S : ∀ uIn, uIn ∈ Ico (-uRR) (0 : ℝ) →
      ∀ eps, eps ∈ Ioo (0 : ℝ) (min epsRR (eps1 uIn)) →
        NonCollapsingSolutionData (uEps eps) (vCurveEps c Lambda eps (uEps eps)) eps Lambda)
    (hData : ∀ uIn (hu : uIn ∈ Ico (-uRR) (0 : ℝ)),
      ∀ eps (he : eps ∈ Ioo (0 : ℝ) (min epsRR (eps1 uIn))),
      let T := S uIn hu eps he
      T.domain = regionK (c^2) (curveCoeffEps c Lambda 0/4) uIn ∧
      T.domainEps = regionIEps uIn (uEps eps) c Lambda eps ∧
      HasCenterData T.domain (phiCenterLog c) T.OmegaSq T.radius T.phi ∧
      HasCenterData T.domainEps (phiCenterLog ((1-eps)*c)) T.OmegaEpsSq T.radiusEps T.phiEps)
    (hRR63C : ∃ B > 0,
      ∀ uIn (hu : uIn ∈ Ico (-uRR) (0 : ℝ)),
      ∀ eps (he : eps ∈ Ioo (0 : ℝ) (min epsRR (eps1 uIn))),
      let T := S uIn hu eps he
      let D := T.domainEps
      let g := fun q => T.OmegaSq q/partialV T.domain T.radius q
      let ge := fun q => T.OmegaEpsSq q/partialV D T.radiusEps q
      let f := scalarDifference T.phi T.phiEps eps
      let dr := radiusDifference T.radius T.radiusEps
      let dl := logarithmicGammaDifference g ge eps
      let alpha := c^2*(c^2+1)
      ∀ p ∈ D,
        deltaEnergy D f (uEps eps) p ≤
          B*eps^2*T.radius p*|p.1|^(2-alpha+alpha*(1-c^2)/c^2-4*theta) ∧
        |dl p| ≤ B*eps*|p.1|^(2-alpha-4*theta) ∧
        |partialV D dr p| ≤ B*eps*(T.radius p)^2*|p.1/p.2|^(c^2+theta) ∧
        |partialU D dr p| ≤ B*eps*T.radius p*|p.1| ∧
        |dr p| ≤ B*eps*(T.radius p)^2*|p.1|) :
    ∃ K > 0, ∃ U > 0, U ≤ uRR ∧
      ∀ uIn (hu : uIn ∈ Ico (-uRR) (0 : ℝ)), uIn ∈ Ico (-U) 0 →
      ∀ eps (he : eps ∈ Ioo (0 : ℝ) (min epsRR (eps1 uIn))),
      let T := S uIn hu eps he
      let D := T.domainEps
      ∀ p ∈ D,
        |partialU D (partialV D (radiusDifference T.radius T.radiusEps)) p| ≤
          K*eps*theta⁻¹*T.radius p*|p.1/p.2|^(c^2+theta) := by
  obtain ⟨BC,hBC,HC⟩ := hRR63C
  obtain ⟨K,hK,UM,hUM,eM,heM,HM⟩ := rr63Db_sourceMixedFromCBounds hn hLambda BC theta hBC.le ht
  obtain ⟨UA,hUA,hUA1,HA⟩ := rr_admissibleRange heM
  let U := min uRR (min UM UA)
  refine ⟨K,hK,U,lt_min huRR (lt_min hUM hUA),min_le_left _ _,?_⟩
  intro uIn hu huU eps he T D p hp
  have huM : uIn ∈ Ico (-UM) 0 :=
    ⟨by have H : U ≤ UM := (min_le_right _ _).trans (min_le_left _ _)
        linarith only [huU.1,H],huU.2⟩
  have huA : uIn ∈ Ico (-UA) 0 :=
    ⟨by have H : U ≤ UA := (min_le_right _ _).trans (min_le_right _ _)
        linarith only [huU.1,H],huU.2⟩
  have he1 := he.2.trans_le (min_le_right _ _)
  have heM' : eps ∈ Ioo 0 (min eM (eps1 uIn)) :=
    ⟨he.1,lt_min (HA uIn eps huA he.1 he1) he1⟩
  obtain ⟨hdomB,hdomE,hdB,hdE⟩ := hData uIn hu eps he
  apply HM c uIn eps hc huM heM' T hdomB hdomE hdB hdE
  · intro q hq
    have H := HC uIn hu eps he q hq
    have hqR : q ∈ regionIEps uIn (uEps eps) c Lambda eps := hdomE ▸ hq
    have hqU : q.1 < 0 := hqR.2.1.trans_lt (uEps_neg he.1)
    have hq1 : |q.1| ≤ 1 := by
      have H : UA ≤ 1/2 := hUA1
      rw [abs_of_neg hqU]
      linarith only [hqR.1,huA.1,H]
    obtain ⟨hc0,hc1⟩ := RrChainA.rrP_sourceParameterBounds hn hc
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have htheta : 1/(40*(n : ℝ)) = (1-c^2)/20 := by rw [hc]; field_simp; ring
    have hexp : 0 ≤ 2-c^2*(c^2+1)-4*theta := by
      rw [htheta] at ht
      nlinarith only [ht.2,hc1,sq_nonneg (1-c^2)]
    have hweight : |q.1|^(2-c^2*(c^2+1)-4*theta) ≤ 1 :=
      Real.rpow_le_one (abs_nonneg _) hq1 hexp
    refine ⟨H.2.1.trans ?_,H.2.2.1,H.2.2.2.2⟩
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hweight (mul_nonneg hBC.le he.1.le)
  · exact hp


/-- Graph node RR-63-DB, I1 (RR-63D-64C1 section 1.7a):
the actual mixed-radius difference estimate implies the improved forcing
bound. All first radius jets, cubic radius difference, background scalar
jets, centre values and geometry are derived. Only the displayed mixed
analytic bound remains an input to this component. -/
theorem rr63Db_sourceForcingFromMixed {n : ℕ} {L : ℝ}
    (hn : 4 ≤ n) (hL : L < 0) (K theta : ℝ) (hK : 0 ≤ K) (ht : 0 < theta)
    (htop : (2*(n : ℝ)-1)/(2*(n : ℝ))+theta < 1) :
    ∃ CF > 0, ∃ U > 0, ∃ eB > 0, ∀ c uIn eps : ℝ,
      c^2 = (2*(n : ℝ)-1)/(2*(n : ℝ)) →
      uIn ∈ Ico (-U) 0 → eps ∈ Ioo 0 (min eB (eps1 uIn)) →
      ∀ S : NonCollapsingSolutionData (uEps eps) (vCurveEps c L eps (uEps eps)) eps L,
      S.domain = regionK (c^2) (curveCoeffEps c L 0/4) uIn →
      S.domainEps = regionIEps uIn (uEps eps) c L eps →
      HasCenterData S.domain (phiCenterLog c) S.OmegaSq S.radius S.phi →
      HasCenterData S.domainEps (phiCenterLog ((1-eps)*c)) S.OmegaEpsSq S.radiusEps S.phiEps →
      let D := S.domainEps
      (∀ p ∈ D,
        |partialU D (partialV D (radiusDifference S.radius S.radiusEps)) p| ≤
          K*eps*theta⁻¹*S.radius p*|p.1/p.2|^(c^2+theta)) →
      ∀ p ∈ D,
        |scalarDifferenceForcing D S.radius S.radiusEps S.phi eps p| ≤
          CF*eps*theta⁻¹*(S.radius p)^2*
            (|p.1|^(c^2-1/2+theta)*|p.2|^(-c^2-1/2-theta)) := by
  let KR := K*theta⁻¹
  have hKR : 0 ≤ KR := mul_nonneg hK (inv_pos.mpr ht).le
  obtain ⟨BR,hBR,UR,hUR,eR,heR,HR⟩ := rr63Dc2I2_sourceRadiusFromMixed hn hL KR theta hKR ht htop
  obtain ⟨B,hB,UN,hUN,hUN1,HN⟩ := Prio7.rr63Dc2_sourceNormalizedScalarBounds hn hL
  let U := min UR UN
  let eB := min eR (min (1/16 : ℝ) (1/(16*(1+|Real.log (|L|)/Real.log 4|))))
  let CF := 1+40*B*K
  have hCF : 0 < CF := by dsimp [CF]; positivity
  have hB0 : 0 ≤ B := zero_le_one.trans hB
  refine ⟨CF,hCF,U,lt_min hUR hUN,eB,lt_min heR (lt_min (by norm_num) (by positivity)),?_⟩
  intro c uIn eps hc hu he S hdomB hdomE hdB hdE D hmixed p hp
  have he0 : 0 ≤ eps := he.1.le
  have hURcut : U ≤ UR := min_le_left _ _
  have hUNcut : U ≤ UN := min_le_right _ _
  have huR : uIn ∈ Ico (-UR) 0 := ⟨by linarith only [hu.1,hURcut],hu.2⟩
  have heR' : eps ∈ Ioo 0 (min eR (eps1 uIn)) :=
    ⟨he.1,lt_min ((he.2.trans_le (min_le_left _ _)).trans_le (min_le_left _ _))
      (he.2.trans_le (min_le_right _ _))⟩
  have he16 : eB ≤ 1/16 := (min_le_right _ _).trans (min_le_left _ _)
  have heP4 : eB ≤ 1/(16*(1+|Real.log (|L|)/Real.log 4|)) :=
    (min_le_right _ _).trans (min_le_right _ _)
  have HRad := HR c uIn eps hc huR heR' S hdomB hdomE hdB hdE (by
    intro q hq
    simpa only [KR,mul_comm,mul_left_comm,mul_assoc] using hmixed q hq)
  have hEPS16 : eps ≤ 1/16 := (he.2.trans_le (min_le_left _ _)).le.trans he16
  obtain ⟨hc0,hc1⟩ := RrChainA.rrP_sourceParameterBounds hn hc
  have hcommon : D ⊆ S.domain := by
    change S.domainEps ⊆ S.domain
    rw [hdomB,hdomE]
    exact RrChainA.rrP_enlargedRegionInclusion hL hc0 hc1 he.1 hEPS16
      (by have H : U ≤ 1 := hUNcut.trans hUN1; linarith only [hu.1,H])
      ((he.2.trans_le (min_le_left _ _)).le.trans heP4)
  have hsB := S.solution
  have hdBj := hdB
  rw [hdomB] at hsB hdBj
  have hs2 : IsDoubleNullSolution 2 L
      (regionK (c^2) (curveCoeffEps c L 0/4) uIn) S.OmegaSq S.radius S.phi :=
    ⟨le_rfl,hsB.2.1,hsB.2.2.1.of_le (by norm_num),hsB.2.2.2.1.of_le (by norm_num),
      hsB.2.2.2.2.1.of_le (by norm_num),hsB.2.2.2.2.2⟩
  have hKcurve : 0 < curveCoeffEps c L 0/4 :=
    div_pos (RrChainA.rrP_curveCoefficient_pos hL) (by norm_num)
  have hRad := rr63Dc2I2_backgroundRadiusGeometry (uE := uEps eps) hKcurve hL.le hs2 hdBj
  have hce : cEps c eps ≠ 0 := sq_pos_iff.mp (by
    linarith only [(Rrx294.rrP_parameterShifts hc0 hc1 he.1.le hEPS16).2.2.2.1])
  have hpR : p ∈ regionIEps uIn (uEps eps) c L eps := hdomE ▸ hp
  have hpBK : p ∈ regionK (c^2) (curveCoeffEps c L 0/4) uIn := hdomB ▸ hcommon hp
  have hv : p.2 < 0 := hpR.2.2.2.trans_lt
    (vCurveEps_neg c L eps p.1 hL hce (hpR.2.1.trans_lt (uEps_neg he.1)))
  have hU0 : p.1 ≠ 0 := (hpR.2.1.trans_lt (uEps_neg he.1)).ne
  have hV : 0 < |p.2| := abs_pos.mpr hv.ne
  have hX : 1 ≤ |p.1/p.2| := by
    rw [abs_div,le_div_iff₀ hV,one_mul,abs_of_neg hv,abs_of_neg (lt_of_le_of_lt hpR.2.2.1 hv)]
    linarith only [hpR.2.2.1]
  let dr := radiusDifference S.radius S.radiusEps
  let P := fun q : ℝ × ℝ => |q.1/q.2|^(c^2+theta)
  have hsub : deltaTriangle (uEps eps) p ⊆ D := by
    change deltaTriangle (uEps eps) p ⊆ S.domainEps
    rw [hdomE]
    exact rr63Dc2I2_triangleInRegion hce (uEps_neg he.1) hpR
  have hseg (t : ℝ) (ht' : t ∈ Icc p.1 p.2) : (p.1,t) ∈ D := hsub ⟨le_rfl,hpR.2.1,ht'.1,ht'.2⟩
  have hdrReg : ContDiffOn ℝ 2 dr D :=
    (S.solutionEps.2.2.2.1.of_le (by norm_num)).sub
      ((S.solution.2.2.2.1.of_le (by norm_num)).mono hcommon)
  have hdrzero : dr (p.1,p.1) = 0 := by
    have hpt := hseg p.1 ⟨le_rfl,hpR.2.2.1⟩
    dsimp only [dr,radiusDifference]
    rw [(hdE.1 _ hpt).2.mpr rfl,(hdB.1 _ (hcommon hpt)).2.mpr rfl,sub_self]
  have hdrCubic : |dr p| ≤ 16*KR*eps*(S.radius p)^3*P p := by
    have H := rr63Db_radiusCubicFromFirst S.solutionEps.2.1 hdrReg hpR.2.2.1
      (show 0 ≤ 4*KR*eps by positivity) (hRad p hpBK).1
      (show 0 ≤ P p by dsimp [P]; positivity) (hRad p hpBK).2.1 hseg hdrzero
      (fun t ht' => by
        have hq : (p.1,t) ∈ deltaTriangle (uEps eps) p := ⟨le_rfl,hpR.2.1,ht'.1,ht'.2⟩
        refine ⟨(HRad _ (hseg t ht')).1,(hRad p hpBK).2.2 _ hq,by dsimp [P]; positivity,?_⟩
        exact (rr63Dc2I2_weightMonotone (a := 0) (b := c^2+theta) hv (by norm_num) (by positivity) hq).2)
      (fun t ht' => by
        have H := (HRad _ (hseg t ht')).2.2.2.2.2.2.2.1
        simpa only [P,mul_assoc] using H)
    convert H using 1 <;> ring
  have hpoint := HRad p hp
  have hdv := hpoint.2.2.2.2.2.2.2.1
  have hdu := hpoint.2.2.2.2.2.2.2.2.1
  have hr0 := hpoint.1
  by_cases hr : S.radius p = 0
  · have hdz : dr p = 0 := by
      apply abs_nonpos_iff.mp
      simpa [hr] using hdrCubic
    have hdvz : partialV D dr p = 0 := by
      apply abs_nonpos_iff.mp
      simpa [hr] using hdv
    have hduz : partialU D dr p = 0 := by
      apply abs_nonpos_iff.mp
      simpa [hr] using hdu
    dsimp only [scalarDifferenceForcing]
    change |-(2*dr p*partialU D (partialV D (fun q => (1-eps)*S.phi q)) p+
      partialU D dr p*partialV D (fun q => (1-eps)*S.phi q) p+
      partialV D dr p*partialU D (fun q => (1-eps)*S.phi q) p)| ≤ _
    rw [hdz,hdvz,hduz,hr]
    simp
  · have hrp : 0 < S.radius p := lt_of_le_of_ne hr0 (Ne.symm hr)
    have hb := HN U eB hUNcut he16 heP4 c hc uIn hu eps he S hdomB hdomE hdB p hp hrp
    let H := |p.2|⁻¹*|p.1/p.2|^(-1/2 : ℝ)
    have hH : 0 ≤ H := by dsimp [H]; positivity
    have hfu : |partialU D (fun q => (1-eps)*S.phi q) p| ≤ B*H := by
      calc
        _ ≤ B/|p.1| := hb.1
        _ = B*|p.2|⁻¹*|p.1/p.2|^(-1 : ℝ) := by
          rw [Real.rpow_neg_one,abs_div]
          field_simp [abs_ne_zero.mpr hU0,abs_ne_zero.mpr hv.ne]
        _ ≤ B*|p.2|⁻¹*|p.1/p.2|^(-1/2 : ℝ) := by
          exact mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le hX (show (-1 : ℝ) ≤ -1/2 by norm_num))
            (mul_nonneg hB0 (inv_nonneg.mpr hV.le))
        _ = _ := by dsimp [H]; ring
    have hfv : |partialV D (fun q => (1-eps)*S.phi q) p| ≤ B*H := by
      simpa only [H,div_eq_mul_inv,mul_assoc] using hb.2.1
    have hfuv : |partialU D (partialV D (fun q => (1-eps)*S.phi q)) p| ≤ B/S.radius p*H := by
      simpa only [H,div_eq_mul_inv,mul_assoc] using hb.2.2.1
    have Hforce := rr63Db_improvedForcingMajorant hrp
      (show 0 ≤ P p by dsimp [P]; positivity) hH he.1.le hB0 hKR
      (by simpa only [mul_assoc] using hdrCubic)
      (by simpa only [P,mul_assoc] using hdu) (by simpa only [P,mul_assoc] using hdv) hfu hfv hfuv
    change |scalarDifferenceForcing D S.radius S.radiusEps S.phi eps p| ≤ _ at Hforce
    have hPHeq : P p*H = |p.1|^(c^2-1/2+theta)*|p.2|^(-c^2-1/2-theta) := by
      dsimp only [P,H]
      have hx : 0 < |p.1/p.2| := zero_lt_one.trans_le hX
      calc
        _ = |p.2|⁻¹*(|p.1/p.2|^(c^2+theta)*|p.1/p.2|^(-1/2 : ℝ)) := by ring
        _ = |p.2|⁻¹*|p.1/p.2|^(c^2-1/2+theta) := by rw [← Real.rpow_add hx]; congr 2; ring
        _ = _ := by
          rw [← (Prio7.rr63Dc2_similarityWeightIdentities (s := c^2-1/2+theta) hU0 hv.ne).2.2.2]
          congr 1
          congr 1
          ring
    have Hscaled : |scalarDifferenceForcing D S.radius S.radiusEps S.phi eps p| ≤
        (40*B*K)*eps*theta⁻¹*(S.radius p)^2*
          (|p.1|^(c^2-1/2+theta)*|p.2|^(-c^2-1/2-theta)) := by
      convert Hforce using 1
      rw [← hPHeq]
      dsimp only [KR]
      ring
    apply Hscaled.trans
    have ht0 : 0 ≤ theta⁻¹ := (inv_pos.mpr ht).le
    dsimp only [CF]
    nlinarith only [show 0 ≤ eps*theta⁻¹*(S.radius p)^2*
      (|p.1|^(c^2-1/2+theta)*|p.2|^(-c^2-1/2-theta)) by positivity]


/-- Graph node RR-63-DC2-I2 (RR-63D-C2 section 2.4):
the energy and cubic scalar bounds follow from the displayed analytic
mixed-radius estimate. The improved forcing is derived internally.
This helper takes no named graph-predecessor fragment. -/
theorem rr63Dc2I2_energyFromMixed {n : ℕ} {Lambda c theta uRR epsRR : ℝ}
    (hn : 4 ≤ n) (hLambda : Lambda < 0)
    (hc : c^2 = (2*(n : ℝ)-1)/(2*(n : ℝ))) (ht : theta ∈ Ioc (0 : ℝ) (1/(40*(n : ℝ)))) (huRR : 0 < uRR)
    (S : ∀ uIn, uIn ∈ Ico (-uRR) (0 : ℝ) →
      ∀ eps, eps ∈ Ioo (0 : ℝ) (min epsRR (eps1 uIn)) →
        NonCollapsingSolutionData (uEps eps) (vCurveEps c Lambda eps (uEps eps)) eps Lambda)
    (hData : ∀ uIn (hu : uIn ∈ Ico (-uRR) (0 : ℝ)),
      ∀ eps (he : eps ∈ Ioo (0 : ℝ) (min epsRR (eps1 uIn))),
      let T := S uIn hu eps he
      T.domain = regionK (c^2) (curveCoeffEps c Lambda 0/4) uIn ∧
      T.domainEps = regionIEps uIn (uEps eps) c Lambda eps ∧
      HasCenterData T.domain (phiCenterLog c) T.OmegaSq T.radius T.phi ∧
      HasCenterData T.domainEps (phiCenterLog ((1-eps)*c)) T.OmegaEpsSq T.radiusEps T.phiEps)
    (hMixed : ∃ B > 0,
      ∀ uIn (hu : uIn ∈ Ico (-uRR) (0 : ℝ)),
      ∀ eps (he : eps ∈ Ioo (0 : ℝ) (min epsRR (eps1 uIn))),
      let T := S uIn hu eps he
      let D := T.domainEps
      ∀ p ∈ D,
        |partialU D (partialV D (radiusDifference T.radius T.radiusEps)) p| ≤
          B*eps*theta⁻¹*T.radius p*|p.1/p.2|^(c^2+theta)) :
    ∃ C > 0, ∃ U > 0, U ≤ uRR ∧
      ∀ uIn (hu : uIn ∈ Ico (-uRR) (0 : ℝ)), uIn ∈ Ico (-U) 0 →
      ∀ eps (he : eps ∈ Ioo (0 : ℝ) (min epsRR (eps1 uIn))),
      let T := S uIn hu eps he
      let D := T.domainEps
      let f := scalarDifference T.phi T.phiEps eps
      let Z := fun q : ℝ × ℝ => |q.1|^(c^2-1/2+theta)*|q.2|^(-c^2-1/2-theta)
      ∀ p ∈ D,
        deltaEnergy D f (uEps eps) p ≤ C*theta⁻¹^2*eps^2*(T.radius p)^5*(Z p)^2 ∧
        |f p| ≤ C*eps*theta⁻¹*(T.radius p)^3*Z p := by
  obtain ⟨BD,hBD,HMixed⟩ := hMixed
  have ht0 : 0 < theta := ht.1
  have htop : (2*(n : ℝ)-1)/(2*(n : ℝ))+theta < 1 := by
    simpa only [hc] using (rr63Dc2I2_sourceLossMargin hn hc ht).1
  let K := BD*theta⁻¹
  have hK : 0 ≤ K := mul_nonneg hBD.le (inv_pos.mpr ht.1).le
  obtain ⟨BG,hBG,UG,hUG,eG,heG,HG⟩ := rr63Dc2I2_sourceRadiusFromMixed hn hLambda K theta hK ht.1 htop
  let CB := 6*BG+24*K
  have hBG0 : 0 ≤ BG := by linarith only [hBG]
  have hCB : 0 ≤ CB := by dsimp [CB]; positivity
  obtain ⟨F,hF,UF,hUF,eF,heF,HF⟩ := rr63Db_sourceForcingFromMixed hn hLambda BD theta hBD.le ht.1 htop
  obtain ⟨UE0,hUE0,eE,heE,HE⟩ := rr63Dc2I2_shiftedSourceEnergy hn hLambda CB F theta hCB ht.1 htop
  let UE := min UE0 UF
  have hUE : 0 < UE := lt_min hUE0 hUF
  obtain ⟨UR,hUR,_,HR⟩ := rr_admissibleRange (lt_min heG (lt_min heE heF))
  let U := min uRR (min UG (min UE UR))
  let CE := 48*F^2
  let CF := 2*Real.sqrt CE
  let C := 1+CE+CF
  have hCE : 0 ≤ CE := by dsimp [CE]; positivity
  have hCF : 0 ≤ CF := by dsimp [CF]; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C,hC,U,lt_min huRR (lt_min hUG (lt_min hUE hUR)),min_le_left _ _,?_⟩
  intro uIn hu huU eps he T D f Z p hp
  have he0 : 0 < eps := he.1
  have hUGcut : U ≤ UG := (min_le_right _ _).trans (min_le_left _ _)
  have hUEcut : U ≤ UE := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hURcut : U ≤ UR := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have huG : uIn ∈ Ico (-UG) 0 := ⟨by linarith only [huU.1,hUGcut],huU.2⟩
  have huE : uIn ∈ Ico (-UE) 0 := ⟨by linarith only [huU.1,hUEcut],huU.2⟩
  have huR : uIn ∈ Ico (-UR) 0 := ⟨by linarith only [huU.1,hURcut],huU.2⟩
  have he1 := he.2.trans_le (min_le_right _ _)
  have heSmall := HR uIn eps huR he.1 he1
  have heG' : eps ∈ Ioo 0 (min eG (eps1 uIn)) :=
    ⟨he.1,lt_min (heSmall.trans_le (min_le_left _ _)) he1⟩
  have heE' : eps ∈ Ioo 0 (min eE (eps1 uIn)) :=
    ⟨he.1,lt_min (heSmall.trans_le ((min_le_right _ _).trans (min_le_left _ _))) he1⟩
  have heF' : eps ∈ Ioo 0 (min eF (eps1 uIn)) :=
    ⟨he.1,lt_min (heSmall.trans_le ((min_le_right _ _).trans (min_le_right _ _))) he1⟩
  have huEE : uIn ∈ Ico (-UE0) 0 :=
    ⟨by have H : UE ≤ UE0 := min_le_left _ _; linarith only [huE.1,H],huE.2⟩
  have huF : uIn ∈ Ico (-UF) 0 :=
    ⟨by have H : UE ≤ UF := min_le_right _ _; linarith only [huE.1,H],huE.2⟩
  obtain ⟨hdomB,hdomE,hdB,hdE⟩ := hData uIn hu eps he
  have hmixed : ∀ q ∈ D,
      |partialU D (partialV D (radiusDifference T.radius T.radiusEps)) q| ≤
        K*eps*T.radius q*|q.1/q.2|^(c^2+theta) := by
    intro q hq
    simpa only [K,mul_comm,mul_left_comm,mul_assoc] using HMixed uIn hu eps he q hq
  have hgeom := HG c uIn eps hc huG heG' T hdomB hdomE hdB hdE hmixed
  have hcoef : ∀ q ∈ D, q.1 < q.2 →
      (|partialV D T.radiusEps q-1/2|+|partialU D T.radiusEps q+1/2|)/T.radiusEps q ≤
        CB*T.radius q*|q.1/q.2|^(c^2+theta) := by
    intro q hq hlt
    exact (hgeom q hq).2.2.2.2.2.2.2.2.2 hlt
  have hF := HF c uIn eps hc huF heF' T hdomB hdomE hdB hdE (HMixed uIn hu eps he)
  have H := HE c uIn eps hc huEE heE' T hdomB hdomE hdB hdE hcoef hF p hp
  have hEC : CE ≤ C := by dsimp [C]; linarith only [hCF]
  have hFC : CF ≤ C := by dsimp [C]; linarith only [hCE]
  constructor
  · have HH := mul_le_mul_of_nonneg_right hEC
      (show 0 ≤ theta⁻¹^2*eps^2*(T.radius p)^5*(Z p)^2 by
        have hr := (hgeom p hp).1
        positivity)
    exact H.1.trans (by simpa only [CE,mul_assoc] using HH)
  · have HH := mul_le_mul_of_nonneg_right hFC
      (show 0 ≤ eps*theta⁻¹*(T.radius p)^3*Z p by
        have hr := (hgeom p hp).1
        dsimp [Z]
        positivity)
    exact H.2.trans (by simpa only [CF,CE,mul_assoc] using HH)

/-- Graph node RR-63-DC2-I2 (RR-63D-C2 sections 2.4--2.6):
the entire improved energy, both C0 forms and all first/mixed scalar jets
follow from the displayed mixed-radius analytic bound. All forcing,
radius geometry and boundary suppliers are proved internally. -/
theorem rr63Dc2I2_fullFromMixed {n : ℕ} {Lambda c theta uRR epsRR : ℝ}
    (hn : 4 ≤ n) (hLambda : Lambda < 0)
    (hc : c^2 = (2*(n : ℝ)-1)/(2*(n : ℝ))) (ht : theta ∈ Ioc (0 : ℝ) (1/(40*(n : ℝ)))) (huRR : 0 < uRR)
    (S : ∀ uIn, uIn ∈ Ico (-uRR) (0 : ℝ) →
      ∀ eps, eps ∈ Ioo (0 : ℝ) (min epsRR (eps1 uIn)) →
        NonCollapsingSolutionData (uEps eps) (vCurveEps c Lambda eps (uEps eps)) eps Lambda)
    (hData : ∀ uIn (hu : uIn ∈ Ico (-uRR) (0 : ℝ)),
      ∀ eps (he : eps ∈ Ioo (0 : ℝ) (min epsRR (eps1 uIn))),
      let T := S uIn hu eps he
      T.domain = regionK (c^2) (curveCoeffEps c Lambda 0/4) uIn ∧
      T.domainEps = regionIEps uIn (uEps eps) c Lambda eps ∧
      HasCenterData T.domain (phiCenterLog c) T.OmegaSq T.radius T.phi ∧
      HasCenterData T.domainEps (phiCenterLog ((1-eps)*c)) T.OmegaEpsSq T.radiusEps T.phiEps)
    (hMixed : ∃ B > 0,
      ∀ uIn (hu : uIn ∈ Ico (-uRR) (0 : ℝ)),
      ∀ eps (he : eps ∈ Ioo (0 : ℝ) (min epsRR (eps1 uIn))),
      let T := S uIn hu eps he
      let D := T.domainEps
      ∀ p ∈ D,
        |partialU D (partialV D (radiusDifference T.radius T.radiusEps)) p| ≤
          B*eps*theta⁻¹*T.radius p*|p.1/p.2|^(c^2+theta)) :
    ∃ C > 0, ∃ U > 0, U ≤ uRR ∧
      ∀ uIn (hu : uIn ∈ Ico (-uRR) (0 : ℝ)), uIn ∈ Ico (-U) 0 →
      ∀ eps (he : eps ∈ Ioo (0 : ℝ) (min epsRR (eps1 uIn))),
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
  obtain ⟨CE,hCE,UE0,hUE0,hUEd0,HE⟩ := rr63Dc2I2_energyFromMixed
    hn hLambda hc ht huRR S hData hMixed
  obtain ⟨BD,hBD,HMixed⟩ := hMixed
  have htop : (2*(n : ℝ)-1)/(2*(n : ℝ))+theta < 1 := by
    simpa only [hc] using (rr63Dc2I2_sourceLossMargin hn hc ht).1
  let K := BD*theta⁻¹
  have hK : 0 ≤ K := mul_nonneg hBD.le (inv_pos.mpr ht.1).le
  obtain ⟨BG,hBG,URad,hURad,eRad,heRad,HRad⟩ :=
    rr63Dc2I2_sourceRadiusFromMixed hn hLambda K theta hK ht.1 htop
  obtain ⟨F,hF,UF,hUF,eF,heF,HF⟩ := rr63Db_sourceForcingFromMixed hn hLambda BD theta hBD.le ht.1 htop
  let UE := min UE0 (min URad UF)
  have hUE : 0 < UE := lt_min hUE0 (lt_min hURad hUF)
  have hUEd : UE ≤ uRR := (min_le_left _ _).trans hUEd0
  obtain ⟨UJ,hUJ,_hUJhalf,HJ⟩ := rr63Dc2J_fullAdmissibleRange hn hLambda
  obtain ⟨UO,hUO,HO⟩ := epsilonRegion_uniform_order hn hLambda
  let eG := min (1/16 : ℝ) (1/(16*(1+|Real.log (|Lambda|)/Real.log 4|)))
  have heG : 0 < eG := lt_min (by norm_num) (by positivity)
  obtain ⟨UG,hUG,_hUGhalf,HG⟩ := rr_admissibleRange (lt_min heRad (lt_min heG heF))
  let U := min UE (min UJ (min UO UG))
  let CJ := 8*F+20*CE
  let CM := (3/2)*(F+(3/2)*CJ)
  let C := 1+CE+CJ+CM+(8/3)*CJ
  have hCJ : 0 ≤ CJ := by dsimp [CJ]; positivity
  have hCM : 0 ≤ CM := by dsimp [CM]; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  have hEC : CE ≤ C := by dsimp only [C]; linarith only [hCJ,hCM]
  have hJC : CJ ≤ C := by dsimp only [C]; linarith only [hCE,hCJ,hCM]
  have hMC : CM ≤ C := by dsimp only [C]; linarith only [hCE,hCJ]
  have hSC : (8/3)*CJ ≤ C := by dsimp only [C]; linarith only [hCE,hCJ,hCM]
  have hU : 0 < U := lt_min hUE (lt_min hUJ (lt_min hUO.1 hUG))
  have hUd : U ≤ uRR := (min_le_left _ _).trans hUEd
  refine ⟨C,hC,U,hU,hUd,?_⟩
  intro uIn hu huU eps he T D f Z p hp
  have huE : uIn ∈ Ico (-UE) 0 := ⟨by linarith only [huU.1,min_le_left UE (min UJ (min UO UG))],huU.2⟩
  have huJ : uIn ∈ Ico (-UJ) 0 := ⟨by linarith only [huU.1,
    (min_le_right UE (min UJ (min UO UG))).trans (min_le_left UJ (min UO UG))],huU.2⟩
  have huO : uIn ∈ Ico (-UO) 0 := ⟨by linarith only [huU.1,
    (min_le_right UE (min UJ (min UO UG))).trans ((min_le_right UJ (min UO UG)).trans (min_le_left UO UG))],huU.2⟩
  have huG : uIn ∈ Ico (-UG) 0 := ⟨by linarith only [huU.1,
    (min_le_right UE (min UJ (min UO UG))).trans ((min_le_right UJ (min UO UG)).trans (min_le_right UO UG))],huU.2⟩
  have he1 : eps < eps1 uIn := he.2.trans_le (min_le_right _ _)
  have heSmallAll := HG uIn eps huG he.1 he1
  have heSmall : eps < eG := heSmallAll.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have heRad' : eps ∈ Ioo 0 (min eRad (eps1 uIn)) :=
    ⟨he.1,lt_min (heSmallAll.trans_le (min_le_left _ _)) he1⟩
  have he16 : eps ≤ 1/16 := (heSmall.trans_le (min_le_left _ _)).le
  have hecut : eps ≤ 1/(16*(1+|Real.log (|Lambda|)/Real.log 4|)) :=
    (heSmall.trans_le (min_le_right _ _)).le
  have hu1 : -1 ≤ uIn := by linarith only [huO.1,hUO.2]
  have horder := HO c hc uIn huO eps ⟨he.1,lt_min (heSmall.trans_le (min_le_left _ _)) he1⟩
  obtain ⟨hc0,hc1⟩ := RrChainA.rrP_sourceParameterBounds hn hc
  have hce : cEps c eps ≠ 0 := sq_pos_iff.mp (by
    linarith only [(Rrx294.rrP_parameterShifts hc0 hc1 he.1.le he16).2.2.2.1])
  obtain ⟨hdomB,hdomE,hdB,hdE⟩ := hData uIn hu eps he
  have hDreg : D = regionIEps uIn (uEps eps) c Lambda eps := hdomE
  have hcommon : D ⊆ T.domain := by
    rw [hdomB,hDreg]
    exact RrChainA.rrP_enlargedRegionInclusion hLambda hc0 hc1 he.1 he16 hu1 hecut
  have hsD := Model2.isDoubleNullSolution_mono T.solution hcommon T.solutionEps.2.1
  have hsB := T.solution
  have hsE := T.solutionEps
  have hdBj := hdB
  have hdEj := hdE
  rw [hdomB] at hsB hdBj
  rw [hdomE] at hsE hdEj
  have hJ := HJ epsRR c uIn eps hc huJ he T.OmegaSq T.radius T.phi
    T.OmegaEpsSq T.radiusEps T.phiEps hsB hdBj hsE hdEj
  rw [← hdomE] at hJ
  have hsB2 : IsDoubleNullSolution 2 Lambda
      (regionK (c^2) (curveCoeffEps c Lambda 0/4) uIn) T.OmegaSq T.radius T.phi :=
    ⟨le_rfl,hsB.2.1,hsB.2.2.1.of_le (by norm_num),hsB.2.2.2.1.of_le (by norm_num),
      hsB.2.2.2.2.1.of_le (by norm_num),hsB.2.2.2.2.2⟩
  have hK : 0 < curveCoeffEps c Lambda 0/4 :=
    div_pos (RrChainA.rrP_curveCoefficient_pos hLambda) (by norm_num)
  have hRad := rr63Dc2I2_backgroundRadiusGeometry (uE := uEps eps) hK hLambda.le hsB2 hdBj
  have huE0 : uIn ∈ Ico (-UE0) 0 :=
    ⟨by have H : UE ≤ UE0 := min_le_left _ _; linarith only [huE.1,H],huE.2⟩
  have huRad : uIn ∈ Ico (-URad) 0 :=
    ⟨by have H : UE ≤ URad := (min_le_right _ _).trans (min_le_left _ _); linarith only [huE.1,H],huE.2⟩
  have hmixed : ∀ q ∈ D,
      |partialU D (partialV D (radiusDifference T.radius T.radiusEps)) q| ≤
        K*eps*T.radius q*|q.1/q.2|^(c^2+theta) := by
    intro q hq
    simpa only [K,mul_comm,mul_left_comm,mul_assoc] using HMixed uIn hu eps he q hq
  have HB5 := HRad c uIn eps hc huRad heRad' T hdomB hdomE hdB hdE hmixed
  have hEnergy := HE uIn hu huE0 eps he
  have huF : uIn ∈ Ico (-UF) 0 :=
    ⟨by have H : UE ≤ UF := (min_le_right _ _).trans (min_le_right _ _); linarith only [huE.1,H],huE.2⟩
  have heF' : eps ∈ Ioo 0 (min eF (eps1 uIn)) :=
    ⟨he.1,lt_min (heSmallAll.trans_le ((min_le_right _ _).trans (min_le_right _ _))) he1⟩
  have hForce := HF c uIn eps hc huF heF' T hdomB hdomE hdB hdE (HMixed uIn hu eps he)
  let E := eps*theta⁻¹
  have hE : 0 ≤ E := mul_nonneg he.1.le (inv_pos.mpr ht.1).le
  have hA (q : ℝ × ℝ) (hq : q ∈ D) :
      |partialV D f q| ≤ CJ*E*(T.radius q)^2*Z q ∧
      |partialU D f q| ≤ CJ*E*(T.radius q)^2*Z q := by
    have hqR : q ∈ regionIEps uIn (uEps eps) c Lambda eps := hdomE ▸ hq
    by_cases heq : q.1 = q.2
    · have hqq : q = (q.1,q.1) := Prod.ext rfl heq.symm
      obtain ⟨_,_,_,_,_,_,_,_,hjet⟩ := hJ.2 q.1 ⟨hqR.1,hqR.2.1⟩
      have hv := hjet 0 1 (by norm_num)
      have hu' := hjet 1 0 (by norm_num)
      simp only [Function.iterate_succ_apply',Function.iterate_zero_apply] at hv hu'
      have hZd : 0 ≤ Z (q.1,q.1) := by dsimp [Z]; positivity
      rw [hqq,hv,hu',abs_zero]
      constructor <;> positivity
    · have hlt : q.1 < q.2 := lt_of_le_of_ne hqR.2.2.1 heq
      have hqB : q ∈ regionK (c^2) (curveCoeffEps c Lambda 0/4) uIn := hdomB ▸ hcommon hq
      have hrg := hRad q hqB
      have hsub : deltaTriangle (uEps eps) q ⊆ D := by
        rw [hDreg]
        exact rr63Dc2I2_triangleInRegion hce (uEps_neg he.1) hqR
      have hpiall : ∀ z ∈ deltaTriangle (uEps eps) q, z ∈ closure (interior D) := by
        intro z hz
        rw [hDreg]
        exact horder.2.2 (hdomE ▸ hsub hz)
      have hgeom : ∀ z ∈ deltaTriangle (uEps eps) q,
          0 ≤ T.radius z ∧ T.radius z ≤ T.radius q ∧ T.radius z/3 ≤ T.radiusEps z ∧
          1/4 ≤ partialV D T.radiusEps z ∧ partialV D T.radiusEps z ≤ 3/4 ∧
          1/4 ≤ -partialU D T.radiusEps z ∧ -partialU D T.radiusEps z ≤ 3/4 := by
        intro z hz
        obtain ⟨r0,compLo,rBLo,pLo,pHi,qLo,qHi,_dv,_du,_coef⟩ :=
          HB5 z (hsub hz)
        have hzR : z ∈ regionIEps uIn (uEps eps) c Lambda eps := hdomE ▸ hsub hz
        refine ⟨le_trans (div_nonneg (sub_nonneg.mpr hzR.2.2.1) (by norm_num)) rBLo,
          hrg.2.2 z hz,compLo,by linarith only [pLo],pHi,qLo,qHi⟩
      have hpos : ∀ z ∈ deltaTriangle (uEps eps) q, z.1 < z.2 → 0 < T.radius z := by
        intro z hz hzlt
        exact lt_of_lt_of_le (by linarith only [hzlt])
          (HB5 z (hsub hz)).2.2.1
      have hZv : ∀ z ∈ deltaTriangle (uEps eps) q, 0 ≤ Z z ∧ Z z ≤ Z q := by
        intro z hz
        have hvq : q.2 < 0 := hqR.2.2.2.trans_lt
          (vCurveEps_neg c Lambda eps q.1 hLambda hce (hqR.2.1.trans_lt (uEps_neg he.1)))
        have H := (rr63Dc2I2_weightMonotone hvq
          (show 0 ≤ c^2-1/2+theta by linarith only [hc0,ht.1]) (sq_nonneg c) hz).1
        refine ⟨by dsimp [Z]; positivity,?_⟩
        simpa only [show -(c^2-1/2+theta)-1 = -c^2-1/2-theta by ring] using H
      have hzcentre (s : ℝ) (hs' : (s,s) ∈ deltaTriangle (uEps eps) q) : T.radiusEps (s,s) = 0 :=
        (hdE.1 _ (hsub hs')).2.mpr rfl
      have hzcone (v : ℝ) (hv : (uEps eps,v) ∈ deltaTriangle (uEps eps) q) :
          f (uEps eps,v) = 0 ∧ partialV D f (uEps eps,v) = 0 := by
        have hvR : (uEps eps,v) ∈ regionIEps uIn (uEps eps) c Lambda eps := hdomE ▸ hsub hv
        exact rr63C_zeroCone T hcommon v ⟨hvR.2.2.1,hvR.2.2.2⟩
      have H := rr63Dc2I2_firstJetsTriangle hsD T.solutionEps hLambda.le hCE.le hF.le hE
        hlt hqR.2.1 hrg.2.1 hsub hpiall hgeom hpos hZv hzcentre hzcone
        (fun z hz => by simpa only [E,mul_assoc] using (hEnergy z (hsub hz)).2)
        (fun z hz => by simpa only [E,mul_assoc] using hForce z (hsub hz))
      exact H
  have hpR : p ∈ regionIEps uIn (uEps eps) c Lambda eps := hdomE ▸ hp
  have hpB : p ∈ regionK (c^2) (curveCoeffEps c Lambda 0/4) uIn := hdomB ▸ hcommon hp
  have hRgp := hRad p hpB
  have hZp : 0 ≤ Z p := by dsimp [Z]; positivity
  have hrp : 0 ≤ T.radius p := hRgp.1
  have hCubic : |f p| ≤ CE*E*(T.radius p)^3*Z p := by
    simpa only [E,mul_assoc] using (hEnergy p hp).2
  have hseg (t : ℝ) (ht' : t ∈ Icc p.1 p.2) : (p.1,t) ∈ D := by
    rw [hDreg]
    exact ⟨hpR.1,hpR.2.1,ht'.1,ht'.2.trans hpR.2.2.2⟩
  have hzero : f (p.1,p.1) = 0 := by
    obtain ⟨_,_,_,_,_,_,_,_,hjet⟩ := hJ.2 p.1 ⟨hpR.1,hpR.2.1⟩
    simpa only [Function.iterate_zero_apply] using hjet 0 0 (by norm_num)
  let a := c^2-1/2+theta
  have ha : 0 < a := by dsimp [a]; linarith only [hc0,ht.1]
  have haLower : (3/8 : ℝ) ≤ a := by dsimp [a]; linarith only [hc0,ht.1]
  have hv : p.2 < 0 := hpR.2.2.2.trans_lt
    (vCurveEps_neg c Lambda eps p.1 hLambda hce (hpR.2.1.trans_lt (uEps_neg he.1)))
  have hSecond := rr63Dc2I2_secondC0 T.solutionEps.2.1 (hJ.1.of_le (by norm_num)) hpR.2.2.1 hv ha
    hRgp.1 (mul_nonneg hCJ hE) hseg hzero
    (fun t ht' => ⟨(hRad (p.1,t) (hdomB ▸ hcommon (hseg t ht'))).1,
      hRgp.2.2 (p.1,t) ⟨le_rfl,hpR.2.1,ht'.1,ht'.2⟩⟩)
    (fun t ht' => by
      simpa only [Z,a,show -(c^2-1/2+theta)-1 = -c^2-1/2-theta by ring,mul_assoc]
        using (hA (p.1,t) (hseg t ht')).1)
  have hZeq : |p.1|^a*|p.2|^(-a-1) = Z p := by
    dsimp only [a,Z]
    congr 1
    congr 1
    ring
  rw [hZeq] at hSecond
  have hCoef : CJ*E/a ≤ ((8/3)*CJ)*E := by
    apply (div_le_iff₀ ha).2
    have H := mul_le_mul_of_nonneg_left haLower (show 0 ≤ ((8/3)*CJ)*E by positivity)
    nlinarith only [H]
  have hSecond' : |f p| ≤ ((8/3)*CJ)*E*(T.radius p)^2*Z p*|p.2| :=
    hSecond.trans (by change (CJ*E/a)*(T.radius p)^2*Z p*|p.2| ≤ _; gcongr)
  have hMixed : |partialU D (partialV D f) p| ≤ CM*E*T.radius p*Z p := by
    by_cases heq : p.1 = p.2
    · have hpp : p = (p.1,p.1) := Prod.ext rfl heq.symm
      obtain ⟨_,_,_,_,_,_,_,_,hjet⟩ := hJ.2 p.1 ⟨hpR.1,hpR.2.1⟩
      have H := hjet 1 1 (by norm_num)
      simp only [Function.iterate_succ_apply',Function.iterate_zero_apply] at H
      rw [hpp,H,abs_zero]
      have hr := hRgp.1
      rw [hpp] at hr hZp
      positivity
    · have hlt : p.1 < p.2 := lt_of_le_of_ne hpR.2.2.1 heq
      obtain ⟨r0,compLo,rBLo,pLo,pHi,qLo,qHi,_dv,_du,_coef⟩ :=
        HB5 p hp
      have hr : 0 < T.radius p := lt_of_lt_of_le (by linarith only [hlt]) rBLo
      have hpabs : |partialV D T.radiusEps p| ≤ 3/4 := abs_le.mpr ⟨by linarith only [pLo],pHi⟩
      have hqabs : |partialU D T.radiusEps p| ≤ 3/4 := abs_le.mpr ⟨by linarith only [qHi],by linarith only [qLo]⟩
      have hAv : |partialV D f p| ≤ CJ*eps*theta⁻¹*(T.radius p)^2*Z p := by
        simpa only [E,mul_assoc] using (hA p hp).1
      have hAu : |partialU D f p| ≤ CJ*eps*theta⁻¹*(T.radius p)^2*Z p := by
        simpa only [E,mul_assoc] using (hA p hp).2
      have H := rr63Dc2I2_mixedFromFirstJets hr compLo (rrF1D_scalar hsD T.solutionEps (eps := eps) hp)
        hpabs hqabs (hForce p hp) hAv hAu
      simpa only [CM,E,mul_assoc] using H
  have hEc := mul_le_mul_of_nonneg_right hEC
    (show 0 ≤ theta⁻¹^2*eps^2*(T.radius p)^5*(Z p)^2 by positivity)
  have hfc := mul_le_mul_of_nonneg_right hEC
    (show 0 ≤ E*(T.radius p)^3*Z p by positivity)
  have hsc := mul_le_mul_of_nonneg_right hSC
    (show 0 ≤ E*(T.radius p)^2*Z p*|p.2| by positivity)
  have hjc := mul_le_mul_of_nonneg_right hJC
    (show 0 ≤ E*(T.radius p)^2*Z p by positivity)
  have hmc := mul_le_mul_of_nonneg_right hMC
    (show 0 ≤ E*T.radius p*Z p by positivity)
  refine ⟨(hEnergy p hp).1.trans (by simpa only [mul_assoc] using hEc),?_,?_,?_,?_⟩
  · have h1 : |f p| ≤ (C*E)*((T.radius p)^3*Z p) :=
      hCubic.trans (by simpa only [mul_assoc] using hfc)
    have h2 : |f p| ≤ (C*E)*((T.radius p)^2*Z p*|p.2|) :=
      hSecond'.trans (by simpa only [mul_assoc] using hsc)
    have H := le_min h1 h2
    rw [← mul_min_of_nonneg _ _ (mul_nonneg hC.le hE)] at H
    simpa only [E,mul_assoc] using H
  · have H := (hA p hp).1.trans (by simpa only [mul_assoc] using hjc)
    simpa only [E,mul_assoc] using H
  · have H := (hA p hp).2.trans (by simpa only [mul_assoc] using hjc)
    simpa only [E,mul_assoc] using H
  · have H := hMixed.trans (by simpa only [mul_assoc] using hmc)
    simpa only [E,mul_assoc] using H



/-- Graph node RR-63-DC2-I2 (RR-63D-C2 sections 2.4--2.6):
the complete improved-energy, I3 and I4 conclusions at the literal graph
absorption threshold follow from the ENTIRE original-range RR-63-C
export. All mixed radius, forcing and DB suppliers are derived internally.
C and C2 precede the original cone/epsilon indices. This is conditional
on C and the actual prescribed source family, not an unconditional node. -/
theorem rr63Dc2I2_of_fullC {n : ℕ} {Lambda c theta uRR epsRR : ℝ}
    (hn : 4 ≤ n) (hLambda : Lambda < 0)
    (hc : c^2 = (2*(n : ℝ)-1)/(2*(n : ℝ)))
    (ht : theta ∈ Ioc (0 : ℝ) (1/(40*(n : ℝ)))) (huRR : 0 < uRR)
    (S : ∀ uIn, uIn ∈ Ico (-uRR) (0 : ℝ) →
      ∀ eps, eps ∈ Ioo (0 : ℝ) (min epsRR (eps1 uIn)) →
        NonCollapsingSolutionData (uEps eps) (vCurveEps c Lambda eps (uEps eps)) eps Lambda)
    (hData : ∀ uIn (hu : uIn ∈ Ico (-uRR) (0 : ℝ)),
      ∀ eps (he : eps ∈ Ioo (0 : ℝ) (min epsRR (eps1 uIn))),
      let T := S uIn hu eps he
      T.domain = regionK (c^2) (curveCoeffEps c Lambda 0/4) uIn ∧
      T.domainEps = regionIEps uIn (uEps eps) c Lambda eps ∧
      HasCenterData T.domain (phiCenterLog c) T.OmegaSq T.radius T.phi ∧
      HasCenterData T.domainEps (phiCenterLog ((1-eps)*c)) T.OmegaEpsSq T.radiusEps T.phiEps)
    (hRR63C : ∃ B > 0,
      ∀ uIn (hu : uIn ∈ Ico (-uRR) (0 : ℝ)),
      ∀ eps (he : eps ∈ Ioo (0 : ℝ) (min epsRR (eps1 uIn))),
      let T := S uIn hu eps he
      let D := T.domainEps
      let g := fun q => T.OmegaSq q/partialV T.domain T.radius q
      let ge := fun q => T.OmegaEpsSq q/partialV D T.radiusEps q
      let f := scalarDifference T.phi T.phiEps eps
      let dr := radiusDifference T.radius T.radiusEps
      let dl := logarithmicGammaDifference g ge eps
      let alpha := c^2*(c^2+1)
      ∀ p ∈ D,
        deltaEnergy D f (uEps eps) p ≤
          B*eps^2*T.radius p*|p.1|^(2-alpha+alpha*(1-c^2)/c^2-4*theta) ∧
        |dl p| ≤ B*eps*|p.1|^(2-alpha-4*theta) ∧
        |partialV D dr p| ≤ B*eps*(T.radius p)^2*|p.1/p.2|^(c^2+theta) ∧
        |partialU D dr p| ≤ B*eps*T.radius p*|p.1| ∧
        |dr p| ≤ B*eps*(T.radius p)^2*|p.1|) :
    ∃ C > 0, ∃ C2 > 0,
      ∀ uIn (hu : uIn ∈ Ico (-uRR) (0 : ℝ)), |uIn|^(2-c^2*(c^2+1)) ≤ 1/(2*C2) →
      ∀ eps (he : eps ∈ Ioo (0 : ℝ) (min epsRR (eps1 uIn))),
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
  obtain ⟨K,hK,UM,hUM,hUMRR,HM⟩ := rr63Db_mixed_of_fullC hn hLambda hc ht huRR S hData hRR63C
  have hLift (uIn : ℝ) (hu : uIn ∈ Ico (-UM) (0 : ℝ)) : uIn ∈ Ico (-uRR) (0 : ℝ) :=
    ⟨by linarith only [hu.1,hUMRR],hu.2⟩
  let SM := fun uIn (hu : uIn ∈ Ico (-UM) (0 : ℝ)) eps
      (he : eps ∈ Ioo (0 : ℝ) (min epsRR (eps1 uIn))) => S uIn (hLift uIn hu) eps he
  have hDataM : ∀ uIn (hu : uIn ∈ Ico (-UM) (0 : ℝ)),
      ∀ eps (he : eps ∈ Ioo (0 : ℝ) (min epsRR (eps1 uIn))),
      let T := SM uIn hu eps he
      T.domain = regionK (c^2) (curveCoeffEps c Lambda 0/4) uIn ∧
      T.domainEps = regionIEps uIn (uEps eps) c Lambda eps ∧
      HasCenterData T.domain (phiCenterLog c) T.OmegaSq T.radius T.phi ∧
      HasCenterData T.domainEps (phiCenterLog ((1-eps)*c)) T.OmegaEpsSq T.radiusEps T.phiEps := by
    intro uIn hu eps he
    exact hData uIn (hLift uIn hu) eps he
  obtain ⟨C,hC,U,hU,hUUM,H⟩ := rr63Dc2I2_fullFromMixed hn hLambda hc ht hUM SM hDataM
    ⟨K,hK,fun uIn hu eps he => HM uIn (hLift uIn hu) hu eps he⟩
  obtain ⟨hc0,hc1⟩ := RrChainA.rrP_sourceParameterBounds hn hc
  have ha : 0 < 2-c^2*(c^2+1) := by
    nlinarith only [mul_pos (sub_pos.mpr hc1) (show 0 < c^2+2 by positivity)]
  obtain ⟨C2,hC2,Hcut⟩ := rr63Dc2I2_thresholdOfCutoff hU ha
  refine ⟨C,hC,C2,hC2,?_⟩
  intro uIn hu hsmall eps he T D f Z p hp
  have hcut : |uIn| ≤ U := (Hcut uIn).mp hsmall
  have huU : uIn ∈ Ico (-U) 0 :=
    ⟨by rw [abs_of_neg hu.2] at hcut; linarith only [hcut],hu.2⟩
  have huM : uIn ∈ Ico (-UM) 0 := ⟨by linarith only [huU.1,hUUM],hu.2⟩
  exact H uIn huM huU eps he p hp


end CriticalCollapse.RrChainB
