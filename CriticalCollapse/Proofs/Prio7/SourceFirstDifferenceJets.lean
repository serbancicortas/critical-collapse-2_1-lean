module

public import CriticalCollapse.Proofs.Prio7.SourceDifferenceValue
public import CriticalCollapse.Proofs.Prio7.SourceOutgoingPotential
public import CriticalCollapse.Proofs.Prio7.DifferenceFirstTransport
public import CriticalCollapse.Proofs.Prio7.DifferenceFirstWave
public import CriticalCollapse.Proofs.Prio7.DifferenceFirstForcing
public import CriticalCollapse.Proofs.Prio7.NormalizedBackground

@[expose] public section
namespace CriticalCollapse.Prio7
open Set DoubleNull NCData RiEps Elem GammaCe Ri211 RrChainB

/-- Graph node RR-63-DB (RR-63D-64C1 §1.4).
The D1u and D1v estimates at positive-radius points of the full
standing source domain, on a common cutoff. The forcing is obtained
from the complete C comparison, before the weighted transport. -/
theorem rr63Db_sourceFirstDifferenceJets {n : ℕ} {L theta : ℝ}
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
      let f := scalarDifference S.phi S.phiEps eps
      let δ := (1-c^2)*(3+2*c^2)/2-4*theta
      ∀ p ∈ D, p.1 < p.2 →
        |partialU D f p| ≤ C*eps*|p.1|^δ ∧
        |partialV D f p| ≤ C*eps*(|p.1|^(c^2+1)*|p.2|^(-c^2)*|p.1/p.2|^theta+|p.1|^δ) := by
  obtain ⟨_,_,_,_,UM,hUM,hUM1,eM,heM,heM16,heMP,HM⟩ := rr63Dc2_sourceOutgoingPotential hn hL ht
  obtain ⟨BC,hBC,UC,hUC,eC,heC,HC⟩ := rr63C_sourceContract hn hL ht
  obtain ⟨BG,hBG,UG,hUG,_,eG,heG,_,_,HG⟩ := rr63Dc2_sourceOutgoingGammaBounds hn hL ht
  obtain ⟨BF,hBF,UF,hUF,_,HF⟩ := rr63Dc2_sourceNormalizedScalarBounds hn hL
  obtain ⟨BR,hBR,UR,hUR,_,HR⟩ := rr63Dc2_sourceBackgroundBounds hn hL
  obtain ⟨UI,hUI,_,HI⟩ := rr63Dc2_sourceIntrinsicWeights hn hL
  obtain ⟨E,hE,UD,hUD,eD,heD,HD⟩ := rr63Db_sourceDifferenceValue hn hL ht
  let U := min UM (min UC (min UG (min UF (min UR (min UI UD)))))
  let e := min eM (min eC (min eG eD))
  have hU : U ≤ UM ∧ U ≤ UC ∧ U ≤ UG ∧ U ≤ UF ∧ U ≤ UR ∧ U ≤ UI ∧ U ≤ UD := by
    exact ⟨min_le_left _ _,
      (min_le_right _ _).trans (min_le_left _ _),
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)),
      (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))),
      (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_left _ _)))),
      (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))),
      (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))))⟩
  obtain ⟨hUM',hUC',hUG',hUF',hUR',hUI',hUD'⟩ := hU
  have heM' : e ≤ eM := min_le_left _ _
  have heC' : e ≤ eC := (min_le_right _ _).trans (min_le_left _ _)
  have heG' : e ≤ eG := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have heD' : e ≤ eD := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have he16 := heM'.trans heM16
  have heP := heM'.trans heMP
  let A := 12*BC*BF
  let M := 9*BG
  let B := (3*E)*(|L| *M+1)/4
  let C := 1+2*(n:ℝ)*A+8*B+3*E/2+A
  have hBF0 : 0 ≤ BF := zero_le_one.trans hBF
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C,hC,U,lt_min hUM (lt_min hUC (lt_min hUG
    (lt_min hUF (lt_min hUR (lt_min hUI hUD))))),e,lt_min heM (lt_min heC (lt_min heG heD)),?_⟩
  intro c hc uIn hu eps he S hdomB hdomE hdB hdE D f δ p hp hlt
  have he0 : 0 ≤ eps := he.1.le
  have liftU {Z : ℝ} (h : U ≤ Z) : uIn ∈ Ico (-Z) (0:ℝ) :=
    ⟨(neg_le_neg h).trans hu.1,hu.2⟩
  have liftE {Z : ℝ} (h : e ≤ Z) : eps ∈ Ioo (0:ℝ) (min Z (eps1 uIn)) :=
    ⟨he.1,lt_min (he.2.trans_le ((min_le_left _ _).trans h)) (he.2.trans_le (min_le_right _ _))⟩
  have hPot := HM c hc uIn (liftU hUM') eps (liftE heM') S hdomB hdomE hdB hdE
  obtain ⟨hsub,hclos,hGeom⟩ := hPot
  have hs := Model2.isDoubleNullSolution_mono S.solution hsub S.solutionEps.2.1
  have hrows := HC c hc uIn (liftU hUC') eps (liftE heC') S hdomB hdomE hdB hdE
  have hgamma := HG c hc uIn (liftU hUG') eps (liftE heG') S hdomB hdomE hdB hdE
  have hscalar := HF U e hUF' he16 heP c hc uIn hu eps he S hdomB hdomE hdB
  have hbackground := HR U e hUR' he16 heP c hc uIn hu eps he S hdomB hdomE hdB
  have hIntrinsic := HI U e hUI' he16 heP c hc uIn hu eps he S hdomB hdomE hdB
  have hValue := HD c hc uIn (liftU hUD') eps (liftE heD') S hdomB hdomE hdB hdE
  have he16' := (liftE he16).2.le.trans (min_le_left _ _)
  obtain ⟨hc0,hc1⟩ := RrChainA.rrP_sourceParameterBounds hn hc
  have hce : cEps c eps ≠ 0 := sq_pos_iff.mp
    (by linarith only [(Rrx294.rrP_parameterShifts hc0 hc1 he.1.le he16').2.2.2.1])
  have hK : 0 < curveCoeffEps c L 0/4 :=
    div_pos (RrChainA.rrP_curveCoefficient_pos hL) (by norm_num)
  have hGapE := rr63B_epsilonRadiusLower hK hL.le hce (uEps_neg he.1) S hdomB hdomE rfl hdB hdE
  have ht' : theta ≤ (1-c^2)/20 := by
    have heq : 1/(40*(n:ℝ)) = (1-c^2)/20 := by rw [hc]; field_simp; ring
    exact ht.2.trans_eq heq
  let d := c^2+theta
  let δ₀ := (1-c^2)*(3+2*c^2)/2-2*theta
  have hd : d ∈ Ico (0:ℝ) 1 := ⟨by dsimp [d]; positivity [ht.1],
    by dsimp [d]; linarith only [hc1,ht']⟩
  have hδ : 0 ≤ δ₀ := by
    dsimp [δ₀]
    nlinarith only [hc0,hc1,ht',mul_nonneg (sub_nonneg.mpr hc1.le) (sq_nonneg c)]
  have hδ1 : δ₀ ≤ 1 := by
    dsimp [δ₀]
    nlinarith only [hc0,hc1,ht.1,sq_nonneg (1-c^2)]
  have hVBound (q : ℝ × ℝ) (hq : q ∈ D) : |f q| ≤ 3*E*eps*S.radiusEps q*|q.1|^δ₀ := by
    have hb := (hGeom q hq).2.2.1
    have hrb : S.radius q ≤ 3*S.radiusEps q := by linarith only [hb]
    calc
      _ ≤ E*eps*S.radius q*|q.1|^δ₀ := hValue q hq
      _ ≤ E*eps*(3*S.radiusEps q)*|q.1|^δ₀ := by gcongr
      _ = _ := by ring
  have hWave (q : ℝ × ℝ) (hq : q ∈ D) (hqlt : q.1 < q.2) :
      |partialU D (partialV D (fun z => Real.sqrt (S.radiusEps z)*f z)) q| ≤
        (A/2)*eps*Real.sqrt (S.radiusEps q)*(|q.1| /|q.2|)^d+
          B*eps*|q.1|^δ₀/Real.sqrt (S.radiusEps q) := by
    let X := |q.1/q.2|
    obtain ⟨hV,hgap,hlo,hhi,hVj,hUj,_,_,_⟩ := hGeom q hq
    have hρ : 0 < S.radius q := lt_of_lt_of_le (by linarith only [hqlt]) hgap
    have hR : 0 < S.radiusEps q := lt_of_lt_of_le (by positivity) hlo
    have hrb : S.radius q ≤ 3*S.radiusEps q := by linarith only [hlo]
    have hU0 := hqlt.trans hV
    have hAbs : |q.2| ≤ |q.1| := by rw [abs_of_neg hU0,abs_of_neg hV]; linarith only [hqlt]
    obtain ⟨_,_,_,_,_,hρU,_⟩ := hbackground q hq
    obtain ⟨_,_,hRV,hRU,hR0⟩ := hrows q hq
    obtain ⟨a,b,m,_,_⟩ := hscalar q hq hρ
    have hForce : |scalarDifferenceForcing D S.radius S.radiusEps S.phi eps q| ≤
        A*eps*S.radiusEps q*X^d := by
      have h := rr63Db_firstForcingMajorant hρ (abs_pos.mpr hU0.ne) (abs_pos.mpr hV.ne) hAbs hρU
        (show 1/2 ≤ d by dsimp [d]; linarith only [hc0,ht.1]) he.1.le hBF0 hBC.le
        hR0 hRU (by simpa only [abs_div] using hRV) a
        (by simpa only [abs_div] using b) (by simpa only [abs_div] using m)
      change |scalarDifferenceForcing D S.radius S.radiusEps S.phi eps q| ≤ _ at h
      calc
        _ ≤ (4*BC*BF)*eps*S.radius q*X^d := by simpa only [abs_div,X] using h
        _ ≤ (4*BC*BF)*eps*(3*S.radiusEps q)*X^d := by gcongr
        _ = _ := by dsimp [A]; ring
    have hLapse : |S.OmegaEpsSq q| ≤ BG*X^(c^2) := by
      have hv : 0 < partialV D S.radiusEps q := (by norm_num : (0:ℝ) < 1/4).trans_le hVj.1
      have h := (hgamma q hq).1
      change |S.OmegaEpsSq q/partialV D S.radiusEps q| ≤ _ at h
      rw [abs_div,abs_of_pos hv,div_le_iff₀ hv] at h
      exact h.trans (mul_le_of_le_one_right (by positivity) (hVj.2.trans (by norm_num)))
    have hSmall : (S.radiusEps q)^2*S.OmegaEpsSq q ≤ M := by
      calc
        _ ≤ (3*S.radius q)^2*(BG*X^(c^2)) := by
          apply mul_le_mul (pow_le_pow_left₀ hR.le hhi 2) ((le_abs_self _).trans hLapse)
          · exact (S.solutionEps.2.2.2.2.2.1 q hq).le
          · positivity
        _ = 9*BG*((S.radius q)^2*X^(c^2)) := by ring
        _ ≤ M := by dsimp [M]; simpa only [mul_one] using
          mul_le_mul_of_nonneg_left (hIntrinsic q hq).1 (show 0 ≤ 9*BG by positivity)
    have hUj' : |partialU D S.radiusEps q| ≤ 1 := abs_le.mpr
      (by constructor <;> linarith only [hUj.1,hUj.2])
    have hVj' : |partialV D S.radiusEps q| ≤ 1 := abs_le.mpr
      (by constructor <;> linarith only [hVj.1,hVj.2])
    have h := rr63Db_weightedFirstWaveBound hs S.solutionEps hq hR he.1.le hA
      (show 0 ≤ 3*E by positivity) hM hForce (hVBound q hq) hSmall hUj' hVj'
    simpa only [abs_div,X,B] using h
  have h := rr63Db_clippedFirstDifferenceJet (d := d) (δ := δ₀)
    (A := A/2*eps) (B := B*eps) (E := 3*E*eps/2) hce he.1 hd hδ
    (by positivity) (by positivity) (by positivity) S hdomE hsub hclos hdE
    (fun q hq => by
      obtain ⟨hv,_,_,_,hVj,hUj,_,_,_⟩ := hGeom q hq
      refine ⟨hv,hUj,hVj,?_⟩
      have hh := hGapE q hq
      have hqR : q ∈ regionIEps uIn (uEps eps) c L eps := hdomE ▸ hq
      linarith only [hh,hqR.2.2.1])
    (fun q hq => (hVBound q hq).trans_eq (by ring)) hWave p hp hlt
  have hpR : p ∈ regionIEps uIn (uEps eps) c L eps := hdomE ▸ hp
  have hu0 := hlt.trans (hGeom p hp).1
  have hU1 : |p.1| ≤ 1 := by
    rw [abs_of_neg hu0]
    linarith only [hpR.1,hu.1,hUM'.trans hUM1]
  have hUpos := abs_pos.mpr hu0.ne
  have hVpos := abs_pos.mpr (hGeom p hp).1.ne
  have hP0 : |p.1| ≤ |p.1|^δ := by
    have hδ' : δ ≤ 1 := by dsimp [δ,δ₀] at *; linarith only [hδ1,ht.1]
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hUpos hU1 hδ'
  have hP1 : |p.1|^δ₀ ≤ |p.1|^δ :=
    Real.rpow_le_rpow_of_exponent_ge hUpos hU1 (by dsimp [δ,δ₀]; linarith only [ht.1])
  have hnR : (4:ℝ) ≤ n := by exact_mod_cast hn
  have hden : 1 ≤ 4*(n:ℝ)*(1-d) := by
    have heq : 2*(n:ℝ)*(1-c^2) = 1 := by rw [hc]; field_simp; ring
    have hθ := mul_le_mul_of_nonneg_right ht' (show 0 ≤ 4*(n:ℝ) by positivity)
    dsimp [d]
    nlinarith only [heq,hθ]
  have hUcoef : (A/2*eps)/(1-d) ≤ (2*(n:ℝ)*A)*eps := by
    apply (div_le_iff₀ (sub_pos.mpr hd.2)).2
    nlinarith only [mul_le_mul_of_nonneg_left hden (show 0 ≤ A/2*eps by positivity)]
  have hUv : 2*(n:ℝ)*A+8*B+3*E/2 ≤ C := by
    dsimp only [C]
    linarith only [hA]
  have hV1 : A/2 ≤ C := by
    dsimp only [C]
    nlinarith only [hA,hB,hE,mul_nonneg (show 0 ≤ (n:ℝ) by positivity) hA]
  have hV2 : 8*B+3*E/2 ≤ C := by
    dsimp only [C]
    nlinarith only [hA,mul_nonneg (show 0 ≤ (n:ℝ) by positivity) hA]
  have hX : (|p.1| /|p.2|)^d*|p.1| = |p.1|^(c^2+1)*|p.2|^(-c^2)*|p.1/p.2|^theta := by
    dsimp only [d]
    rw [Real.rpow_add (div_pos hUpos hVpos),Real.div_rpow hUpos.le hVpos.le,
      abs_div,div_eq_mul_inv,← Real.rpow_neg hVpos.le,Real.rpow_add hUpos,Real.rpow_one]
    ring
  constructor
  · refine h.1.trans ?_
    calc
      _ ≤ ((2*(n:ℝ)*A)*eps)*|p.1|^δ+(8*(B*eps)+3*E*eps/2)*|p.1|^δ :=
        add_le_add (mul_le_mul hUcoef hP0 (abs_nonneg _) (by positivity))
          (mul_le_mul_of_nonneg_left hP1 (by positivity))
      _ = (2*(n:ℝ)*A+8*B+3*E/2)*eps*|p.1|^δ := by ring
      _ ≤ _ := by gcongr
  · refine h.2.trans ?_
    rw [mul_assoc (A/2*eps),hX]
    calc
      _ ≤ C*eps*(|p.1|^(c^2+1)*|p.2|^(-c^2)*|p.1/p.2|^theta)+(C*eps)*|p.1|^δ := by
        apply add_le_add
        · gcongr
        · rw [show 8*(B*eps)+3*E*eps/2 = (8*B+3*E/2)*eps by ring]
          gcongr
      _ = _ := by ring

end CriticalCollapse.Prio7
