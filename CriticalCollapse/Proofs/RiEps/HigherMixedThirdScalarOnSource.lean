module

public import CriticalCollapse.Proofs.RiEps.HigherSecondScalarOnSource
public import CriticalCollapse.Proofs.RiEps.ScalarThirdWeights

@[expose] public section
namespace CriticalCollapse.RiEps
open Set Filter DoubleNull NCData RrChainB Elem GammaCe Ri211
open scoped Topology

/-- Graph node RIE-HU (RIEOPEN-CLOSE §3.4): the mixed third-radius
terms in the scalar transport are bounded by the radius equation
and the first lapse jets. -/
private theorem u4_radiusTerms {D : Set (ℝ × ℝ)} {O r phi : ℝ × ℝ → ℝ} {L : ℝ}
    (hs : IsDoubleNullSolution 3 L D O r phi)
    (hcl : D ⊆ closure (interior D))
    {q : ℝ × ℝ} (hq : q ∈ D) {u v A X M R : ℝ}
    (hu : 0 < u) (hv : 0 < v) (hX : 1 ≤ X) (hYX : u/v ≤ X)
    (hA : 0 ≤ A) (hM : 0 ≤ M) (hR : 0 ≤ R)
    (hr0 : 0 ≤ r q) (hRv : r q ≤ u)
    (hru : |partialU D r q| ≤ 1) (hrv : |partialV D r q| ≤ 1)
    (hOU : |O q| ≤ M*A) (hOu : |partialU D O q| ≤ M*R*A/u)
    (hOv : |partialV D O q| ≤ M*A/v) :
    |partialU D (partialU D (partialV D r)) q| ≤ (|L/2| *(M*R+M))*A ∧
    |partialU D (partialV D (partialV D r)) q| ≤ (2*|L/2| *M)*A*X := by
  have radiusEq : EqOn (partialU D (partialV D r))
      (fun y => (L/2)*(O y*r y)) D := by
    intro y hy
    linarith only [(hs.2.2.2.2.2.2 y hy).2.1]
  constructor
  · rw [(radius_secondU_transport_equation hs hcl hq).1,abs_mul]
    calc
      _ ≤ |L/2| *(|partialU D O q| * r q+|O q| * |partialU D r q|) := by
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
        simpa only [abs_mul,abs_of_nonneg hr0] using abs_add_le
          (partialU D O q*r q) (O q*partialU D r q)
      _ ≤ |L/2| *((M*R*A/u)*u+(M*A)*1) := by gcongr
      _ = _ := by rw [div_mul_cancel₀ _ hu.ne']; ring
  · have he := partialU_partialV_comm (contDiffOn_partialV (n := 2)
        (hs.2.2.2.1.of_le (by norm_num)) hs.2.1) hs.2.1 hq (hcl hq)
    have dr := hs.2.2.2.1.differentiableOn (by norm_num) q hq
    have dO := hs.2.2.1.differentiableOn (by norm_num) q hq
    rw [he,partialV_congr radiusEq hq,
      GT03.partialV_const_mul (g := fun y => O y*r y) (L/2) (hs.2.1 q hq) (dO.mul dr),
      partialV_mul (f := O) (g := r) (hs.2.1 q hq) dO dr,abs_mul]
    calc
      _ ≤ |L/2| *(|partialV D O q| * r q+|O q| * |partialV D r q|) := by
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
        simpa only [abs_mul,abs_of_nonneg hr0] using abs_add_le
          (partialV D O q*r q) (O q*partialV D r q)
      _ ≤ |L/2| *((M*A/v)*u+(M*A)*1) := by gcongr
      _ = |L/2| *((M*A)*(u/v)+M*A) := by ring
      _ ≤ |L/2| *((M*A)*X+(M*A)*X) :=
        mul_le_mul_of_nonneg_left (add_le_add
          (mul_le_mul_of_nonneg_left hYX (mul_nonneg hM hA))
          (le_mul_of_one_le_right (mul_nonneg hM hA) hX)) (abs_nonneg _)
      _ = _ := by ring

/-- Graph node RIE-HU (RIEOPEN-CLOSE §3.4): the second radial
conversion preserves the mixed scalar jet weight. -/
private theorem u4_secondBack_weight {a b x y p Q u v A M N : ℝ} {k : ℕ}
    (hp : 0 < p) (hP : p ≤ 1) (hu : 0 < u) (hv : 0 < v)
    (e1 : x = a/p) (e2 : y = b/p^2-Q*a/p^3)
    (hQ : |Q| ≤ A/v)
    (hx : |x| ≤ M/u^k*(u/v)^(1/2:ℝ))
    (hy : |y| ≤ N/u^(k+1)*(u/v)^(3/2:ℝ)) :
    |b| ≤ (N+A*M)/u^(k+1)*(u/v)^(3/2:ℝ) := by
  have eq : b = p^2*y+Q*x := by
    rw [e1,e2]
    field_simp [hp.ne']
    ring
  have hA0 := (abs_nonneg Q).trans hQ
  have powRatio : (u/v)^(3/2:ℝ) = (u/v)^(1/2:ℝ)*(u/v) := by
    rw [show (3/2:ℝ) = 1/2+1 by norm_num,Real.rpow_add (div_pos hu hv),Real.rpow_one]
  rw [eq]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg (sq_nonneg _)]
  calc
    _ ≤ 1^2*(N/u^(k+1)*(u/v)^(3/2:ℝ))+(A/v)*(M/u^k*(u/v)^(1/2:ℝ)) := by gcongr
    _ = _ := by rw [powRatio,pow_succ]; field_simp [hu.ne',hv.ne']; ring

/-- Graph node RIE-HU (RIEOPEN-CLOSE §3.4, U4): the mixed third
scalar bound on the prescribed epsilon development. The estimate is
obtained off the centre first, then extends by continuity of the
within-domain jet. -/
theorem rieHU_mixedThirdScalar_onSource {n : ℕ} {L eta : ℝ}
    (hn : 4 ≤ n) (hL : L < 0) (heta : eta ∈ Ioc (0:ℝ) 1) :
    ∃ C > 0, ∃ U > 0, ∃ e ∈ Ioc (0:ℝ) (1/16),
      ∀ c : ℝ, c^2 = (2*(n:ℝ)-1)/(2*(n:ℝ)) →
      ∀ uIn ∈ Ico (-U) (0:ℝ),
      ∀ eps ∈ Ioo (0:ℝ) (min e (eps1 uIn)),
      ∀ S : NonCollapsingSolutionData (uEps eps) (vCurveEps c L eps (uEps eps)) eps L,
      S.domain = regionK (c^2) (curveCoeffEps c L 0/4) uIn →
      S.domainEps = regionIEps uIn (uEps eps) c L eps →
      HasCenterData S.domain (phiCenterLog c) S.OmegaSq S.radius S.phi →
      HasCenterData S.domainEps (phiCenterLog (cEps c eps)) S.OmegaEpsSq S.radiusEps S.phiEps →
      let D := S.domainEps
      ∀ p ∈ D,
        |partialU D (partialU D (partialV D S.phiEps)) p| ≤
          C/|p.1|^3*|p.1/p.2|^(3/2:ℝ) := by
  let theta := eta/(40*(n:ℝ))
  have ht : theta ∈ Ioc (0:ℝ) (1/(40*(n:ℝ))) :=
    ⟨div_pos heta.1 (by positivity),div_le_div_of_nonneg_right heta.2 (by positivity)⟩
  obtain ⟨F,hF,UF,hUF,eF,heF,HF⟩ := rieBC3_firstRadialScalar_onSource hn hL ht
  obtain ⟨N,hN,UN,hUN,eN,heN,HN⟩ := rieBC3_oneNullScalar_onSource hn hL heta
  obtain ⟨R,hR,UR,hUR,eR,heR,HR⟩ := rieHU_lapseFirst_radiusSecond_onSource hn hL heta
  obtain ⟨M,hM,UM,hUM,eM,heM,HM⟩ := rr63Dc2_sourceMetricBounds hn hL ht
  obtain ⟨W,hW,HW⟩ := rr63Dc2I2_shiftedSmallWeight hn hL
  obtain ⟨UJ,hUJ,HJ⟩ := rieBC3_exactConversions_onSource hn hL
  obtain ⟨UO,hUO,HO⟩ := epsilonRegion_uniform_order hn hL
  obtain ⟨P,hP,UP,hUP,eP,heP,HP⟩ := rieHU_secondScalar_onSource hn hL heta
  obtain ⟨T,hT,T0,hT0,UT,hUT,eT,heT,HF2⟩ := rieBC3_secondRadialScalar_onSource hn hL heta
  let x := (2*(n:ℝ)-1)/(2*(n:ℝ))
  have hnR : (4:ℝ) ≤ n := by exact_mod_cast hn
  have hx0 : 0 ≤ x := div_nonneg (by linarith only [hnR]) (by positivity)
  have hx1 : x < 1 := (div_lt_one (by positivity)).2 (by linarith)
  have hgap0 : 0 < 2-x*(x+1) := by
    nlinarith only [mul_pos (sub_pos.mpr hx1) (show 0 < x+2 by positivity)]
  obtain ⟨UA,hUA,HA⟩ := LocRi191.improveA3_small_rpow T0 (2-x*(x+1)) hT0.le hgap0
  let U0 := min UF (min UN (min UR (min UM (min UJ (min UO (min UP (min UT UA)))))))
  let e := min eF (min eN (min eR (min eM (min eP eT))))
  let K := 1+F+N+R+M+W+P+T+M*W+M*W*F+M*W*N+|L/2| *(M*R+2*M)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hMW : 0 ≤ M*W := by positivity
  have hMWF : 0 ≤ M*W*F := by positivity
  have hMWN : 0 ≤ M*W*N := by positivity
  have hCoef : 0 ≤ |L/2| *(M*R+2*M) := by positivity
  have hKF : F ≤ K := by dsimp [K]; linarith only [hF,hN,hR,hM,hW,hP,hT,hMW,hMWF,hMWN,hCoef]
  have hKN : N ≤ K := by dsimp [K]; linarith only [hF,hN,hR,hM,hW,hP,hT,hMW,hMWF,hMWN,hCoef]
  have hKR : R ≤ K := by dsimp [K]; linarith only [hF,hN,hR,hM,hW,hP,hT,hMW,hMWF,hMWN,hCoef]
  have hKM : M ≤ K := by dsimp [K]; linarith only [hF,hN,hR,hM,hW,hP,hT,hMW,hMWF,hMWN,hCoef]
  have hK1 : (1:ℝ) ≤ K := by dsimp [K]; linarith only [hF,hN,hR,hM,hW,hP,hT,hMW,hMWF,hMWN,hCoef]
  have hKMw : M*W ≤ K := by dsimp [K]; linarith only [hF,hN,hR,hM,hW,hP,hT,hMWF,hMWN,hCoef]
  have hKW : W ≤ K := by dsimp [K]; linarith only [hF,hN,hR,hM,hW,hP,hT,hMW,hMWF,hMWN,hCoef]
  have hKP : P ≤ K := by dsimp [K]; linarith only [hF,hN,hR,hM,hW,hP,hT,hMW,hMWF,hMWN,hCoef]
  have hKF2 : T+M*W*F ≤ K := by dsimp [K]; linarith only [hF,hN,hR,hM,hW,hP,hT,hMW,hMWF,hMWN,hCoef]
  have hKN2 : N+M*W*N ≤ K := by dsimp [K]; linarith only [hF,hN,hR,hM,hW,hP,hT,hMW,hMWF,hMWN,hCoef]
  have hKrad : |L/2| *(M*R+M) ≤ K := by
    calc
      _ ≤ |L/2| *(M*R+2*M) := by gcongr; linarith
      _ ≤ _ := by dsimp [K]; linarith only [hF,hN,hR,hM,hW,hP,hT,hMW,hMWF,hMWN,hCoef]
  have hKrad' : 2*|L/2| *M ≤ K := by
    calc
      _ = |L/2| *(2*M) := by ring
      _ ≤ |L/2| *(M*R+2*M) := mul_le_mul_of_nonneg_left (by linarith only [mul_nonneg hM.le hR.le]) (abs_nonneg _)
      _ ≤ K := by dsimp [K]; linarith only [hF,hN,hR,hM,hW,hP,hT,hMW,hMWF,hMWN,hCoef]
  obtain ⟨C,hC,HT⟩ := scalarWave_secondU_firstV_weighted K hK
  have he16' : e ≤ 1/16 := (min_le_left _ _).trans heF.2
  refine ⟨C,hC,U0,lt_min hUF (lt_min hUN (lt_min hUR (lt_min hUM
    (lt_min hUJ.1 (lt_min hUO.1 (lt_min hUP (lt_min hUT hUA))))))),
    e,⟨lt_min heF.1 (lt_min heN.1 (lt_min heR.1 (lt_min heM (lt_min heP.1 heT.1)))),he16'⟩,?_⟩
  intro c hc uIn hu eps he S hDB hDE hdB hdE D p hp
  have liftU {Z : ℝ} (h : U0 ≤ Z) : uIn ∈ Ico (-Z) 0 :=
    ⟨(neg_le_neg h).trans hu.1,hu.2⟩
  have liftE {Z : ℝ} (h : e ≤ Z) : eps ∈ Ioo 0 (min Z (eps1 uIn)) :=
    ⟨he.1,lt_min (he.2.trans_le ((min_le_left _ _).trans h)) (he.2.trans_le (min_le_right _ _))⟩
  have he16 : eps ≤ 1/16 := (liftE he16').2.le.trans (min_le_left _ _)
  have huIn1 : -1 ≤ uIn := by
    have hcut := (show U0 ≤ UO by simp [U0,min_le_iff]).trans hUO.2
    linarith only [hu.1,hcut]
  have hcut : |uIn| ≤ 1 := by rw [abs_of_neg hu.2]; linarith only [huIn1]
  have hc0 := (RrChainA.rrP_sourceParameterBounds hn hc).1
  have hce : cEps c eps ≠ 0 := mul_ne_zero (by linarith only [he16])
    (sq_pos_iff.mp (by linarith only [hc0]))
  let j := c^2+theta
  have htheta' : theta ≤ 1/(4*(n:ℝ)) := ht.2.trans (one_div_le_one_div_of_le (by positivity)
    (mul_le_mul_of_nonneg_right (by norm_num : (4:ℝ) ≤ 40) (by positivity)))
  have hj1 : j ≤ 1 := (Prio7.rr63Dc2_subcriticalSourceMargin hn hc htheta').1.le
  have hcj : c^2 ≤ j := le_add_of_nonneg_right ht.1.le
  have hgap : 0 ≤ 2-j*(j+1) := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hj1) (show 0 ≤ j+2 by positivity [ht.1])]
  have hsmall : |uIn|^(2-c^2*(c^2+1)) ≤ 1/(2*T0) := by
    have hU' : U0 ≤ UA := by simp [U0,min_le_iff]
    have huA : |uIn| ≤ UA := by rw [abs_of_neg hu.2]; linarith only [hu.1,hU']
    have hb := HA |uIn| ⟨abs_nonneg _,huA⟩
    rw [hc]
    exact (le_div_iff₀ (show 0 < 2*T0 by positivity)).2 (by nlinarith only [hb])
  have hDE' : D = regionIEps uIn (uEps eps) c L eps := hDE
  have hpR : p ∈ regionIEps uIn (uEps eps) c L eps := hDE' ▸ hp
  have hOrder := HO c hc uIn (liftU (by simp [U0,min_le_iff])) eps (liftE he16')
  have hcl : D ⊆ closure (interior D) := hDE'.symm ▸ hOrder.2.2
  have hF' := HF c hc uIn (liftU (min_le_left _ _)) eps (liftE (min_le_left _ _)) S hDB hDE hdB hdE
  have hN' := HN c hc uIn (liftU (by simp [U0,min_le_iff])) eps (liftE (by simp [e,min_le_iff])) S hDB hDE hdB hdE
  have hR' := HR c hc uIn (liftU (by simp [U0,min_le_iff])) eps (liftE (by simp [e,min_le_iff])) S hDB hDE hdB hdE
  have hM' := HM c hc uIn (liftU (by simp [U0,min_le_iff])) eps (liftE (by simp [e,min_le_iff])) S hDB hDE hdB hdE
  have hJ := HJ c hc uIn (liftU (by simp [U0,min_le_iff])) eps (liftE he16') S hDB hDE hdB hdE
  have hF2 := HF2 c hc uIn (liftU (by simp [U0,min_le_iff])) hsmall eps (liftE (by simp [e,min_le_iff]))
    S hDB hDE hdB hdE
  have hP' := HP c hc uIn (liftU (by simp [U0,min_le_iff])) eps (liftE (by simp [e,min_le_iff]))
    S hDB hDE hdB hdE
  have hS := S.solutionEps
  have huP := hpR.2.1.trans_lt (uEps_neg he.1)
  have hu0 := abs_pos.mpr huP.ne
  have huP1 : |p.1| ≤ 1 := (show |p.1| ≤ |uIn| by
    rw [abs_of_neg huP,abs_of_neg hu.2]; exact neg_le_neg hpR.1).trans hcut
  let u := |p.1|
  let z := vCurveEps c L eps p.1
  have hz0 : z < 0 := vCurveEps_neg c L eps p.1 hL hce huP
  have hz : p.1 < z := hOrder.2.1 p.1 ⟨hpR.1,hpR.2.1⟩
  have hmap (t : ℝ) (ht' : t ∈ Icc p.1 z) : (p.1,t) ∈ D :=
    hDE'.symm ▸ (show (p.1,t) ∈ regionIEps uIn (uEps eps) c L eps from
      ⟨hpR.1,hpR.2.1,ht'.1,ht'.2⟩)
  let G := fun t => |partialU D (partialU D (partialV D S.phiEps)) (p.1,t)|
  let H := fun t => C/u^3*|p.1/t|^(3/2:ℝ)
  have point (v : ℝ) (hv : v ∈ Ioc p.1 z) : G v ≤ H v := by
    have hv0 := hv.2.trans_lt hz0
    have hvA := abs_pos.mpr hv0.ne
    let X := |p.1/v|
    have hX : 1 ≤ X := by
      rw [show X = |p.1|/|v| from abs_div _ _,one_le_div hvA,abs_of_neg huP,abs_of_neg hv0]
      exact neg_le_neg hv.1.le
    have hseg (t : ℝ) (ht' : t ∈ Icc p.1 v) : (p.1,t) ∈ D :=
      hmap t ⟨ht'.1,ht'.2.trans hv.2⟩
    have hdiag := hseg p.1 ⟨le_rfl,hv.1.le⟩
    have hzR := (hdE.1 _ hdiag).2.mpr rfl
    refine HT hS.2.1 hcl (hS.2.2.2.1.of_le (by norm_num)) hS.2.2.2.2.1
      (fun q hq => by linarith only [(hS.2.2.2.2.2.2 q hq).1])
      hv.1 hu0 huP1 hX hseg hzR ?_
    intro t ht'
    let q := (p.1,t)
    have hq : q ∈ D := hseg t ht'
    have hqR : q ∈ regionIEps uIn (uEps eps) c L eps := hDE ▸ hq
    have ht0 := ht'.2.trans_lt hv0
    have htV : 0 < |t| := abs_pos.mpr ht0.ne
    let Y := |p.1/t|
    have hYX : Y ≤ X := by
      rw [show Y = |p.1|/|t| from abs_div _ _,show X = |p.1|/|v| from abs_div _ _]
      apply div_le_div_of_nonneg_left hu0.le hvA
      rw [abs_of_neg ht0,abs_of_neg hv0]
      exact neg_le_neg ht'.2
    have hYX1 := Real.rpow_le_rpow (abs_nonneg _) hYX (by norm_num : 0 ≤ (1/2:ℝ))
    obtain ⟨_,hr,hSlope,hQ,hO,_,hOv,hUV,_,hVV,hB⟩ := hM' q hq
    let A := Y^j
    have hA0 : 0 ≤ A := by dsimp [A]; positivity
    have hYeq : Y = u/|t| := abs_div _ _
    have hYu : 1 ≤ Y := by
      rw [hYeq,one_le_div htV,abs_of_neg ht0]
      change -t ≤ |p.1|
      rw [abs_of_neg huP]
      exact neg_le_neg ht'.1
    have hYpow : Y^(c^2) ≤ A := Real.rpow_le_rpow_of_exponent_le hYu hcj
    have hGain : u^2*A ≤ W := (HW c eps uIn j hc hcj hj1 he.1 he16 huIn1 q hqR u hu0.le le_rfl).trans
      (mul_le_of_le_one_right hW.le (Real.rpow_le_one (abs_nonneg _) hcut hgap))
    let R0 := S.radius q*A
    have hR0 : 0 ≤ R0 := by
      have hr0 := (hdE.1 q hq).1
      have h0 : 0 ≤ S.radius q := by linarith only [hr0,hr]
      dsimp [R0]
      positivity
    have hRgain : R0*u ≤ W := calc
      _ = S.radius q*(u*A) := by dsimp [R0]; ring
      _ ≤ u*(u*A) := mul_le_mul_of_nonneg_right hB (by positivity)
      _ = u^2*A := by ring
      _ ≤ W := hGain
    have hruv : |partialU D (partialV D S.radiusEps) q| ≤ K*R0 := by
      refine hUV.trans ?_
      change M*S.radius q*Y^(c^2) ≤ K*R0
      have hs : 0 ≤ S.radius q := by
        have hh := (hdE.1 q hq).1
        linarith only [hh,hr]
      dsimp only [R0]
      rw [mul_assoc]
      gcongr
    have hQQ : |partialV D (partialV D S.radiusEps) q| ≤ M*W/|t| := by
      change _ ≤ M*S.radius q*Y^(c^2+1+theta) at hVV
      rw [show c^2+1+theta = j+1 by dsimp [j]; ring,
        Real.rpow_add (zero_lt_one.trans_le hYu),Real.rpow_one] at hVV
      calc
        _ ≤ M*S.radius q*(A*Y) := hVV
        _ = M*(R0*u)/|t| := by rw [hYeq]; dsimp [R0]; ring
        _ ≤ _ := by gcongr
    have hqabs : |partialU D S.radiusEps q| ≤ K := by
      have hsign : partialU D S.radiusEps q ≤ 0 := by linarith only [hQ.1]
      rw [abs_of_nonpos hsign]
      exact hQ.2.trans ((by norm_num : (3:ℝ)/4 ≤ 1).trans hK1)
    have hfJ := (hJ.2.2.1 S.phiEps (by simp)).2 q hq
    have hnJ := hJ.2.2.2 q hq
    have hP0 : 0 < partialV D S.radiusEps q := (by norm_num : (0:ℝ) < 1/4).trans_le hSlope.1
    have hP1 : partialV D S.radiusEps q ≤ 1 := hSlope.2.trans (by norm_num)
    obtain ⟨hNu,hNuv,_⟩ := hN' q hq
    rw [hnJ.1] at hNu
    have scalarWeight : |q.1*q.2|^(-1/2:ℝ) = 1/|p.1| *Y^(1/2:ℝ) := by
      rw [abs_mul,show Y = |p.1|/|t| from abs_div _ _,Real.div_rpow hu0.le htV.le,
        Real.mul_rpow hu0.le htV.le,show (-1/2:ℝ) = -(1/2:ℝ) by ring,
        Real.rpow_neg hu0.le,Real.rpow_neg htV.le]
      have hPow : (|p.1|^(1/2:ℝ))^2 = |p.1| := by
        rw [← Real.rpow_mul_natCast hu0.le]
        norm_num
      field_simp [hu0.ne',(Real.rpow_pos_of_pos hu0 (1/2:ℝ)).ne',
        (Real.rpow_pos_of_pos htV (1/2:ℝ)).ne']
      ring_nf
      rw [hPow]
    have hVb := (hF' q hq).trans_eq (show F*|q.1*q.2|^(-1/2:ℝ) =
      F/|p.1| *Y^(1/2:ℝ) by rw [scalarWeight]; ring)
    have hVb' : |partialV D S.phiEps q| ≤ F/|p.1| *Y^(1/2:ℝ) := by
      rw [hfJ.2.1,abs_div,abs_of_pos hP0] at hVb
      exact ((div_le_iff₀ hP0).mp hVb).trans (mul_le_of_le_one_right (by positivity) hP1)
    have hMixed : |partialU D (partialV D S.phiEps) q| ≤ N/|p.1|^2*Y^(1/2:ℝ) := by
      rw [hnJ.2.1,abs_div,abs_of_pos hP0] at hNuv
      rw [partialU_partialV_comm (hS.2.2.2.2.1.of_le (by norm_num)) hS.2.1 hq (hcl hq)]
      exact ((div_le_iff₀ hP0).mp hNuv).trans (mul_le_of_le_one_right (by positivity) hP1)
    have hRv : S.radiusEps q ≤ u := by
      have hseg' (w : ℝ) (hw : w ∈ Icc p.1 t) : (p.1,w) ∈ D :=
        hseg w ⟨hw.1,hw.2.trans ht'.2⟩
      have hh := (Prio7.r63b5_radiusFromOutgoing hS.2.1
        (hS.2.2.2.1.of_le (by norm_num)) ht'.1 hseg' hzR
        (fun w hw => (hM' _ (hseg' w hw)).2.2.1)).2
      change S.radiusEps q ≤ (3/4)*(t-p.1) at hh
      change S.radiusEps q ≤ |p.1|
      rw [abs_of_neg huP]
      linarith only [hh,ht0,huP]
    have hOu : |partialU D S.OmegaEpsSq q| ≤ M*R*A/u := by
      have hpos := hS.2.2.2.2.2.1 q hq
      have heq := (squaredLapse_pureU_jets hS.2.1 (hS.2.2.1.of_le (by norm_num))
        hS.2.2.2.2.2.1 hq).1
      rw [heq,abs_mul]
      calc
        _ ≤ (M*Y^(c^2))*(R/u) := mul_le_mul hO (hR' q hq).1 (abs_nonneg _) (by positivity)
        _ ≤ (M*A)*(R/u) := by gcongr
        _ = _ := by ring
    have hOU : |S.OmegaEpsSq q| ≤ M*A := hO.trans (mul_le_mul_of_nonneg_left hYpow hM.le)
    have hru1 : |partialU D S.radiusEps q| ≤ 1 := by
      rw [abs_of_nonpos (by linarith only [hQ.1])]
      exact hQ.2.trans (by norm_num)
    have hOv' : |partialV D S.OmegaEpsSq q| ≤ M*A/|t| := by
      have h := hOv
      change _ ≤ M/|t| *Y^(c^2)*Y^theta at h
      rw [mul_assoc,← Real.rpow_add (zero_lt_one.trans_le hYu)] at h
      exact h.trans_eq (by dsimp [A,j]; ring)
    have rTerms := u4_radiusTerms hS hcl hq hu0 htV hX (hYeq ▸ hYX)
      hA0 hM.le hR.le (hdE.1 q hq).1 hRv hru1
      (by rwa [abs_of_pos hP0]) hOU hOu hOv'
    have hruuv : |partialU D (partialU D (partialV D S.radiusEps)) q| ≤ K*A :=
      rTerms.1.trans (mul_le_mul_of_nonneg_right hKrad hA0)
    have hruvv : |partialU D (partialV D (partialV D S.radiusEps)) q| ≤ K*A*X :=
      rTerms.2.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hKrad' hA0) (zero_le_one.trans hX))
    have hYX3 := Real.rpow_le_rpow (abs_nonneg _) hYX (by norm_num : 0 ≤ (3/2:ℝ))
    have hpow : Y^(3/2:ℝ) = Y^(1/2:ℝ)*Y := by
      rw [show (3/2:ℝ) = 1/2+1 by norm_num,Real.rpow_add (zero_lt_one.trans_le hYu),Real.rpow_one]
    have hV2b : |partialV (Gt36.bondiMap S.radiusEps '' D)
      (partialV (Gt36.bondiMap S.radiusEps '' D)
        (fun y => S.phiEps (Function.invFunOn (Gt36.bondiMap S.radiusEps) D y)))
        (Gt36.bondiMap S.radiusEps q)| ≤ T/u^2*Y^(3/2:ℝ) := by
      refine (hF2 q hq).trans_eq ?_
      change T*(u^(-(1:ℝ)/2)*|t|^(-(3:ℝ)/2)) = _
      have hu' : 0 < u := hu0
      have h1 : u^(-(1:ℝ)/2)*|t|^(-(1:ℝ)/2) = 1/u*Y^(1/2:ℝ) := by
        rw [abs_mul,Real.mul_rpow hu0.le htV.le] at scalarWeight
        exact scalarWeight
      calc
        _ = T*(u^(-(1:ℝ)/2)*|t|^(-(1:ℝ)/2))/|t| := by
          have he : |t|^(-(3:ℝ)/2) = |t|^(-(1:ℝ)/2)/|t| := by
            rw [← Real.rpow_sub_one htV.ne']
            congr 1
            ring
          rw [he]
          ring
        _ = _ := by
          rw [h1,hpow,hYeq]
          field_simp [hu'.ne',htV.ne']
    have hVb0 := (hF' q hq).trans_eq (show F*|q.1*q.2|^(-1/2:ℝ) =
      F/u*Y^(1/2:ℝ) by rw [scalarWeight]; ring)
    have hPhi2 : |partialV D (partialV D S.phiEps) q| ≤ (T+M*W*F)/u^2*Y^(3/2:ℝ) := by
      have hpX := hVb0
      have hpY := hV2b
      rw [hYeq] at hpX hpY ⊢
      simpa only [pow_one, Nat.reduceAdd] using
        u4_secondBack_weight (k := 1) hP0 hP1 hu0 htV hfJ.2.1 hfJ.2.2.1 hQQ (by simpa only [pow_one] using hpX) hpY
    have hComm := Calc.iterate_partialV_partialU_comm hS.2.1 hcl 2 hS.2.2.2.2.1 hq
    change partialV D (partialV D (partialU D S.phiEps)) q =
      partialU D (partialV D (partialV D S.phiEps)) q at hComm
    have hNuv0 := (hN' q hq).2.1
    have hNuvv0 := (hN' q hq).2.2
    have hPhiUVV : |partialU D (partialV D (partialV D S.phiEps)) q| ≤
        (N+M*W*N)/u^3*Y^(3/2:ℝ) := by
      rw [← hComm,hYeq]
      have hpX := hNuv0
      have hpY := hNuvv0
      change _ ≤ N/u^2*Y^(1/2:ℝ) at hpX
      change _ ≤ N/u^3*Y^(3/2:ℝ) at hpY
      rw [hYeq] at hpX hpY
      exact u4_secondBack_weight (k := 2) hP0 hP1 hu0 htV hnJ.2.1 hnJ.2.2 hQQ hpX hpY
    have hrvv : |partialV D (partialV D S.radiusEps) q| ≤ K/u*X := by
      have hu' : 0 < u := hu0
      calc
        _ ≤ M*W/|t| := hQQ
        _ = (M*W)/u*Y := by rw [hYeq]; field_simp [hu'.ne',htV.ne']
        _ ≤ _ := mul_le_mul (div_le_div_of_nonneg_right hKMw hu'.le)
          hYX (abs_nonneg _) (by positivity)
    have halfWeight {B0 : ℝ} {k : ℕ} (hB0 : B0 ≤ K) (hpos : 0 ≤ B0) :
        B0/u^k*Y^(1/2:ℝ) ≤ K/u^k*X^(1/2:ℝ) :=
      mul_le_mul (div_le_div_of_nonneg_right hB0 (pow_nonneg hu0.le _)) hYX1
        (by positivity) (by positivity)
    have threeHalfWeight {B0 : ℝ} {k : ℕ} (hB0 : B0 ≤ K) (hpos : 0 ≤ B0) :
        B0/u^k*Y^(3/2:ℝ) ≤ K/u^k*X^(3/2:ℝ) :=
      mul_le_mul (div_le_div_of_nonneg_right hB0 (pow_nonneg hu0.le _)) hYX3
        (by positivity) (by positivity)
    have hA' : A*u^2 ≤ K*X^(1/2:ℝ) := by
      rw [mul_comm A]
      exact hGain.trans (hKW.trans (le_mul_of_one_le_right hK (Real.one_le_rpow hX (by norm_num))))
    have hV' := hVb'.trans (by simpa only [pow_one] using halfWeight (k := 1) hKF hF.le)
    have hU' := hNu.trans (div_le_div_of_nonneg_right hKN hu0.le)
    have hUV' := hMixed.trans (halfWeight (k := 2) hKN hN.le)
    have hUU' := (hP' q hq).1.trans (halfWeight (k := 2) hKP hP.le)
    have hVV' := hPhi2.trans (threeHalfWeight (k := 2) hKF2 (by positivity))
    have hUVV' := hPhiUVV.trans (threeHalfWeight (k := 3) hKN2 (by positivity))
    have hRUU := (hR' q hq).2.trans ((mul_le_mul_of_nonneg_left (min_le_right _ _) hR.le).trans
      (mul_le_mul_of_nonneg_right hKR hu0.le))
    exact ⟨hSlope.1,hqabs,hRUU,R0,A,hRgain.trans hKW,hA',
      hruv,hruuv,hruvv,hrvv,hU',hV',hUV',hVV',hUVV',hUU'⟩
  rcases eq_or_lt_of_le hpR.2.2.1 with hDiag | hOff
  · have hcD := hS.2.1
    have hFun : ContinuousOn G (Icc p.1 z) :=
      ((contDiffOn_partialU (n := 0) (contDiffOn_partialU (n := 1)
        (contDiffOn_partialV (n := 2) hS.2.2.2.2.1 hcD) hcD) hcD).continuousOn.abs.comp
        (by fun_prop) hmap)
    have hW : ContinuousOn H (Icc p.1 z) := by
      have h0 : ContinuousOn (fun t : ℝ => p.1/t) (Icc p.1 z) :=
        continuousOn_const.div continuousOn_id (fun t ht' => (ht'.2.trans_lt hz0).ne)
      exact continuousOn_const.mul (h0.abs.rpow_const (fun t ht' => Or.inr (by norm_num)))
    have hclose : p.1 ∈ closure (Ioo p.1 z) := by rw [closure_Ioo hz.ne]; exact ⟨le_rfl,hz.le⟩
    let : NeBot (𝓝[Ioo p.1 z] p.1) := mem_closure_iff_nhdsWithin_neBot.mp hclose
    have hh := le_of_tendsto_of_tendsto
      ((hFun p.1 ⟨le_rfl,hz.le⟩).mono Ioo_subset_Icc_self)
      ((hW p.1 ⟨le_rfl,hz.le⟩).mono Ioo_subset_Icc_self)
      (eventually_mem_nhdsWithin.mono (fun t ht' => point t ⟨ht'.1,ht'.2.le⟩))
    have ep : (p.1,p.1) = p := Prod.ext rfl hDiag
    change |partialU D (partialU D (partialV D S.phiEps)) (p.1,p.1)| ≤ C/u^3*|p.1/p.1|^(3/2:ℝ) at hh
    rw [ep] at hh
    simpa only [u,hDiag] using hh
  · simpa only [G,H,Prod.eta] using point p.2 ⟨hOff,hpR.2.2.2⟩

end CriticalCollapse.RiEps
