module

public import CriticalCollapse.Proofs.RiEps.BondiSecondScalarOnSource
public import CriticalCollapse.Proofs.RiEps.GammaTransport
public import CriticalCollapse.Proofs.LocRi191.RegionPast

@[expose] public section
namespace CriticalCollapse.RiEps

open Set DoubleNull NCData GammaCe Ri211 Elem

/-- Graph node RIE-BC3 (RIEPS-CLOSE §5.3): the low radial gamma and
gammabar jets on a Bondi image. The identities use only two radial
scalar jets and the Raychaudhuri and mixed-radius equations. -/
private theorem radialGammaLow
    {B : Set (ℝ × ℝ)} {g gb f : ℝ × ℝ → ℝ} {L : ℝ}
    (hB : UniqueDiffOn ℝ B) (hg : ContDiffOn ℝ 2 g B)
    (hf : ContDiffOn ℝ 2 f B)
    (hG : EqOn (partialV B g) (fun q => g q*(q.2*(partialV B f q)^2)) B)
    (hBar : EqOn (partialV B gb) (fun q => -L*(g q*q.2)) B)
    {p : ℝ × ℝ} (hp : p ∈ B) :
    let S := p.2*(partialV B f p)^2
    let T := (partialV B f p)^2+2*p.2*partialV B f p*partialV B (partialV B f) p
    partialV B (partialV B g) p = g p*(S^2+T) ∧
    partialV B (partialV B gb) p = -L*(partialV B g p*p.2+g p) ∧
    partialV B (partialV B (partialV B gb)) p =
      -L*(partialV B (partialV B g) p*p.2+2*partialV B g p) := by
  intro S T
  let rho : ℝ × ℝ → ℝ := Prod.snd
  have dr (q : ℝ × ℝ) : DifferentiableWithinAt ℝ rho B q :=
    differentiable_snd.differentiableAt.differentiableWithinAt
  have er (q : ℝ × ℝ) (hq : q ∈ B) : partialV B rho q = 1 := by
    exact partialV_eq_of_hasFDerivWithinAt
      (hasFDerivAt_snd (𝕜 := ℝ) (p := q)).hasFDerivWithinAt (hB q hq)
  have dg (q : ℝ × ℝ) (hq : q ∈ B) := hg.differentiableOn (by norm_num) q hq
  have hfv := contDiffOn_partialV (n := 1) hf hB
  have hfirstBar : EqOn (partialV B (partialV B gb))
      (fun q => -L*(partialV B g q*rho q+g q)) B := by
    intro q hq
    rw [partialV_congr hBar hq,GT03.partialV_const_mul (g := fun z => g z*z.2) (-L) (hB q hq) ((dg q hq).mul (dr q)),
      partialV_mul (f := g) (g := Prod.snd) (hB q hq) (dg q hq) (dr q),er q hq,mul_one]
  refine ⟨?_,hfirstBar hp,?_⟩
  · have dfv := hfv.differentiableOn (by norm_num) p hp
    change partialV B (partialV B g) p = _
    rw [partialV_congr hG hp,partialV_mul (f := g) (g := fun z => z.2*(partialV B f z)^2)
        (hB p hp) (dg p hp) ((dr p).mul (dfv.pow 2)),
      partialV_mul (f := Prod.snd) (g := fun z => (partialV B f z)^2)
        (hB p hp) (dr p) (dfv.pow 2),partialV_sq (hB p hp) dfv,er p hp,hG hp]
    dsimp [S,T,rho]
    ring
  · have dgv := differentiableWithinAt_partialV hg hB hp
    rw [partialV_congr hfirstBar hp,
      GT03.partialV_const_mul (g := fun z => partialV B g z*rho z+g z)
        (-L) (hB p hp) ((dgv.mul (dr p)).add (dg p hp)),
      partialV_add (f := fun z => partialV B g z*rho z) (g := g)
        (hB p hp) (dgv.mul (dr p)) (dg p hp),
      partialV_mul (f := partialV B g) (g := rho) (hB p hp) dgv (dr p),er p hp]
    dsimp [rho]
    ring

/-- Graph node RIE-BC3 (RIEPS-CLOSE §5.3): two radial gamma
weights and all three radial gammabar weights follow directly from
the lower scalar weights on the same Bondi image. -/
private theorem radialGammaLow_weight (K : ℝ) (hK : 0 < K) (L : ℝ) :
    ∃ C > 0, ∀ {B : Set (ℝ × ℝ)} {g gb f : ℝ × ℝ → ℝ},
      UniqueDiffOn ℝ B → ContDiffOn ℝ 2 g B → ContDiffOn ℝ 2 f B →
      EqOn (partialV B g) (fun q => g q*(q.2*(partialV B f q)^2)) B →
      EqOn (partialV B gb) (fun q => -L*(g q*q.2)) B →
      ∀ {p : ℝ × ℝ}, p ∈ B → ∀ {u v w : ℝ}, 0 < u → 0 < v → v ≤ u →
      0 ≤ p.2 → p.2 ≤ u → 0 ≤ w → |g p| ≤ K*w →
      |partialV B f p| ≤ K*(u*v)^(-1/2:ℝ) →
      |partialV B (partialV B f) p| ≤ K*(u*v)^(-1/2:ℝ)/v →
      |partialV B g p| ≤ C*w/v ∧
      |partialV B (partialV B g) p| ≤ C*w/v^2 ∧
      |partialV B gb p| ≤ C*w*u ∧
      |partialV B (partialV B gb) p| ≤ C*w*u/v ∧
      |partialV B (partialV B (partialV B gb)) p| ≤ C*w*u/v^2 := by
  let A := K^3
  let E := K*(K^4+3*K^2)
  let C := 1+A+E+|L| *(K+(A+K)+(E+2*A))
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hAL : 0 ≤ |L| *(A+K) := by positivity
  have hKL : 0 ≤ |L| *K := by positivity
  have hEL : 0 ≤ |L| *(E+2*A) := by positivity
  have hC1 : A ≤ C := by dsimp only [C]; nlinarith only [hE,hAL,hKL,hEL]
  have hC2 : E ≤ C := by dsimp only [C]; nlinarith only [hA,hAL,hKL,hEL]
  have hC3 : |L| *K ≤ C := by dsimp only [C]; nlinarith only [hA,hE,hAL,hEL]
  have hC4 : |L| *(A+K) ≤ C := by dsimp only [C]; nlinarith only [hA,hE,hKL,hEL]
  have hC5 : |L| *(E+2*A) ≤ C := by dsimp only [C]; nlinarith only [hA,hE,hKL,hAL]
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  intro B g gb f hB hg hf hG hBar p hp u v w hu hv hvu hr hrU hw hg0 h1 h2
  let z := (u*v)^(-1/2:ℝ)
  let S := p.2*(partialV B f p)^2
  let T := (partialV B f p)^2+2*p.2*partialV B f p*partialV B (partialV B f) p
  have hz : 0 ≤ z := by dsimp [z]; positivity
  have hz2 : z^2 = (u*v)⁻¹ := by
    dsimp [z]
    rw [pow_two,← Real.rpow_add (mul_pos hu hv)]
    norm_num [Real.rpow_neg_one]
  have ha2 : (partialV B f p)^2 ≤ K^2*(u*v)⁻¹ := by
    calc
      _ = |partialV B f p|^2 := (sq_abs _).symm
      _ ≤ (K*z)^2 := by gcongr
      _ = _ := by rw [mul_pow,hz2]
  have hS0 : 0 ≤ S := by dsimp [S]; positivity
  have hS : S ≤ K^2/v := by
    calc
      _ ≤ u*(K^2*(u*v)⁻¹) := by dsimp only [S]; gcongr
      _ = _ := by field_simp
  have hS2 : S^2 ≤ K^4/v^2 := by
    calc
      _ ≤ (K^2/v)^2 := by gcongr
      _ = _ := by ring
  have hT : |T| ≤ 3*K^2/v^2 := by
    have hzle : (u*v)⁻¹ ≤ (v^2)⁻¹ :=
      (inv_le_inv₀ (by positivity) (by positivity)).2 (by rw [pow_two]; gcongr)
    calc
      _ ≤ (partialV B f p)^2+(2*p.2)*|partialV B f p| *|partialV B (partialV B f) p| := by
        dsimp only [T]
        have hh := abs_add_le ((partialV B f p)^2)
          (2*p.2*partialV B f p*partialV B (partialV B f) p)
        rw [abs_of_nonneg (sq_nonneg (partialV B f p))] at hh
        simpa only [abs_mul,abs_of_nonneg hr,abs_of_nonneg (show (0:ℝ) ≤ 2 by norm_num)] using hh
      _ ≤ K^2*(v^2)⁻¹+(2*u)*(K*z)*(K*z/v) := by
        have ha' := ha2.trans (mul_le_mul_of_nonneg_left hzle (sq_nonneg K))
        exact add_le_add ha' (by gcongr)
      _ = _ := by
        rw [show 2*u*(K*z)*(K*z/v) = 2*u*K^2*z^2/v by ring,hz2]
        field_simp
        <;> ring
  obtain ⟨eg2,eb2,eb3⟩ := radialGammaLow hB hg hf hG hBar hp
  change partialV B (partialV B g) p = g p*(S^2+T) at eg2
  have g1 : |partialV B g p| ≤ A*w/v := by
    rw [hG hp,abs_mul,abs_of_nonneg hS0]
    calc
      _ ≤ (K*w)*(K^2/v) := by gcongr
      _ = _ := by dsimp [A]; ring
  have g2 : |partialV B (partialV B g) p| ≤ E*w/v^2 := by
    rw [eg2,abs_mul]
    have hST : |S^2+T| ≤ K^4/v^2 + 3*K^2/v^2 :=
      (abs_add_le _ _).trans (by rw [abs_of_nonneg (sq_nonneg S)]; exact add_le_add hS2 hT)
    calc
      _ ≤ (K*w)*(K^4/v^2+3*K^2/v^2) := by gcongr
      _ = _ := by dsimp [E]; ring
  have hfrac : 1 ≤ u/v := (one_le_div hv).2 hvu
  have hfrac' : 1/v ≤ u/v^2 := by
    apply (le_div_iff₀ (sq_pos_of_pos hv)).2
    field_simp
    exact hvu
  refine ⟨g1.trans (by gcongr),g2.trans (by gcongr),?_,?_,?_⟩
  · rw [hBar hp,abs_mul,abs_neg,abs_mul,abs_of_nonneg hr]
    calc
      _ ≤ |L| *(K*w*u) := by gcongr
      _ = (|L| *K)*w*u := by ring
      _ ≤ _ := by gcongr
  · rw [eb2,abs_mul,abs_neg]
    calc
      _ ≤ |L| *(|partialV B g p| *p.2+|g p|) := by
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
        simpa only [abs_mul,abs_of_nonneg hr] using abs_add_le (partialV B g p*p.2) (g p)
      _ ≤ |L| *((A*w/v)*u+K*w) := by gcongr
      _ ≤ |L| *((A*w/v)*u+K*w*(u/v)) := by
        have hh := mul_le_mul_of_nonneg_left hfrac (mul_nonneg hK.le hw)
        rw [mul_one] at hh
        exact mul_le_mul_of_nonneg_left (add_le_add_right hh _) (abs_nonneg _)
      _ = (|L| *(A+K))*w*u/v := by ring
      _ ≤ _ := by gcongr
  · rw [eb3,abs_mul,abs_neg]
    calc
      _ ≤ |L| *(|partialV B (partialV B g) p| *p.2+2*|partialV B g p|) := by
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
        simpa only [abs_mul,abs_of_nonneg hr, abs_of_nonneg (show (0:ℝ) ≤ 2 by norm_num)]
          using abs_add_le (partialV B (partialV B g) p*p.2) (2*partialV B g p)
      _ ≤ |L| *((E*w/v^2)*u+2*(A*w/v)) := by gcongr
      _ = |L| *((E*w/v^2)*u+2*A*w*(1/v)) := by ring
      _ ≤ |L| *((E*w/v^2)*u+2*A*w*(u/v^2)) := by gcongr
      _ = (|L| *(E+2*A))*w*u/v^2 := by ring
      _ ≤ _ := by gcongr

/-- Graph node RIE-BC3 (RIEPS-CLOSE §5.3): the first two radial
gamma estimates and all three radial gammabar estimates on the actual
epsilon Bondi image within the common difference range. The weight
uses the source background exponent (c^2). -/
theorem rieBC3_gammaLowRadial_onSource {n : ℕ} {L eta : ℝ}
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
      let chart := Gt36.bondiMap S.radiusEps
      let B := chart '' D
      let inv := Function.invFunOn chart D
      let g := fun q => S.OmegaEpsSq (inv q)/partialV D S.radiusEps (inv q)
      let gb := fun q => -2*partialU D S.radiusEps (inv q)
      ∀ p ∈ D,
        let w := |p.1/p.2|^(c^2)
        |partialV B g (chart p)| ≤ C*w/|p.2| ∧
        |partialV B (partialV B g) (chart p)| ≤ C*w/|p.2|^2 ∧
        |partialV B gb (chart p)| ≤ C*w*|p.1| ∧
        |partialV B (partialV B gb) (chart p)| ≤ C*w*|p.1|/|p.2| ∧
        |partialV B (partialV B (partialV B gb)) (chart p)| ≤ C*w*|p.1|/|p.2|^2 := by
  let theta := eta/(40*(n:ℝ))
  have ht : theta ∈ Ioc (0:ℝ) (1/(40*(n:ℝ))) :=
    ⟨div_pos heta.1 (by positivity),div_le_div_of_nonneg_right heta.2 (by positivity)⟩
  obtain ⟨F,hF,UF,hUF,eF,heF,HF⟩ := rieBC3_firstRadialScalar_onSource hn hL ht
  obtain ⟨T,hT,T0,hT0,UT,hUT,eT,heT,HT⟩ := rieBC3_secondRadialScalar_onSource hn hL heta
  obtain ⟨M,hM,UM,hUM,eM,heM,HM⟩ := RrChainB.rr63Dc2_sourceMetricBounds hn hL ht
  obtain ⟨UJ,hUJ,HJ⟩ := rieBC3_exactConversions_onSource hn hL
  obtain ⟨UO,hUO,HO⟩ := epsilonRegion_uniform_order hn hL
  let x := (2*(n:ℝ)-1)/(2*(n:ℝ))
  have hnR : (4:ℝ) ≤ n := by exact_mod_cast hn
  have hx0 : 0 ≤ x := div_nonneg (by linarith only [hnR]) (by positivity)
  have hx1 : x < 1 := (div_lt_one (by positivity)).2 (by linarith)
  have hgap : 0 < 2-x*(x+1) := by
    nlinarith only [mul_pos (sub_pos.mpr hx1) (show 0 < x+2 by positivity)]
  obtain ⟨UA,hUA,HA⟩ := LocRi191.improveA3_small_rpow T0 (2-x*(x+1)) hT0.le hgap
  let U := min UF (min UT (min UM (min UJ (min UO UA))))
  let e := min eF (min eT eM)
  let K := F+T+4*M
  have hK : 0 < K := by dsimp [K]; positivity
  have hFK : F ≤ K := by dsimp [K]; linarith
  have hTK : T ≤ K := by dsimp [K]; linarith
  have hMK : 4*M ≤ K := by dsimp [K]; linarith
  obtain ⟨C,hC,HC⟩ := radialGammaLow_weight K hK L
  have he16' : e ≤ 1/16 := (min_le_left _ _).trans heF.2
  refine ⟨C,hC,U,lt_min hUF (lt_min hUT (lt_min hUM (lt_min hUJ.1 (lt_min hUO.1 hUA)))),
    e,⟨lt_min heF.1 (lt_min heT.1 heM),he16'⟩,?_⟩
  intro c hc uIn hu eps he S hDB hDE hdB hdE D chart B inv g gb p hp w
  have liftU {Z : ℝ} (h : U ≤ Z) : uIn ∈ Ico (-Z) 0 :=
    ⟨(neg_le_neg h).trans hu.1,hu.2⟩
  have liftE {Z : ℝ} (h : e ≤ Z) : eps ∈ Ioo 0 (min Z (eps1 uIn)) :=
    ⟨he.1,lt_min (he.2.trans_le ((min_le_left _ _).trans h)) (he.2.trans_le (min_le_right _ _))⟩
  have hsmall : |uIn|^(2-c^2*(c^2+1)) ≤ 1/(2*T0) := by
    have hU' : U ≤ UA := by simp [U,min_le_iff]
    have huA : |uIn| ≤ UA := by rw [abs_of_neg hu.2]; linarith only [hu.1,hU']
    have hb := HA |uIn| ⟨abs_nonneg _,huA⟩
    rw [hc]
    exact (le_div_iff₀ (show 0 < 2*T0 by positivity)).2 (by nlinarith only [hb])
  let r := S.radiusEps
  let phi := S.phiEps
  let g0 := fun q => S.OmegaEpsSq q/partialV D r q
  let gb0 := fun q => -2*partialU D r q
  let f := fun q => phi (inv q)
  have hf1 := HF c hc uIn (liftU (min_le_left _ _)) eps (liftE (min_le_left _ _))
    S hDB hDE hdB hdE p hp
  have hf2 := HT c hc uIn (liftU (by simp [U,min_le_iff])) hsmall eps (liftE (by simp [e,min_le_iff]))
    S hDB hDE hdB hdE p hp
  have hm := HM c hc uIn (liftU (by simp [U,min_le_iff])) eps (liftE (by simp [e,min_le_iff]))
    S hDB hDE hdB hdE
  have hj := HJ c hc uIn (liftU (by simp [U,min_le_iff])) eps (liftE he16') S hDB hDE hdB hdE
  have ho := (HO c hc uIn (liftU (by simp [U,min_le_iff])) eps (liftE he16')).2.2
  have hclosure : D ⊆ closure (interior D) := by
    change S.domainEps ⊆ closure (interior S.domainEps)
    rw [hDE]
    exact ho
  have hpe (q : ℝ × ℝ) (hq : q ∈ D) : 0 < partialV D r q :=
    (by norm_num : (0:ℝ) < 1/4).trans_le (hm q hq).2.2.1.1
  have hgMem : g0 ∈ ({phi,g0,gb0} : Set (ℝ × ℝ → ℝ)) := by simp
  have hbMem : gb0 ∈ ({phi,g0,gb0} : Set (ℝ × ℝ → ℝ)) := by simp
  have hGJ := hj.2.2.1 g0 hgMem
  have hBJ := hj.2.2.1 gb0 hbMem
  have hFJ := hj.2.2.1 phi (by simp [phi])
  have hs := S.solutionEps
  have hs2 := LocRi191.gtContU_solution_two hs
  have hbEq : EqOn (partialV B gb) (fun q => -L*(g q*q.2)) B := by
    rintro _ ⟨q,hq,rfl⟩
    have eq := (hBJ.2 q hq).2.1
    change partialV B gb (chart q) = partialV D gb0 q/partialV D r q at eq
    have hgVal : g (chart q) = g0 q := (hGJ.2 q hq).1
    have e0 : partialV D gb0 q = -2*partialV D (partialU D r) q :=
      GT03.partialV_const_mul (-2) (hs.2.1 q hq)
        (differentiableWithinAt_partialU (hs.2.2.2.1.of_le (by norm_num)) hs.2.1 hq)
    change partialV B gb (chart q) = -L*(g (chart q)*r q)
    rw [eq,hgVal,e0,Calc.partialV_partialU_comm hs.2.1 hclosure
      (hs.2.2.2.1.of_le (by norm_num)) hq]
    have ev := (hs.2.2.2.2.2.2 q hq).2.1
    change -2*partialU D (partialV D r) q/partialV D r q = -L*(g0 q*r q)
    dsimp only [g0]
    change 2*partialU D (partialV D r) q = L*S.OmegaEpsSq q*r q at ev
    linear_combination -(partialV D r q)⁻¹ * ev
  have hgEq : EqOn (partialV B g) (fun q => g q*(q.2*(partialV B f q)^2)) B := by
    rintro _ ⟨q,hq,rfl⟩
    have eg1 : partialV B g (chart q) = partialV D g0 q/partialV D r q := (hGJ.2 q hq).2.1
    have ef1 : partialV B f (chart q) = partialV D phi q/partialV D r q := (hFJ.2 q hq).2.1
    have eg0 : g (chart q) = g0 q := (hGJ.2 q hq).1
    have hRay := gamma_partialV_of_solution hs2 hq (hpe q hq)
    change partialV D g0 q = g0 q*(r q*(partialV D phi q)^2/partialV D r q) at hRay
    change partialV B g (chart q) = g (chart q)*(r q*(partialV B f (chart q))^2)
    rw [eg1,ef1,eg0,hRay]
    change g0 q*(r q*(partialV D phi q)^2/partialV D r q)/partialV D r q =
      g0 q*(r q*(partialV D phi q/partialV D r q)^2)
    ring
  obtain ⟨hc0,_⟩ := RrChainA.rrP_sourceParameterBounds hn hc
  have he16 := (liftE he16').2.le.trans (min_le_left _ _)
  have hce : cEps c eps ≠ 0 := mul_ne_zero (by linarith only [he16])
    (sq_pos_iff.mp (by linarith only [hc0]))
  have hpR : p ∈ regionIEps uIn (uEps eps) c L eps := hDE ▸ hp
  have huP := hpR.2.1.trans_lt (uEps_neg he.1)
  have hvP := hpR.2.2.2.trans_lt (vCurveEps_neg c L eps p.1 hL hce huP)
  have hu0 := abs_pos.mpr huP.ne
  have hv0 := abs_pos.mpr hvP.ne
  have hvu : |p.2| ≤ |p.1| := by rw [abs_of_neg huP,abs_of_neg hvP]; exact neg_le_neg hpR.2.2.1
  have hseg (v : ℝ) (hv : v ∈ Icc p.1 p.2) : (p.1,v) ∈ D := by
    change (p.1,v) ∈ S.domainEps
    rw [hDE]
    exact ⟨hpR.1,hpR.2.1,hv.1,hv.2.trans hpR.2.2.2⟩
  have hdiag := hseg p.1 ⟨le_rfl,hpR.2.2.1⟩
  have hz := (hdE.1 _ hdiag).2.mpr rfl
  have hrU : r p ≤ |p.1| := by
    have h := (Prio7.r63b5_radiusFromOutgoing hs.2.1 (hs.2.2.2.1.of_le (by norm_num))
      hpR.2.2.1 hseg hz (fun v hv => (hm _ (hseg v hv)).2.2.1)).2
    rw [Prod.mk.eta] at h
    change r p ≤ (3/4)*(p.2-p.1) at h
    rw [abs_of_neg huP]
    linarith only [h,hvP,huP]
  have hg0 : |g (chart p)| ≤ K*w := by
    have hgVal : g (chart p) = g0 p := (hGJ.2 p hp).1
    rw [hgVal,show g0 p = S.OmegaEpsSq p/partialV D r p from rfl,abs_div,abs_of_pos (hpe p hp)]
    have hOmega := (hm p hp).2.2.2.2.1
    have hP := (hm p hp).2.2.1.1
    calc
      _ ≤ (M*w)/(partialV D r p) := div_le_div_of_nonneg_right hOmega (hpe p hp).le
      _ ≤ (4*M)*w := by
        apply (div_le_iff₀ (hpe p hp)).2
        calc
          M*w = (4*M*w)*(1/4) := by ring
          _ ≤ _ := by gcongr
      _ ≤ _ := by gcongr
  have hweight : |p.1*p.2|^(-1/2:ℝ)/|p.2| =
      |p.1|^(-(1:ℝ)/2)*|p.2|^(-(3:ℝ)/2) := by
    rw [abs_mul, Real.mul_rpow hu0.le hv0.le, mul_div_assoc, ← Real.rpow_sub_one hv0.ne']
    congr 1
    ring
  have h1 : |partialV B f (chart p)| ≤ K*(|p.1| *|p.2|)^(-1/2:ℝ) := by
    rw [← abs_mul]
    exact hf1.trans (by gcongr)
  have h2 : |partialV B (partialV B f) (chart p)| ≤ K*(|p.1| *|p.2|)^(-1/2:ℝ)/|p.2| := by
    rw [← abs_mul,mul_div_assoc,hweight]
    exact hf2.trans (by gcongr)
  exact HC hj.2.1 (hGJ.1.of_le (by norm_num)) (hFJ.1.of_le (by norm_num)) hgEq hbEq
    (mem_image_of_mem chart hp) hu0 hv0 hvu (hdE.1 p hp).1 hrU (by dsimp [w]; positivity) hg0 h1 h2

end CriticalCollapse.RiEps
