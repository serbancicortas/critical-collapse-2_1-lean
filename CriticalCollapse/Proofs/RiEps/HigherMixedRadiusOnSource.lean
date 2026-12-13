module

public import CriticalCollapse.Proofs.RiEps.HigherGammaOnSource
public import CriticalCollapse.Proofs.RiEps.BondiGammaLowRadial
public import CriticalCollapse.Proofs.RiEps.ThirdRadiusOnSource
public import CriticalCollapse.Proofs.RiEps.RadiusMixedFourth

@[expose] public section
namespace CriticalCollapse.RiEps
open Set DoubleNull NCData RrChainB Elem GammaCe Ri211

/-- RIEOPEN-CLOSE §3.6. The two mixed fourth radius estimates
use the pointwise product identities and the lower lapse jets. -/
private theorem mixedFourthRadius_bounds {D : Set (ℝ × ℝ)} {O r phi : ℝ × ℝ → ℝ}
    {L : ℝ} (hs : IsDoubleNullSolution 3 L D O r phi) (hcl : D ⊆ closure (interior D))
    {p : ℝ × ℝ} (hp : p ∈ D)
    {u v X A B F H J2 : ℝ}
    (hu0 : 0 < u) (hv0 : 0 < v) (hvu : v ≤ u) (hX : 1 ≤ X) (hXeq : X = u/v)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hF : 0 ≤ F) (hH : 0 ≤ H) (hJ2 : 0 ≤ J2)
    (hBL : |L/2| ≤ B) (hr0 : 0 ≤ r p) (hrU : r p ≤ u)
    (hRu : |partialU D r p| ≤ 1) (hRv : |partialV D r p| ≤ 1)
    (hRuv : |partialU D (partialV D r) p| ≤ B^3/v)
    (hRvv : |partialV D (partialV D r) p| ≤ B^2/v)
    (hO0 : |O p| ≤ B*A) (hOu : |partialU D O p| ≤ B^2*A/u)
    (hOv : |partialV D O p| ≤ F*A/v)
    (hOvv : |partialV D (partialV D O) p| ≤ J2*A/v^2)
    (hOuv : |partialU D (partialV D O) p| ≤ (F*B+B*H)*A/(u*v)) :
    let C := 1+B*(F*B+B*H+B^2+F+B^4)+B*(J2+2*F+B^3)
    |partialU D (partialU D (partialV D (partialV D r))) p| ≤ C*A/v ∧
    |partialU D (partialV D (partialV D (partialV D r))) p| ≤ C*(A*X)/v := by
  intro C
  let Rv := partialV D r
  have eq := radius_mixedFourth_equations hs hcl hp
  constructor
  · rw [eq.2.2.1,abs_mul]
    calc
      _ ≤ |L/2| *(r p*|partialU D (partialV D O) p|+|Rv p| *|partialU D O p|+
          |partialU D r p| *|partialV D O p|+|O p| *|partialU D (partialV D r) p|) := by
        have e1 := abs_add_le (r p*partialU D (partialV D O) p) (Rv p*partialU D O p)
        have e2 := abs_add_le (r p*partialU D (partialV D O) p+Rv p*partialU D O p)
          (partialU D r p*partialV D O p)
        have e3 := abs_add_le (r p*partialU D (partialV D O) p+Rv p*partialU D O p+partialU D r p*partialV D O p)
          (O p*partialU D (partialV D r) p)
        simp only [abs_mul,abs_of_nonneg hr0] at e1 e2 e3
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
        linarith only [e1,e2,e3]
      _ ≤ B*(u*((F*B+B*H)*A/(u*v))+1*(B^2*A/v)+1*(F*A/v)+(B*A)*(B^3/v)) := by
        gcongr
        exact hOu.trans (div_le_div_of_nonneg_left (by positivity) hv0 hvu)
      _ = (B*(F*B+B*H+B^2+F+B^4))*A/v := by field_simp [hu0.ne',hv0.ne'] <;> ring
      _ ≤ _ := by
        gcongr
        dsimp only [C]
        linarith only [show 0 ≤ B*(J2+2*F+B^3) by positivity]
  · rw [eq.2.2.2,abs_mul]
    calc
      _ ≤ |L/2| *(r p*|partialV D (partialV D O) p|+
          2*|Rv p| *|partialV D O p|+|O p| *|partialV D Rv p|) := by
        have e1 := abs_add_le (r p*partialV D (partialV D O) p) (2*Rv p*partialV D O p)
        have e2 := abs_add_le (r p*partialV D (partialV D O) p+2*Rv p*partialV D O p)
          (O p*partialV D Rv p)
        simp only [abs_mul,abs_of_nonneg hr0,show |(2:ℝ)| = 2 by norm_num] at e1 e2
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
        linarith only [e1,e2]
      _ ≤ B*(u*(J2*A/v^2)+2*1*(F*A/v)+(B*A)*(B^2/v)) := by gcongr
      _ = B*(J2*A*X/v+2*F*A/v+B^3*A/v) := by rw [hXeq]; ring
      _ ≤ B*(J2*A*X/v+2*F*(A*X)/v+B^3*(A*X)/v) := by
        have hx : A ≤ A*X := le_mul_of_one_le_right hA hX
        gcongr
      _ = B*(J2+2*F+B^3)*(A*X)/v := by ring
      _ ≤ _ := by
        gcongr
        dsimp only [C]
        linarith only [show 0 ≤ B*(F*B+B*H+B^2+F+B^4) by positivity]

/-- RIEOPEN-CLOSE §3.6. The first two outgoing squared-lapse jets
are products of the Bondi gamma and outgoing radius jets. -/
private theorem outgoingSquaredLapse_product {D : Set (ℝ × ℝ)} {O r phi : ℝ × ℝ → ℝ} {L : ℝ}
    (hS : IsDoubleNullSolution 3 L D O r phi)
    {p : ℝ × ℝ} (hp : p ∈ D) (hRvPos : ∀ q ∈ D, 0 < partialV D r q)
    {v B A : ℝ} (hv0 : 0 < v) (hB : 0 ≤ B) (hA : 0 ≤ A)
    (hRv : |partialV D r p| ≤ 1)
    (hRvv : |partialV D (partialV D r) p| ≤ B^2/v)
    (hRvvv : |partialV D (partialV D (partialV D r)) p| ≤ B/v^2)
    (hg0 : |O p/partialV D r p| ≤ 4*B*A)
    (hgV : |partialV D (fun q => O q/partialV D r q) p| ≤ B*A/v)
    (hgVV : |partialV D (partialV D (fun q => O q/partialV D r q)) p| ≤ (B+B^3)*A/v^2) :
    |partialV D O p| ≤ (B+4*B^3+B^2)*A/v ∧
    |partialV D (partialV D O) p| ≤ (B+B^3+2*B^3+4*B^2)*A/v^2 := by
  let Rv := partialV D r
  let g := fun q => O q/Rv q
  have hRv3 : ContDiffOn ℝ 3 Rv D := contDiffOn_partialV hS.2.2.2.1 hS.2.1
  have hg3 : ContDiffOn ℝ 3 g D := hS.2.2.1.div hRv3 (fun q hq => (hRvPos q hq).ne')
  have hEqO : EqOn O (fun q => g q*Rv q) D :=
    fun q hq => (div_mul_cancel₀ _ (hRvPos q hq).ne').symm
  have hOvEq : EqOn (partialV D O) (fun q => partialV D g q*Rv q+g q*partialV D Rv q) D := by
    intro q hq
    rw [partialV_congr hEqO hq]
    exact partialV_mul (hS.2.1 q hq) ((hg3.differentiableOn (by norm_num)) q hq)
      ((hRv3.differentiableOn (by norm_num)) q hq)
  have hOv : |partialV D O p| ≤ (B+4*B^3+B^2)*A/v := by
    rw [hOvEq hp]
    calc
      _ ≤ |partialV D g p| *|Rv p|+|g p| *|partialV D Rv p| := by
        simpa only [abs_mul] using abs_add_le (partialV D g p*Rv p) (g p*partialV D Rv p)
      _ ≤ (B*A/v)*1+(4*B*A)*(B^2/v) := by gcongr
      _ ≤ _ := by
        have hh : (B*A/v)*1+(4*B*A)*(B^2/v) = (B+4*B^3)*A/v := by ring
        rw [hh]
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (sq_nonneg B)) hA) hv0.le
  have hOvv : |partialV D (partialV D O) p| ≤ (B+B^3+2*B^3+4*B^2)*A/v^2 := by
    have eq : partialV D (partialV D O) p =
        partialV D (partialV D g) p*Rv p+2*partialV D g p*partialV D Rv p+
          g p*partialV D (partialV D Rv) p := by
      have h1 : EqOn (partialV D O) (partialV D (fun q => g q*Rv q)) D :=
        fun q hq => partialV_congr hEqO hq
      rw [partialV_congr h1 hp,Ria279.ribF2_secondProduct hS.2.1 (hg3.of_le (by norm_num))
        (hRv3.of_le (by norm_num)) hp]
    rw [eq]
    calc
      _ ≤ |partialV D (partialV D g) p| *|Rv p|+2*|partialV D g p| *|partialV D Rv p|+
          |g p| *|partialV D (partialV D Rv) p| := by
        have e1 := abs_add_le (partialV D (partialV D g) p*Rv p) (2*partialV D g p*partialV D Rv p)
        have e2 := abs_add_le (partialV D (partialV D g) p*Rv p+2*partialV D g p*partialV D Rv p)
          (g p*partialV D (partialV D Rv) p)
        simp only [abs_mul,show |(2:ℝ)| = 2 by norm_num] at e1 e2
        linarith only [e1,e2]
      _ ≤ ((B+B^3)*A/v^2)*1+2*(B*A/v)*(B^2/v)+(4*B*A)*(B/v^2) := by gcongr
      _ = _ := by ring
  exact ⟨hOv,hOvv⟩

/-- RIEOPEN-CLOSE §3.6. The mixed lapse jet follows from the
incoming log lapse and the log-gamma derivatives. -/
private theorem mixedSquaredLapse_bounds {D : Set (ℝ × ℝ)} {O r phi : ℝ × ℝ → ℝ} {L : ℝ}
    (hS : IsDoubleNullSolution 3 L D O r phi) (hcl : D ⊆ closure (interior D))
    {p : ℝ × ℝ} (hp : p ∈ D) (hRvPos : ∀ q ∈ D, 0 < partialV D r q)
    {u v A B F : ℝ} (hu0 : 0 < u) (hv0 : 0 < v) (hvu : v ≤ u)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hF : 0 ≤ F) (hGain : u^2*A ≤ B)
    (hr0 : 0 ≤ r p) (hrU : r p ≤ u) (hRv : |partialV D r p| ≤ 1)
    (hBL : |L/2| ≤ B) (hO0 : |O p| ≤ B*A) (hOv : |partialV D O p| ≤ F*A/v)
    (hg0 : |O p/partialV D r p| ≤ 4*B*A)
    (hgV : |partialV D (fun q => O q/partialV D r q) p| ≤ B*A/v)
    (hLu : |partialU D (fun q => Real.log (O q)) p| ≤ B/u)
    (hMixed : |partialU D (partialV D (fun q => Real.log (O q/partialV D r q))) p| ≤ B/(u*v)) :
    let H := B+B*(B^2+4*B^2)
    |partialU D O p| ≤ B^2*A/u ∧
    |partialU D (partialV D O) p| ≤ (F*B+B*H)*A/(u*v) ∧
    |partialU D (partialV D r) p| ≤ B^3/v := by
  intro H
  let logO := fun q => Real.log (O q)
  let Rv := partialV D r
  let g := fun q => O q/Rv q
  have hLogO : ContDiffOn ℝ 3 logO D := hS.2.2.1.log (fun q hq => (hS.2.2.2.2.2.1 q hq).ne')
  have hOuEq : EqOn (partialU D O) (fun q => O q*partialU D logO q) D :=
    fun q hq => (squaredLapse_pureU_jets hS.2.1 (hS.2.2.1.of_le (by norm_num))
      hS.2.2.2.2.2.1 hq).1
  have hOu : |partialU D O p| ≤ B^2*A/u := by
    rw [hOuEq hp,abs_mul]
    exact (mul_le_mul hO0 hLu (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have hLuv : |partialU D (partialV D logO) p| ≤ H/(u*v) := by
    have eq := (gamma_logU_higher_jets hS hcl hRvPos hp).2.2
    change partialU D (partialV D (fun q => Real.log (g q))) p =
      partialU D (partialV D logO) p-(L/2)*(r p*partialV D g p+g p*Rv p) at eq
    have hprod1 : r p*A ≤ B/u := (le_div_iff₀ hu0).2 (by
      have hh := mul_le_mul_of_nonneg_right hrU (mul_nonneg hu0.le hA)
      nlinarith only [hh,hGain])
    have hprod2 : A ≤ B/(u*v) := (le_div_iff₀ (mul_pos hu0 hv0)).2 (by
      have hh := mul_le_mul_of_nonneg_left hvu (mul_nonneg hA hu0.le)
      nlinarith only [hh,hGain])
    rw [show partialU D (partialV D logO) p =
      partialU D (partialV D (fun q => Real.log (g q))) p+(L/2)*(r p*partialV D g p+g p*Rv p) by
        linarith only [eq]]
    calc
      _ ≤ |partialU D (partialV D (fun q => Real.log (g q))) p|+
          |L/2| *(r p*|partialV D g p|+|g p| *|Rv p|) := by
        apply (abs_add_le _ _).trans
        rw [abs_mul]
        gcongr
        exact (abs_add_le _ _).trans (by rw [abs_mul,abs_mul,abs_of_nonneg hr0])
      _ ≤ B/(u*v)+B*(r p*(B*A/v)+(4*B*A)*1) := by gcongr
      _ = B/(u*v)+B*(B*(r p*A)/v+4*B*A) := by ring
      _ ≤ B/(u*v)+B*(B*(B/u)/v+4*B*(B/(u*v))) := by gcongr
      _ = _ := by dsimp [H]; ring
  have hOuv : |partialU D (partialV D O) p| ≤ (F*B+B*H)*A/(u*v) := by
    have eq : partialU D (partialV D O) p =
        partialV D O p*partialU D logO p+O p*partialU D (partialV D logO) p := by
      rw [partialU_partialV_comm (hS.2.2.1.of_le (by norm_num)) hS.2.1 hp (hcl hp),
        partialV_congr hOuEq hp,
        partialV_mul (hS.2.1 p hp) ((hS.2.2.1.differentiableOn (by norm_num)) p hp)
          (differentiableWithinAt_partialU (hLogO.of_le (by norm_num)) hS.2.1 hp),
        ← partialU_partialV_comm (hLogO.of_le (by norm_num)) hS.2.1 hp (hcl hp)]
    rw [eq]
    calc
      _ ≤ |partialV D O p| *|partialU D logO p|+|O p| *|partialU D (partialV D logO) p| := by
        simpa only [abs_mul] using abs_add_le
          (partialV D O p*partialU D logO p) (O p*partialU D (partialV D logO) p)
      _ ≤ (F*A/v)*(B/u)+(B*A)*(H/(u*v)) := by gcongr
      _ = _ := by ring
  have hRuv : |partialU D (partialV D r) p| ≤ B^3/v := by
    have hEq : partialU D (partialV D r) p = (L/2)*O p*r p := by
      linarith only [(hS.2.2.2.2.2.2 p hp).2.1]
    rw [hEq,abs_mul,abs_mul,abs_of_nonneg hr0]
    have hProd : A*u ≤ B/v := (le_div_iff₀ hv0).2 (by
      have hh := mul_le_mul_of_nonneg_left hvu (mul_nonneg hA hu0.le)
      nlinarith only [hh,hGain])
    calc
      _ ≤ B*(B*A)*u := by gcongr
      _ = B^2*(A*u) := by ring
      _ ≤ B^2*(B/v) := by gcongr
      _ = _ := by ring
  exact ⟨hOu,hOuv,hRuv⟩

/-- Graph node RIE-HU (RIEOPEN-CLOSE §3.6, U6): both remaining
mixed fourth-radius derivatives on the prescribed epsilon solution. -/
theorem rieHU_mixedFourthRadius_onSource {n : ℕ} {L eta : ℝ}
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
        let X := |p.1/p.2|
        |partialU D (partialU D (partialV D (partialV D S.radiusEps))) p| ≤ C*X^(c^2)/|p.2| ∧
        |partialU D (partialV D (partialV D (partialV D S.radiusEps))) p| ≤ C*X^(c^2+1)/|p.2| := by
  let theta := eta/(40*(n:ℝ))
  have ht : theta ∈ Ioc (0:ℝ) (1/(40*(n:ℝ))) :=
    ⟨div_pos heta.1 (by positivity),div_le_div_of_nonneg_right heta.2 (by positivity)⟩
  obtain ⟨R,hR,UR,hUR,eR,heR,HR⟩ := rieHU_lapseFirst_radiusSecond_onSource hn hL heta
  obtain ⟨M,hM,UM,hUM,eM,heM,HM⟩ := rr63Dc2_sourceMetricBounds hn hL ht
  obtain ⟨W,hW,HW⟩ := rr63Dc2I2_shiftedSmallWeight hn hL
  obtain ⟨UJ,hUJ,HJ⟩ := rieBC3_exactConversions_onSource hn hL
  obtain ⟨UO,hUO,HO⟩ := epsilonRegion_uniform_order hn hL
  obtain ⟨G,hG,UG,hUG,eG,heG,HG⟩ := rieBC3_gammaLowRadial_onSource hn hL heta
  obtain ⟨T,hT,UT,hUT,eT,heT,HT⟩ := rieBC3_thirdRadius_onSource hn hL heta
  obtain ⟨K,hK,UK,hUK,eK,heK,HK⟩ := rieHU_gammaIncoming_onSource hn hL heta
  let U0 := min UR (min UM (min UJ (min UO (min UG (min UT UK)))))
  let e := min eR (min eM (min eG (min eT eK)))
  let B := 1+R+M+W+G+T+K+|L/2|
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hB1 : (1:ℝ) ≤ B := by dsimp [B]; linarith only [hR,hM,hW,hG,hT,hK,abs_nonneg (L/2)]
  have hBR : R ≤ B := by dsimp [B]; linarith only [hM,hW,hG,hT,hK,abs_nonneg (L/2)]
  have hBM : M ≤ B := by dsimp [B]; linarith only [hR,hW,hG,hT,hK,abs_nonneg (L/2)]
  have hBW : W ≤ B := by dsimp [B]; linarith only [hR,hM,hG,hT,hK,abs_nonneg (L/2)]
  have hBG : G ≤ B := by dsimp [B]; linarith only [hR,hM,hW,hT,hK,abs_nonneg (L/2)]
  have hBT : T ≤ B := by dsimp [B]; linarith only [hR,hM,hW,hG,hK,abs_nonneg (L/2)]
  have hBK : K ≤ B := by dsimp [B]; linarith only [hR,hM,hW,hG,hT,abs_nonneg (L/2)]
  have hBL : |L/2| ≤ B := by dsimp [B]; linarith only [hR,hM,hW,hG,hT,hK]
  let F := B+4*B^3+B^2
  let H := B+B*(B^2+4*B^2)
  let J2 := B+B^3+2*B^3+4*B^2
  let C := 1+B*(F*B+B*H+B^2+F+B^4)+B*(J2+2*F+B^3)
  have hF : 0 ≤ F := by dsimp [F]; positivity
  have hJ2 : 0 ≤ J2 := by dsimp [J2]; positivity
  have hH : 0 ≤ H := by dsimp [H]; positivity
  have he16' : e ≤ 1/16 := (min_le_left _ _).trans heR.2
  refine ⟨C,by dsimp [C]; positivity,U0,lt_min hUR (lt_min hUM (lt_min hUJ.1
    (lt_min hUO.1 (lt_min hUG (lt_min hUT hUK))))),
    e,⟨lt_min heR.1 (lt_min heM (lt_min heG.1 (lt_min heT.1 heK.1))),he16'⟩,?_⟩
  intro c hc uIn hu eps he S hDB hDE hdB hdE D p hp X
  have liftU {Z : ℝ} (h : U0 ≤ Z) : uIn ∈ Ico (-Z) 0 :=
    ⟨(neg_le_neg h).trans hu.1,hu.2⟩
  have liftE {Z : ℝ} (h : e ≤ Z) : eps ∈ Ioo 0 (min Z (eps1 uIn)) :=
    ⟨he.1,lt_min (he.2.trans_le ((min_le_left _ _).trans h)) (he.2.trans_le (min_le_right _ _))⟩
  have he16 : eps ≤ 1/16 := (liftE he16').2.le.trans (min_le_left _ _)
  have huIn1 : -1 ≤ uIn := by
    have hcut := (show U0 ≤ UJ by simp [U0,min_le_iff]).trans hUJ.2
    linarith only [hu.1,hcut]
  have hcut : |uIn| ≤ 1 := by rw [abs_of_neg hu.2]; linarith only [huIn1]
  have hc0 := (RrChainA.rrP_sourceParameterBounds hn hc).1
  have hc1 := (RrChainA.rrP_sourceParameterBounds hn hc).2
  have hce : cEps c eps ≠ 0 := mul_ne_zero (by linarith only [he16])
    (sq_pos_iff.mp (by linarith only [hc0]))
  have hgap : 0 ≤ 2-c^2*(c^2+1) := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hc1.le) (show 0 ≤ c^2+2 by positivity)]
  have hpR : p ∈ regionIEps uIn (uEps eps) c L eps := hDE ▸ hp
  have hR' := HR c hc uIn (liftU (by simp [U0,min_le_iff])) eps (liftE (by simp [e,min_le_iff])) S hDB hDE hdB hdE
  have hM' := HM c hc uIn (liftU (by simp [U0,min_le_iff])) eps (liftE (by simp [e,min_le_iff])) S hDB hDE hdB hdE
  have hJ := HJ c hc uIn (liftU (by simp [U0,min_le_iff])) eps (liftE he16') S hDB hDE hdB hdE
  have hS := S.solutionEps
  have hG' := HG c hc uIn (liftU (by simp [U0,min_le_iff])) eps
    (liftE (by simp [e,min_le_iff])) S hDB hDE hdB hdE
  have hT' := HT c hc uIn (liftU (by simp [U0,min_le_iff])) eps
    (liftE (by simp [e,min_le_iff])) S hDB hDE hdB hdE
  have hK' := HK c hc uIn (liftU (by simp [U0,min_le_iff])) eps
    (liftE (by simp [e,min_le_iff])) S hDB hDE hdB hdE
  have hcl : D ⊆ closure (interior D) := by
    change S.domainEps ⊆ closure (interior S.domainEps)
    rw [hDE]
    exact (HO c hc uIn (liftU (by simp [U0,min_le_iff])) eps (liftE he16')).2.2
  let u := |p.1|
  let v := |p.2|
  let A := X^(c^2)
  have huP := hpR.2.1.trans_lt (uEps_neg he.1)
  have hvP := hpR.2.2.2.trans_lt (vCurveEps_neg c L eps p.1 hL hce huP)
  have hu0 : 0 < u := abs_pos.mpr huP.ne
  have hv0 : 0 < v := abs_pos.mpr hvP.ne
  have hu1 : u ≤ 1 := (show |p.1| ≤ |uIn| by
    rw [abs_of_neg huP,abs_of_neg hu.2]; exact neg_le_neg hpR.1).trans hcut
  have hvu : v ≤ u := by
    change |p.2| ≤ |p.1|
    rw [abs_of_neg huP,abs_of_neg hvP]
    exact neg_le_neg hpR.2.2.1
  have hXeq : X = u/v := abs_div _ _
  have hX : 1 ≤ X := by rw [hXeq,one_le_div hv0]; exact hvu
  have hX0 : 0 < X := zero_lt_one.trans_le hX
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hseg (t : ℝ) (ht' : t ∈ Icc p.1 p.2) : (p.1,t) ∈ D := by
    change (p.1,t) ∈ S.domainEps
    rw [hDE]
    exact ⟨hpR.1,hpR.2.1,ht'.1,ht'.2.trans hpR.2.2.2⟩
  let r := S.radiusEps
  let O := S.OmegaEpsSq
  let logO := fun q => Real.log (O q)
  let Rv := partialV D r
  have hP4 (q : ℝ × ℝ) (hq : q ∈ D) : 1/4 ≤ Rv q := (hM' q hq).2.2.1.1
  have hRvPos (q : ℝ × ℝ) (hq : q ∈ D) : 0 < Rv q := (by norm_num : (0:ℝ)<1/4).trans_le (hP4 q hq)
  have hRv : |Rv p| ≤ 1 := by
    rw [abs_of_pos (hRvPos p hp)]
    exact (hM' p hp).2.2.1.2.trans (by norm_num)
  have hRu : |partialU D r p| ≤ 1 := by
    have hh := (hM' p hp).2.2.2.1
    rw [abs_of_nonpos (by linarith only [hh.1])]
    exact hh.2.trans (by norm_num)
  have hr0 := (hdE.1 p hp).1
  have hrU : r p ≤ u := by
    have hz := (hdE.1 _ (hseg p.1 ⟨le_rfl,hpR.2.2.1⟩)).2.mpr rfl
    have hh := (Prio7.r63b5_radiusFromOutgoing hS.2.1 (hS.2.2.2.1.of_le (by norm_num))
      hpR.2.2.1 hseg hz (fun t ht' => (hM' _ (hseg t ht')).2.2.1)).2
    change r p ≤ (3/4)*(p.2-p.1) at hh
    rw [show u = -p.1 from abs_of_neg huP]
    linarith only [hh,huP,hvP]
  let j := c^2+theta
  have ht' : theta ≤ 1/(4*(n:ℝ)) := ht.2.trans (one_div_le_one_div_of_le (by positivity)
    (mul_le_mul_of_nonneg_right (by norm_num : (4:ℝ) ≤ 40) (by positivity)))
  have hj1 : j ≤ 1 := (Prio7.rr63Dc2_subcriticalSourceMargin hn hc ht').1.le
  have hcj : c^2 ≤ j := le_add_of_nonneg_right ht.1.le
  have hgapj : 0 ≤ 2-j*(j+1) := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hj1) (show 0 ≤ j+2 by positivity [ht.1])]
  have hpWeight : u^2*X^j ≤ W := by
    have hh := HW c eps uIn j hc hcj hj1 he.1 he16 huIn1 p hpR u hu0.le le_rfl
    exact hh.trans (mul_le_of_le_one_right hW.le (Real.rpow_le_one (abs_nonneg _) hcut hgapj))
  have hGain : u^2*A ≤ B :=
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hX hcj) (sq_nonneg u)).trans
      (hpWeight.trans hBW)
  have hBg : 0 ≤ S.radius p := by linarith only [(hM' p hp).2.1,hr0]
  have hRvv : |partialV D Rv p| ≤ B^2/v := by
    have hh := (hM' p hp).2.2.2.2.2.2.2.2.2.1
    change |partialV D Rv p| ≤ M*S.radius p*X^(c^2+1+theta) at hh
    rw [show c^2+1+theta=j+1 by dsimp [j]; ring,Real.rpow_add hX0,Real.rpow_one,hXeq] at hh
    calc
      _ ≤ M*S.radius p*((u/v)^j*(u/v)) := hh
      _ = M*(S.radius p*u*(u/v)^j)/v := by ring
      _ ≤ M*(u^2*(u/v)^j)/v := by
        rw [pow_two]
        gcongr
        exact (hM' p hp).2.2.2.2.2.2.2.2.2.2
      _ ≤ B^2/v := by
        rw [← hXeq]
        have hh : M*(u^2*X^j) ≤ B*B := mul_le_mul hBM (hpWeight.trans hBW) (by positivity) hB
        exact div_le_div_of_nonneg_right (hh.trans_eq (by ring)) hv0.le
  have hRvvv : |partialV D (partialV D Rv) p| ≤ B/v^2 :=
    (hT' p hp).trans (div_le_div_of_nonneg_right hBT (by positivity))
  let g := fun q => O q/Rv q
  let chart := Gt36.bondiMap r
  let I := chart '' D
  let inv := Function.invFunOn chart D
  let gB := fun q => g (inv q)
  have hConv := (hJ.2.2.1 g (by
    simp only [mem_insert_iff,mem_singleton_iff]
    exact Or.inr (Or.inl rfl))).2 p hp
  change gB (chart p) = g p ∧ partialV I gB (chart p) = partialV D g p/Rv p ∧
    partialV I (partialV I gB) (chart p) =
      partialV D (partialV D g) p/(Rv p)^2-partialV D Rv p*partialV D g p/(Rv p)^3 ∧ _ at hConv
  have hGV : partialV D g p = partialV I gB (chart p)*Rv p := by
    rw [hConv.2.1,div_mul_cancel₀ _ (hRvPos p hp).ne']
  have hGVV : partialV D (partialV D g) p =
      partialV I (partialV I gB) (chart p)*(Rv p)^2+partialV D Rv p*partialV I gB (chart p) := by
    rw [hConv.2.2.1,hConv.2.1]
    field_simp [(hRvPos p hp).ne']
    <;> ring
  have hg0 : |g p| ≤ 4*B*A := by
    dsimp only [g]
    rw [abs_div,abs_of_pos (hRvPos p hp)]
    calc
      _ ≤ (B*A)/Rv p := div_le_div_of_nonneg_right
        ((hM' p hp).2.2.2.2.1.trans (mul_le_mul_of_nonneg_right hBM hA)) (hRvPos p hp).le
      _ ≤ B*A/(1/4) := div_le_div_of_nonneg_left (by positivity) (by norm_num) (hP4 p hp)
      _ = _ := by ring
  have hgV : |partialV D g p| ≤ B*A/v := by
    rw [hGV,abs_mul]
    calc
      _ ≤ (G*A/v)*1 := by gcongr; exact (hG' p hp).1
      _ ≤ _ := by rw [mul_one]; gcongr
  have hgVV : |partialV D (partialV D g) p| ≤ (B+B^3)*A/v^2 := by
    rw [hGVV]
    calc
      _ ≤ |partialV I (partialV I gB) (chart p)| *|Rv p|^2+
          |partialV D Rv p| *|partialV I gB (chart p)| := by
        exact le_trans (abs_add_le _ _) (by rw [abs_mul,abs_mul,abs_pow])
      _ ≤ (B*A/v^2)*1^2+(B^2/v)*(B*A/v) := by
        gcongr
        · exact (hG' p hp).2.1.trans (by gcongr)
        · exact (hG' p hp).1.trans (by gcongr)
      _ = _ := by ring
  obtain ⟨hOv,hOvv⟩ := outgoingSquaredLapse_product hS hp hRvPos hv0 hB hA
    hRv hRvv hRvvv hg0 hgV hgVV
  have hLu : |partialU D logO p| ≤ B/u :=
    (hR' p hp).1.trans (div_le_div_of_nonneg_right hBR hu0.le)
  have hO0 : |O p| ≤ B*A := (hM' p hp).2.2.2.2.1.trans (mul_le_mul_of_nonneg_right hBM hA)
  have hMixed := (hK' p hp).2.2.2.1.trans (div_le_div_of_nonneg_right hBK (by positivity))
  obtain ⟨hOu,hOuv,hRuv⟩ := mixedSquaredLapse_bounds hS hcl hp hRvPos hu0 hv0 hvu
    hA hB hF hGain hr0 hrU hRv hBL hO0 hOv hg0 hgV hLu hMixed
  have hRows := mixedFourthRadius_bounds hS hcl hp hu0 hv0 hvu hX hXeq hA hB hF hH hJ2
    hBL hr0 hrU hRu hRv hRuv hRvv hO0 hOu hOv hOvv hOuv
  have hXpow : X^(c^2+1) = A*X := by rw [Real.rpow_add hX0,Real.rpow_one]
  rw [hXpow]
  exact hRows

end CriticalCollapse.RiEps
