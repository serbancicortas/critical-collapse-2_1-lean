module

public import CriticalCollapse.Proofs.RrChainC.FirstStripObjects
public import CriticalCollapse.Proofs.EpsChainB.RealApproximateGamma
public import CriticalCollapse.Proofs.Eps290.Approximate
public import CriticalCollapse.Proofs.RiiOwnerA.OutgoingSlice
public import CriticalCollapse.Proofs.Riia291.Smallness
public import CriticalCollapse.Proofs.Rii283.RadiusBounds
public import CriticalCollapse.Proofs.Rii283.BootstrapAPI

@[expose] public section

namespace CriticalCollapse.RrChainC
open Set NCData Elem Rrx294 Riixi300 DoubleNull

private theorem firstStrip_slice {c Λ eps uIn : ℝ}
    (hΛ : Λ < 0) (he : 0 < eps) (hd0 : cEps c eps ≠ 0)
    {p : ℝ × ℝ} (hp : p ∈ firstStrip c Λ uIn eps) :
    let d := cEps c eps
    let E := regionIIBootXi d Λ uIn p.1 p.2
    p ∈ regionII d Λ uIn ∧ p ∈ E ∧ E ⊆ firstStrip c Λ uIn eps := by
  intro d E
  let S := firstStrip c Λ uIn eps
  have ht := uEps_neg he
  have hvT : epsilonSeam c Λ eps < 0 := vCurveEps_neg c Λ eps _ hΛ hd0 ht
  have hCurve (t : ℝ) : vCurveEps c Λ eps t =
      -(4^zC d * |Λ|^(1/d^2) * |t|^(1+alphaC d/d^2)) := by
    rw [congrFun (Eps290.vCurveEps_eq_vCurve c Λ eps) t]
    rfl
  have hreg (q : ℝ × ℝ) (hq : q ∈ S) : q ∈ regionII d Λ uIn :=
    ⟨hq.1.1,hq.1.2.1.trans_lt ht,(hCurve q.1) ▸ hq.1.2.2.1,hq.2.trans_lt hvT⟩
  have hpR := hreg p hp
  have hvc (t : ℝ) : vCurve d Λ t = vCurveEps c Λ eps t :=
    (congrFun (Eps290.vCurveEps_eq_vCurve c Λ eps) t).symm
  have hpCurve : vCurve d Λ p.1 ≤ p.2 := (hvc p.1) ▸ hp.1.2.2.1
  have hpU := (xi_vCurve_le_iff_le_uCurve hd0 hΛ hpR.2.1 hpR.2.2.2).mp hpCurve
  have hUT : uCurve d Λ p.2 ≤ uEps eps := by
    by_contra! h
    have htV : vCurve d Λ (uEps eps) ≤ p.2 :=
      (xi_vCurve_le_iff_le_uCurve hd0 hΛ ht hpR.2.2.2).mpr h.le
    have heq : vCurve d Λ (uEps eps) = p.2 := htV.antisymm (by rw [hvc]; exact hp.2)
    rw [← heq, Riid288.uCurve_vCurve (sq_pos_of_ne_zero hd0) hΛ ht] at h
    exact (lt_irrefl _ h)
  have hES : E ⊆ S := by
    intro q hq
    have hqCurve : vCurve d Λ q.1 ≤ q.2 := by
      rw [hvc q.1, hCurve q.1]
      exact hq.1.2.2.1
    exact ⟨⟨hq.1.1,hq.2.2.1.trans hUT,(hvc q.1) ▸ hqCurve,hq.1.2.2.2.le⟩,hq.2.2.2.trans hp.2⟩
  exact ⟨hpR,⟨hpR,le_rfl,hpU,le_rfl⟩,hES⟩

/-- RR-64-B1 (RR-64-B §3.3), improved outgoing radius on the physical
first strip. Apply the real-parameter slice transport to the improved
gamma and radius comparisons. The source curve-data constant A and the
comparison constants precede the common cutoff. Both the relative error
and its half-sized bootstrap bound are uniform in epsilon. -/
theorem rr64b1_firstStripRadiusImprovement {c Λ A Cr Cg : ℝ}
    (hc : c^2 < 1) (hΛ : Λ < 0) (hA : 0 ≤ A) (hCr : 0 ≤ Cr) (hCg : 0 ≤ Cg) :
    ∃ U > 0, ∃ C > 0, ∀ uIn ∈ Ico (-U) 0, ∀ eps ∈ Ioc (0 : ℝ) 1,
      let d := cEps c eps
      let b := 2-alphaC d
      let S := firstStrip c Λ uIn eps
      3/4 ≤ d^2 →
      ∀ (D : Set (ℝ × ℝ)) (Ω r φ : ℝ × ℝ → ℝ),
      S ⊆ D → IsDoubleNullSolution 2 Λ D Ω r φ → HasCurveCData d Λ uIn D A Ω r φ →
      (∀ p ∈ S, 0 < partialV D r p) →
      (∀ p ∈ S, |r p+p.1/2| ≤ Cr*|p.1|^(d^2+2)) →
      (∀ p ∈ S, ∃ e : ℝ, |e| ≤ Cg*|p.1|^b ∧
        Model2.renormLapse D Ω r p = gammaA d Λ p*(1+e)) →
      ∀ p ∈ S,
        (∃ e : ℝ, |e| ≤ C*|p.1|^b ∧ partialV D r p = dvRA d Λ p*(1+e)) ∧
        |partialV D r p/dvRA d Λ p-1| ≤ (1/2)*|p.1|^(b/2) ∧
        |partialV D r p-dvRA d Λ p| ≤
          (1/2)*|p.1|^(b/2)*(1+|p.1|^(d^2+2)*|p.2|^(-d^2)) := by
  obtain ⟨Ug,hUg,G,hG,hApprox⟩ := EpsChainB.firstStrip_approximateGamma_uniform c Λ hc hΛ
  let b₀ := 2-c^2*(c^2+1)
  have hb₀ : 0 < b₀ := by
    dsimp [b₀]
    nlinarith only [mul_pos (sub_pos.mpr hc) (show 0 < c^2+2 by positivity)]
  let G' := G+Cg+G*Cg
  have hG' : 0 ≤ G' := by dsimp [G']; positivity
  let B := 4*(A+1)+6*(G'*(1/2+Cr)+Cr)/b₀
  have hB : 0 < B := by dsimp [B]; positivity
  let M := 1+|Λ|
  have hM₀ : 0 < M := by dsimp [M]; positivity
  have hM₁ : 1 ≤ M := by dsimp [M]; linarith only [abs_nonneg Λ]
  obtain ⟨Us,hUs,hAbsorb⟩ := Riia291.power_absorb (a := 0) (b := b₀/2)
    (by linarith : (0 : ℝ) < b₀/2) (show 0 < M*(2*B) by positivity)
    (by norm_num : (0 : ℝ) < 1/2)
  let U := min 1 (min Ug Us)
  refine ⟨U,lt_min one_pos (lt_min hUg hUs),2*B,by positivity,?_⟩
  intro uIn hu eps he d b S hd D Ω r φ hsub hSol hData hpos hrad hgam p hp
  have hdabs : |d| ≤ |c| := by
    change |(1-eps)*c| ≤ |c|
    rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr he.2)]
    exact mul_le_mul_of_nonneg_right (by linarith only [he.1]) (abs_nonneg c) |>.trans_eq (one_mul _)
  have hdc : d^2 ≤ c^2 := by
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg d) (abs_nonneg c)).mpr hdabs
  have hd0 : d ≠ 0 := by
    intro h
    norm_num [h] at hd
  have hb : b₀ ≤ b := by
    dsimp [b₀,b,alphaC]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hdc) (show 0 ≤ c^2+d^2+1 by positivity)]
  have hbp : 0 < b := hb₀.trans_le hb
  let E := regionIIBootXi d Λ uIn p.1 p.2
  obtain ⟨hpR,hpE,hES⟩ := firstStrip_slice hΛ he.1 hd0 hp
  have hUUg : U ≤ Ug := (min_le_right _ _).trans (min_le_left _ _)
  have hUUs : U ≤ Us := (min_le_right _ _).trans (min_le_right _ _)
  have hbase (q : ℝ × ℝ) (hq : q ∈ regionII d Λ uIn) : |q.1| ≤ U := by
    rw [abs_of_neg hq.2.1]
    linarith only [hq.1,hu.1]
  have hPow (q : ℝ × ℝ) (hq : q ∈ regionII d Λ uIn) : |q.1|^b ≤ 1 :=
    Real.rpow_le_one (abs_nonneg _) ((hbase q hq).trans (min_le_left _ _)) hbp.le
  have hGamma (q : ℝ × ℝ) (hq : q ∈ E) :
      ∃ e : ℝ, |e| ≤ G'*|q.1|^b ∧ Model2.renormLapse D Ω r q =
        ((4:ℝ)^(2*d^2-1/2)*|q.2|^(d^2)*|q.1|^(-d^2) +
          |Λ|/(4*(d^2+2))*|q.1|^2)⁻¹*(1+e) := by
    have huG : uIn ∈ Ico (-Ug) 0 := ⟨(neg_le_neg hUUg).trans hu.1,hu.2⟩
    obtain ⟨e₁,he₁,hm⟩ := hApprox eps ⟨he.1.le,he.2⟩ hd uIn huG q hq.1
    obtain ⟨e₂,he₂,hs⟩ := hgam q (hES hq)
    refine ⟨e₁+e₂+e₁*e₂,?_,?_⟩
    · have hP := hPow q hq.1
      have he₁' : |e₁| ≤ G := he₁.trans (by nlinarith only [mul_nonneg hG.le (sub_nonneg.mpr hP)])
      calc
        _ ≤ |e₁|+|e₂|+|e₁*e₂| := (abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)
        _ ≤ G*|q.1|^b+Cg*|q.1|^b+G*(Cg*|q.1|^b) := by
          rw [abs_mul]
          exact add_le_add (add_le_add he₁ he₂) (mul_le_mul he₁' he₂ (abs_nonneg _) hG.le)
        _ = _ := by dsimp [G']; ring
    · rw [hs,hm]
      ring
  let Bp := 4*(A+1/(2*(d^2+2)))+2*(d^2+2)*(G'*(1/2+Cr)+Cr)/b
  have hBp : Bp ≤ B := by
    have haux : 1/(2*(d^2+2)) ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by nlinarith only [sq_nonneg d])
    have hcoef : 2*(d^2+2) ≤ 6 := by linarith only [hdc,hc]
    dsimp [Bp,B]
    apply add_le_add (mul_le_mul_of_nonneg_left (add_le_add_right haux A) (by norm_num))
    have hM : 0 ≤ G'*(1/2+Cr)+Cr := by positivity
    calc
      _ ≤ 6*(G'*(1/2+Cr)+Cr)/b :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hcoef hM) hbp.le
      _ ≤ _ := div_le_div_of_nonneg_left (mul_nonneg (by norm_num) hM) hb₀ hb
  have hx : 0 < |p.1| := abs_pos.mpr hpR.2.1.ne
  have hxU := hbase p hpR
  have hx1 := hxU.trans (min_le_left _ _)
  have hsmallM : (M*(2*B))*|p.1|^(b/2) ≤ 1/2 := by
    have hP := Real.rpow_le_rpow_of_exponent_ge hx hx1 (show b₀/2 ≤ b/2 by linarith)
    exact (mul_le_mul_of_nonneg_left hP (by positivity)).trans
      (by simpa using hAbsorb |p.1| hx (hxU.trans hUUs))
  have hsmall : 2*B*|p.1|^(b/2) ≤ 1/2 := calc
    _ = 1*(2*B*|p.1|^(b/2)) := by ring
    _ ≤ M*(2*B*|p.1|^(b/2)) := mul_le_mul_of_nonneg_right hM₁ (by positivity)
    _ = (M*(2*B))*|p.1|^(b/2) := by ring
    _ ≤ 1/2 := hsmallM
  have hfull : B*|p.1|^b ≤ 1/4 := by
    have hP := Real.rpow_le_rpow_of_exponent_ge hx hx1 (show b/2 ≤ b by linarith)
    have hh := (mul_le_mul_of_nonneg_left hP (show 0 ≤ 2*B by positivity)).trans hsmall
    linarith only [hh]
  have hA' : A ≤ B := by
    dsimp only [B]
    have hh : 0 ≤ 6*(G'*(1/2+Cr)+Cr)/b₀ := by positivity
    linarith only [hh,hA]
  have hAcut : A*|p.1|^b ≤ 1/4 :=
    (mul_le_mul_of_nonneg_right hA' (by positivity)).trans hfull
  have hBcut : Bp*|p.1|^b ≤ 1 :=
    (mul_le_mul_of_nonneg_right hBp (by positivity)).trans (hfull.trans (by norm_num))
  obtain ⟨e,he',hr⟩ := RiiOwnerA.outgoing_radius_relative_on_slice hd0 hd (hdc.trans_lt hc)
    hΛ hA hCr hG' hpR (hES.trans hsub) hSol hData
    (fun q hq => hpos q (hES hq)) (fun q hq => hrad q (hES hq)) hGamma hpE hx1 hAcut hBcut
  have heC : |e| ≤ 2*B*|p.1|^b :=
    he'.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hBp (by norm_num)) (by positivity))
  have hPowEq : |p.1|^b = |p.1|^(b/2)*|p.1|^(b/2) := by
    rw [← Real.rpow_add hx,show b/2+b/2=b by ring]
  have hratio : dvRA d Λ p*(1+e)/dvRA d Λ p-1 = e := by
    field_simp [Phias301.dvRA_pos.ne']
    ring
  refine ⟨⟨e,heC,hr⟩,?_,?_⟩
  · rw [hr,hratio]
    calc
      _ ≤ 2*B*|p.1|^b := heC
      _ = (2*B*|p.1|^(b/2))*|p.1|^(b/2) := by rw [hPowEq]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hsmall (by positivity)
  · let Q := |p.1|^(d^2+2)*|p.2|^(-d^2)
    let k := 1/2*(4:ℝ)^(-2*d^2-1/2)*(|Λ|/(d^2+2))
    have hk : 0 ≤ k := by dsimp [k]; positivity
    have hQ : 0 ≤ Q := by dsimp [Q]; positivity
    have hk4 : (4:ℝ)^(-2*d^2-1/2) ≤ 1 := by
      rw [← Real.rpow_zero (4:ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [sq_nonneg d])
    have hkΛ : |Λ|/(d^2+2) ≤ |Λ| := by
      apply (div_le_iff₀ (by positivity)).mpr
      nlinarith only [mul_nonneg (abs_nonneg Λ) (sq_nonneg d),abs_nonneg Λ]
    have hkM : k ≤ M := by
      have hh := mul_le_mul hk4 hkΛ (show 0 ≤ |Λ|/(d^2+2) by positivity) (by norm_num : (0:ℝ) ≤ 1)
      dsimp [k,M]
      linarith only [hh,abs_nonneg Λ]
    have hModel : dvRA d Λ p ≤ M*(1+Q) := by
      have hEq : dvRA d Λ p = 1/2+k*Q := by dsimp [dvRA,k,Q]; ring
      rw [hEq,mul_add,mul_one]
      exact add_le_add (by linarith only [hM₁]) (mul_le_mul_of_nonneg_right hkM hQ)
    have heSmall : M*|e| ≤ (1/2)*|p.1|^(b/2) := calc
      _ ≤ M*(2*B*|p.1|^b) := mul_le_mul_of_nonneg_left heC hM₀.le
      _ = ((M*(2*B))*|p.1|^(b/2))*|p.1|^(b/2) := by rw [hPowEq]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hsmallM (by positivity)
    calc
      _ = dvRA d Λ p*|e| := by
        rw [hr,show dvRA d Λ p*(1+e)-dvRA d Λ p=dvRA d Λ p*e by ring,abs_mul,
          abs_of_pos Phias301.dvRA_pos]
      _ ≤ (M*(1+Q))*|e| := mul_le_mul_of_nonneg_right hModel (abs_nonneg _)
      _ = (M*|e|)*(1+Q) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right heSmall (by positivity)

/-- RR-64-B1 (RR-64-B §3.2, source L.1549–1559), the preliminary
radius and incoming derivative errors. The outgoing radius and lapse
majorants are those used in the first-strip bootstrap. Their transport
starts at the actual matching curve and stays in the physical first
strip, with the full standing curve datum and a uniform coefficient. -/
theorem rr64b1_firstStripRadiusRows {n : ℕ} (hn : 4 ≤ n) {c Λ A H G : ℝ}
    (hc : c^2 = (2*(n : ℝ)-1)/(2*(n : ℝ))) (hΛ : Λ < 0)
    (hA : 0 ≤ A) (hH : 0 ≤ H) (hG : 0 ≤ G) :
    ∃ C > 0, ∀ uIn ∈ Ico (-1 : ℝ) 0, ∀ eps ∈ Ioc (0 : ℝ) (1/16),
      let d := cEps c eps
      let S := firstStrip c Λ uIn eps
      3/4 ≤ d^2 →
      ∀ (D : Set (ℝ × ℝ)) (Ω r φ : ℝ × ℝ → ℝ),
      S ⊆ D → IsDoubleNullSolution 2 Λ D Ω r φ → HasCurveCData d Λ uIn D A Ω r φ →
      (∀ p ∈ S, |partialV D r p| ≤ H*(1+|p.1|^(d^2+2)*|p.2|^(-d^2))) →
      (∀ p ∈ S, Ω p ≤ G*|p.1|^(d^2)*|p.2|^(-d^2)) →
      ∀ p ∈ S, |r p-|p.1|/2| ≤ C*|p.1|^(d^2+2) ∧
        |partialU D r p+1/2| ≤ C*|p.1|^2 := by
  obtain ⟨_,_,Kmax,hKmax,HK⟩ := rrP_uniformCurveCoefficient hn hΛ
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  let Q := (1+Kmax)*(2*(n:ℝ))
  let R := A+Kmax/2+H*(Kmax+Q)
  let C := 1+R+A+|Λ|/2*(G*(1/2+R)*Q)
  have hR : 0 ≤ R := by dsimp [R,Q]; positivity
  refine ⟨C,by dsimp [C,Q]; positivity,?_⟩
  intro uIn hu eps he d S hd D Ω r φ hsub hSol hData hrv hΩ p hp
  have hd0 : d ≠ 0 := by intro hz; norm_num [hz] at hd
  have hdle : d^2 ≤ c^2 := by
    have habs : |d| ≤ |c| := by
      change |(1-eps)*c| ≤ |c|
      rw [abs_mul,abs_of_nonneg (by linarith only [he.2] : 0 ≤ 1-eps)]
      exact mul_le_of_le_one_left (abs_nonneg _) (by linarith only [he.1])
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg d) (abs_nonneg c)).mpr habs
  have hc1 : c^2 < 1 := by
    rw [hc]
    exact (div_lt_iff₀ (by positivity)).mpr (by linarith)
  have hd1 := hdle.trans_lt hc1
  have hdSub : (2*(n:ℝ))⁻¹ ≤ 1-d^2 := by
    calc
      _ = 1-c^2 := by rw [hc]; field_simp; ring
      _ ≤ _ := by linarith only [hdle]
  have hInv : (1-d^2)⁻¹ ≤ 2*(n:ℝ) := by
    simpa only [inv_inv] using inv_anti₀ (inv_pos.mpr (show 0 < 2*(n:ℝ) by positivity)) hdSub
  let K := Riid288.curveK d Λ
  have hK : 0 < K := Riid288.curveK_pos d hΛ
  have hKmax' : K ≤ Kmax := (HK c eps hc he.1.le he.2).2
  have hKPower : K^(1-d^2) ≤ 1+Kmax := by
    by_cases h : K ≤ 1
    · exact (Real.rpow_le_one hK.le h (sub_nonneg.mpr hd1.le)).trans (by linarith only [hKmax])
    · have hh := Real.rpow_le_rpow_of_exponent_le (le_of_not_ge h)
        (show 1-d^2 ≤ 1 by linarith only [sq_nonneg d])
      rw [Real.rpow_one] at hh
      exact hh.trans (by linarith only [hKmax'])
  have hRate : K^(1-d^2)/(1-d^2) ≤ Q := by
    rw [div_eq_mul_inv]
    exact mul_le_mul hKPower hInv (by positivity) (by positivity)
  let E := regionIIBootXi d Λ uIn p.1 p.2
  obtain ⟨hpReg,hpE,hES⟩ := firstStrip_slice hΛ he.1 hd0 hp
  have hRect (q : ℝ × ℝ) (hq : q ∈ Rii283.regionIIUVRect d Λ uIn p.1 p.2) : q ∈ E := by
    rwa [Rii283.regionIIUVRect_eq_sourceSet] at hq
  have hpRect : p ∈ Rii283.regionIIUVRect d Λ uIn p.1 p.2 := by
    rw [Rii283.regionIIUVRect_eq_sourceSet]
    exact hpE
  have hToD : Rii283.regionIIUVRect d Λ uIn p.1 p.2 ⊆ D :=
    fun q hq => hsub (hES (hRect q hq))
  have hAbs (q : ℝ × ℝ) (hq : q ∈ E) : |q.1| ≤ 1 := by
    rw [abs_of_neg hq.1.2.1]
    linarith only [hu.1,hq.1.1]
  have hCR : A+K/2+H*(K+K^(1-d^2)/(1-d^2)) ≤ R := by
    dsimp only [R]
    nlinarith only [hKmax',mul_le_mul_of_nonneg_left (add_le_add hKmax' hRate) hH]
  have hRadius (q : ℝ × ℝ) (hq : q ∈ Rii283.regionIIUVRect d Λ uIn p.1 p.2) :
      |r q+q.1/2| ≤ R*|q.1|^(d^2+2) :=
    (Rii283.preliminaryBoundsII_radius_of_outgoing_bound hΛ hd0 hd1 hpReg hA hH D hToD Ω r φ
      hSol hData (fun z hz => hrv z (hES (hRect z hz))) hq (hAbs q (hRect q hq))).trans
      (mul_le_mul_of_nonneg_right hCR (by positivity))
  have hIncoming := (Rii283.preliminaryBoundsII_du_radius_of_bounds hΛ hd0 hd1 hpReg
    hA hG hR D hToD Ω r φ hSol hData (fun z hz => hΩ z (hES (hRect z hz)))
    hRadius hpRect (hAbs p hpE)).2
  have hRle : R ≤ C := by
    dsimp only [C]
    have h : 0 ≤ |Λ|/2*(G*(1/2+R)*Q) := by dsimp only [Q]; positivity
    linarith only [hA,h]
  have hIncLe : A+|Λ|/2*(G*(1/2+R)*K^(1-d^2)/(1-d^2)) ≤ C := by
    have h : G*(1/2+R)*K^(1-d^2)/(1-d^2) ≤ G*(1/2+R)*Q := by
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left hRate (by positivity)
    dsimp only [C]
    linarith only [hR,mul_le_mul_of_nonneg_left h (show 0 ≤ |Λ|/2 by positivity)]
  have hrp := (hRadius p hpRect).trans
    (mul_le_mul_of_nonneg_right hRle (Real.rpow_nonneg (abs_nonneg p.1) (d^2+2)))
  refine ⟨?_,hIncoming.trans (mul_le_mul_of_nonneg_right hIncLe (sq_nonneg |p.1|))⟩
  simpa only [abs_of_neg hpReg.2.1,neg_div,sub_neg_eq_add] using hrp

end CriticalCollapse.RrChainC
