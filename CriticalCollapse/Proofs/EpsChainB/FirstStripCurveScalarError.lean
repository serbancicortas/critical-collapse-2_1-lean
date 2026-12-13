module

public import CriticalCollapse.Proofs.EpsChainB.FirstStripSourceTraces
public import CriticalCollapse.Proofs.Rii283.IncomingAlgebra
public import CriticalCollapse.Proofs.Phias301.FaCancellation
public import CriticalCollapse.Proofs.Duphia302.Main
public import CriticalCollapse.Proofs.EpsChainB.RealFirstStripSource
public import CriticalCollapse.Proofs.Eps290.Approximate
public import CriticalCollapse.Proofs.RiiEps.RealBulk
public import CriticalCollapse.Proofs.RiiEps.RealParameter
public import CriticalCollapse.Proofs.Prio12.FirstStripBoundaryEnergy
public import CriticalCollapse.Proofs.EpsChainB.RealFirstStripHorizontal
public import CriticalCollapse.Proofs.EpsChainB.PowerChartSolution
public import CriticalCollapse.Proofs.Model2.Restrict
public import CriticalCollapse.Proofs.EpsChainB.SourcePowerJacobian

@[expose] public section

namespace CriticalCollapse.EpsChainB
open Set NCData Rii283

private theorem curveScalarError_of_geometry {ce Λ uIn A H : ℝ}
    {Ω r φ : ℝ × ℝ → ℝ} (hΛ : Λ < 0) (hA : 0 < A) (hH0 : 0 ≤ H)
    (ha : 3/4 ≤ ce^2) (ha1 : ce^2 < 1) (hKH : Riid288.curveK ce Λ ≤ H) :
    let RI := regionI ce Λ uIn
    let R := regionII ce Λ uIn
    let β := 2-alphaC ce
    let θC := fun v => Real.sqrt (r (uCurve ce Λ v,v)) *
      partialV RI φ (uCurve ce Λ v,v) / partialV RI r (uCurve ce Λ v,v)
    let φC := fun u => φ (u,vCurve ce Λ u)
    let Φ := phiA ce Λ θC φC
    let B := 2*A+H
    let G := B+4*(A+1)+B*(4*(A+1))
    let J := 24*(1+A*H)
    let C := G+J*G
    IsDoubleNullSolution 2 Λ RI Ω r φ → HasCurveCData ce Λ uIn RI A Ω r φ →
    ContDiffOn ℝ 2 Φ R →
    (∀ q ∈ R, partialV R Φ q = thetaA ce Λ θC q*dvRA ce Λ q / Real.sqrt (-q.1/2)) →
    (∀ q ∈ curveC ce Λ uIn, q ∈ RI ∧ q ∈ R ∧ 0 ≤ r q ∧ |q.1| ≤ 1 ∧
      A*|q.1|^β ≤ 1/8 ∧ Real.sqrt (Riid288.curveK ce Λ)*|q.1|^β ≤ 1/2) →
    ∀ p ∈ curveC ce Λ uIn,
      |partialV R Φ p-partialV RI φ p| ≤ C*|partialV RI φ p| * |p.1|^β ∧
      |partialU R Φ p-partialU RI φ p| ≤ C*|partialU RI φ p| * |p.1|^β := by
  intro RI R β θC φC Φ B G J C hsol hdata hΦ2 hder hgeom p hp
  have ha0 : 0 < ce^2 := by linarith
  have hce := sq_pos_iff.mp ha0
  have hβ : 0 < β := (Riid288.curveC_exponents ha ha1).2.1
  have hβq : β ≤ ce^2+1 := by dsimp [β,alphaC]; nlinarith only [ha,sq_nonneg (ce^2)]
  have hβ2 : β ≤ 2 := by dsimp [β,alphaC]; nlinarith [sq_nonneg (ce^2)]
  let K := Riid288.curveK ce Λ
  have hK : 0 < K := Riid288.curveK_pos ce hΛ
  have hG : 0 < G := by dsimp [G,B]; positivity
  have hJ : 0 < J := by dsimp [J]; positivity
  have hmap (u : ℝ) (hu : u ∈ Ico uIn 0) :
      (u,vCurve ce Λ u) ∈ RI ∧ (u,vCurve ce Λ u) ∈ R := by
    have hq : (u,vCurve ce Λ u) ∈ curveC ce Λ uIn :=
      Riid288.mem_curveC_iff_vCurve.mpr ⟨hu,rfl⟩
    have h := hgeom _ hq
    exact ⟨h.1,h.2.1⟩
  obtain ⟨hu,hv⟩ := Riid288.mem_curveC_iff_vCurve.mp hp
  obtain ⟨_,hpR,hr,hx1,hsmall,hsKs⟩ := hgeom p hp
  have hx := abs_pos.mpr hu.2.ne
  have hd := hder p hpR
  have huc : uCurve ce Λ p.2 = p.1 := by rw [hv,Riid288.uCurve_vCurve ha0 hΛ hu.2]
  have hθC : thetaA ce Λ θC p = Real.sqrt (r p)*partialV RI φ p/partialV RI r p := by
    simp only [thetaA,huc,intervalIntegral.integral_same,Real.exp_zero,mul_one]
    dsimp [θC]
    rw [huc,Prod.eta]
  rw [hθC] at hd
  have hY : |p.2| = K*|p.1|^(ce^2+2) := by
    rw [hv,Riid288.vCurve_eq ha0,abs_neg,abs_of_nonneg (by positivity)]
  have hrad : |r p-(p.2+|p.1|)/2| ≤ A*|p.1|^3 := by
    simpa only [abs_of_neg hu.2,sub_eq_add_neg] using (hdata p hp).2.2.2.2.1
  have hRBound : |r p-(-p.1/2)| ≤ B*|p.1|^β*(-p.1/2) := by
    have h := scalarApproxOnCurveC_radius_factor hx hx1 hβ.le hβ2 hβq hK.le hA.le hY hrad
    have hB : 2*A+K ≤ B := by dsimp [B]; linarith
    have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hB
      (Real.rpow_nonneg hx.le β)) (show 0 ≤ |p.1|/2 by positivity)
    simpa only [abs_of_neg hu.2] using h.trans hh
  have hdv := (hdata p hp).2.2.2.2.2.2.1
  have hdv' : |partialV RI r p-1/2| ≤ A*|p.1|^β := hdv
  have hdlo : 1/4 ≤ partialV RI r p := by linarith [(abs_le.mp hdv').1,hsmall]
  have hda : dvRA ce Λ p = 1/2+(1/(2*(ce^2+2)))*|p.1|^β := by
    have he : p = (p.1,vCurve ce Λ p.1) := Prod.ext rfl hv
    rw [he,Rii295.dvRA_on_curveC hce hΛ.ne hu.2]
  have hk : 0 ≤ 1/(2*(ce^2+2)) := by positivity
  have hk1 : 1/(2*(ce^2+2)) ≤ 1 := (div_le_one (by positivity)).mpr (by nlinarith [sq_nonneg ce])
  have hfac := scalarApproxOnCurveC_factor_bound (show 0 < -p.1/2 by linarith [hu.2]) hr
    (show 0 ≤ B by dsimp [B]; positivity) hA.le hk (Real.rpow_nonneg hx.le _)
    (Real.rpow_le_one hx.le hx1 hβ.le) hdlo hRBound hdv' hda
  let eV := (Real.sqrt (r p)/Real.sqrt (-p.1/2))*(dvRA ce Λ p/partialV RI r p)-1
  have heV : |eV| ≤ G*|p.1|^β := hfac.trans
    (mul_le_mul_of_nonneg_right (by
      dsimp [G]
      nlinarith only [hk1,mul_nonneg (show 0 ≤ B by dsimp [B]; positivity) (sub_nonneg.mpr hk1)])
      (Real.rpow_nonneg hx.le _))
  have hV : partialV R Φ p = partialV RI φ p*(1+eV) := by
    rw [hd]
    dsimp [eV]
    ring
  let k := K*(ce^2+2)*|p.1|^(ce^2+1)
  have hU : partialU R Φ p = partialU RI φ p+k*(partialV RI φ p-partialV R Φ p) := by
    have hspeed := (vCurve_hasDerivAt (Λ := Λ) hce hu.2).hasDerivWithinAt (s := Ico uIn 0)
    have htrace : EqOn (fun t => φ (t,vCurve ce Λ t)) (fun t => Φ (t,vCurve ce Λ t))
        (Ico uIn 0) := by
      intro t _
      simp only [Φ,phiA,intervalIntegral.integral_same,add_zero,φC]
    have hh := scalarApproxOnCurveC_incoming_identity (D := RI) (E := R)
      (f := φ) (g := Φ) (v := vCurve ce Λ) (u := p.1) (k := k)
      (hsol.2.2.2.2.1.differentiableOn (by norm_num))
      (hΦ2.differentiableOn (by norm_num)) (fun u hu => (hmap u hu).1)
      (fun u hu => (hmap u hu).2) hu (uniqueDiffOn_Ico uIn 0 p.1 hu) hspeed htrace
    have hpt : (p.1,vCurve ce Λ p.1) = p := Prod.ext rfl hv.symm
    simpa only [hpt,k,K] using hh
  have hkc := scalarApproxOnCurveC_derivative_control hΛ ha ha1 hA RI Ω r φ hdata hp
    hx1 hsmall (by simpa only [← Real.sqrt_eq_rpow] using hsKs)
  have hKc : |k*partialV RI φ p| ≤ J*|partialU RI φ p| := by
    refine hkc.trans (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))
    calc
      _ ≤ 8*3*(1+A*H) := mul_le_mul (by linarith) (by gcongr) (by positivity) (by positivity)
      _ = J := by dsimp [J]; ring
  obtain ⟨eU,heU,hU'⟩ := incoming_relative_error hJ.le hG.le (Real.rpow_nonneg hx.le _) hU hV hKc heV
  have habs (x y e : ℝ) (hy : x = y*(1+e)) : |x-y| = |y| * |e| := by rw [hy,mul_add,mul_one,add_sub_cancel_left,abs_mul]
  constructor
  · rw [habs _ _ _ hV]
    calc
      _ ≤ |partialV RI φ p| * (G*|p.1|^β) := mul_le_mul_of_nonneg_left heV (abs_nonneg _)
      _ ≤ C*|partialV RI φ p| * |p.1|^β := by
        have h := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (show G ≤ C by dsimp [C]; nlinarith [mul_nonneg hJ.le hG.le])
            (abs_nonneg (partialV RI φ p))) (Real.rpow_nonneg hx.le β)
        nlinarith only [h]
  · rw [habs _ _ _ hU']
    calc
      _ ≤ |partialU RI φ p| * (J*G*|p.1|^β) := mul_le_mul_of_nonneg_left heU (abs_nonneg _)
      _ ≤ C*|partialU RI φ p| * |p.1|^β := by
        have h := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (show J*G ≤ C by dsimp [C]; linarith)
            (abs_nonneg (partialU RI φ p))) (Real.rpow_nonneg hx.le β)
        nlinarith only [h]


/-- Graph node P:region-ii-epsilon-part-1-proposition#existence-and-c3-uV-eps,
RR64B-CLOSE §3.4 and arXiv v1 L.1498–1500: both relative scalar errors
on the perturbed matching curve follow from the complete data at real
index. The same literal approximate scalar and Region I fields occur in
both errors, with A standing and all constants chosen before epsilon. -/
theorem firstStrip_curveScalarError_uniform (n Λ A : ℝ) (hn : 4 ≤ n)
    (hΛ : Λ < 0) (hA : 0 < A) :
    ∃ U > 0, ∃ E > 0, ∃ C > 0,
      ∀ c : ℝ, c^2 = 1-1/(2*n) → ∀ eps ∈ Icc (0:ℝ) E,
      let ce := cEps c eps
      ∀ uIn ∈ Ico (-U) 0, ∀ Ω r φ : ℝ × ℝ → ℝ,
      let RI := regionI ce Λ uIn
      let R := regionII ce Λ uIn
      let θC := fun v => Real.sqrt (r (uCurve ce Λ v,v)) *
        partialV RI φ (uCurve ce Λ v,v) / partialV RI r (uCurve ce Λ v,v)
      let φC := fun u => φ (u,vCurve ce Λ u)
      let Φ := phiA ce Λ θC φC
      IsDoubleNullSolution 2 Λ RI Ω r φ → HasCurveCData ce Λ uIn RI A Ω r φ →
      ContDiffOn ℝ 2 Φ R ∧ ∀ p ∈ curveC ce Λ uIn,
        |partialV R Φ p-partialV RI φ p| ≤ C*|partialV RI φ p| * |p.1|^(2-alphaC ce) ∧
        |partialU R Φ p-partialU RI φ p| ≤ C*|partialU RI φ p| * |p.1|^(2-alphaC ce) := by
  let q := 1-1/(2*n)
  let β₀ := 2-q*(q+1)
  let H := max 1 (|Λ|^2)
  let M := 2*A+H+Real.sqrt H+1
  let B := 2*A+H
  let G := B+4*(A+1)+B*(4*(A+1))
  let J := 24*(1+A*H)
  let C := G+J*G
  have hH : 1 ≤ H := le_max_left _ _
  have hH0 : 0 ≤ H := by linarith
  have hn0 : 0 < n := by linarith
  have hq1 : q < 1 := by dsimp [q]; linarith only [one_div_pos.mpr (show 0 < 2*n by positivity)]
  have hq0 : 0 < q := by
    dsimp [q]
    exact sub_pos.mpr ((div_lt_one (by positivity)).mpr (by linarith))
  have hβ₀ : 0 < β₀ := by
    dsimp [β₀]
    nlinarith only [mul_pos (sub_pos.mpr hq1) (show 0 < q+2 by linarith)]
  have hM : 0 < M := by dsimp [M]; positivity
  have hG : 0 < G := by dsimp [G,B]; positivity
  have hJ : 0 < J := by dsimp [J]; positivity
  obtain ⟨U₀,hU₀,HU₀⟩ := Riia291.power_absorb (a := 0) (b := β₀) hβ₀ hM
    (show (0:ℝ) < 1/8 by norm_num)
  obtain ⟨UT,hUT,ET,hET,_,_,HT⟩ := firstStrip_sourceTraces_uniform n Λ A hn hΛ hA
  obtain ⟨EW,hEW,hEW1,HW⟩ := firstStrip_perturbedIndexWindow n hn
  let U := min UT (min U₀ 1)
  let E := min ET EW
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨U,lt_min hUT (lt_min hU₀ one_pos),E,lt_min hET hEW,C,hC,?_⟩
  intro c hc eps heps ce uIn huIn Ω r φ RI R θC φC Φ hsol hdata
  have heT : eps ∈ Icc (0:ℝ) ET := ⟨heps.1,heps.2.trans (min_le_left _ _)⟩
  have heW : eps ∈ Icc (0:ℝ) EW := ⟨heps.1,heps.2.trans (min_le_right _ _)⟩
  have huT : uIn ∈ Ico (-UT) 0 :=
    ⟨by linarith [huIn.1,min_le_left UT (min U₀ 1)],huIn.2⟩
  obtain ⟨ha,ha1,_,_,_⟩ := HW c hc eps heW
  change 3/4 ≤ ce^2 at ha
  change ce^2 < 1 at ha1
  have ha0 : 0 < ce^2 := by linarith
  have hce := sq_pos_iff.mp ha0
  have he1 : eps ≤ 1 := heW.2.trans hEW1
  have haq : ce^2 ≤ q := by
    change ((1-eps)*c)^2 ≤ q
    rw [mul_pow,show c^2 = q from hc]
    exact mul_le_of_le_one_left hq0.le
      (by nlinarith [mul_nonneg heps.1 (show 0 ≤ 2-eps by linarith only [he1])])
  let β := 2-alphaC ce
  have hβ : 0 < β := (Riid288.curveC_exponents ha ha1).2.1
  have hβlo : β₀ ≤ β := by
    dsimp [β₀,β,alphaC]
    nlinarith only [mul_nonneg (sub_nonneg.mpr haq) (show 0 ≤ q+ce^2+1 by positivity)]
  have hβq : β ≤ ce^2+1 := by dsimp [β,alphaC]; nlinarith only [ha,sq_nonneg (ce^2)]
  have hβ2 : β ≤ 2 := by dsimp [β,alphaC]; nlinarith [sq_nonneg (ce^2)]
  let K := Riid288.curveK ce Λ
  have hK : 0 < K := Riid288.curveK_pos ce hΛ
  have hKH : K ≤ H := (firstStrip_curveCoefficient_uniform (c := c) (eps := eps) hΛ ha).2
  have hsKH := Real.sqrt_le_sqrt hKH
  have hgeom (p : ℝ × ℝ) (hp : p ∈ curveC ce Λ uIn) :
      p ∈ RI ∧ p ∈ R ∧ 0 ≤ r p ∧ |p.1| ≤ 1 ∧
      A*|p.1|^β ≤ 1/8 ∧ Real.sqrt K*|p.1|^β ≤ 1/2 := by
    obtain ⟨hu,hv⟩ := Riid288.mem_curveC_iff_vCurve.mp hp
    have hx : 0 < |p.1| := abs_pos.mpr hu.2.ne
    have hxU : |p.1| ≤ U := by rw [abs_of_neg hu.2]; linarith [huIn.1,hu.1]
    have hx1 : |p.1| ≤ 1 := hxU.trans ((min_le_right UT _).trans (min_le_right U₀ _))
    have hxU₀ : |p.1| ≤ U₀ := hxU.trans ((min_le_right UT _).trans (min_le_left U₀ _))
    have hMs : M*|p.1|^β ≤ 1/8 := by
      have hs := HU₀ |p.1| hx hxU₀
      simp only [Real.rpow_zero,mul_one] at hs
      exact (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_ge hx hx1 hβlo) hM.le).trans hs
    have hAs : A*|p.1|^β ≤ 1/8 := (mul_le_mul_of_nonneg_right
      (show A ≤ M by dsimp [M]; linarith [Real.sqrt_nonneg H]) (by positivity)).trans hMs
    have hKs : K*|p.1|^β ≤ 1/8 := (mul_le_mul_of_nonneg_right
      (hKH.trans (show H ≤ M by dsimp [M]; linarith [Real.sqrt_nonneg H])) (by positivity)).trans hMs
    have hKs' : Real.sqrt K*|p.1|^β ≤ 1/2 := (mul_le_mul_of_nonneg_right
      (hsKH.trans (show Real.sqrt H ≤ M by dsimp [M]; linarith)) (by positivity)).trans
        (hMs.trans (by norm_num))
    have hKy : K*|p.1|^(ce^2+1) ≤ 1/8 :=
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hx hx1 hβq) hK.le).trans hKs
    have hv0 : p.2 < 0 := by
      rw [hv,Riid288.vCurve_eq ha0]
      exact neg_neg_of_pos (mul_pos hK (Real.rpow_pos_of_pos hx _))
    have hy : |p.2| = K*|p.1|^(ce^2+2) := by
      rw [hv,Riid288.vCurve_eq ha0,abs_neg,abs_of_nonneg (by positivity)]
    have hsy : |p.2| ≤ |p.1|/8 := by
      rw [hy,show ce^2+2 = (ce^2+1)+1 by ring,Real.rpow_add_one hx.ne']
      nlinarith only [mul_le_mul_of_nonneg_right hKy hx.le]
    have hrad : A*|p.1|^3 ≤ |p.1|/8 := by
      have h := (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_ge hx hx1 hβ2) hA.le).trans hAs
      rw [Real.rpow_two] at h
      nlinarith only [mul_le_mul_of_nonneg_right h hx.le]
    have hrad' := (abs_le.mp (hdata p hp).2.2.2.2.1).1
    rw [abs_of_neg hu.2] at hrad hsy hrad'
    rw [abs_of_neg hv0] at hsy
    refine ⟨⟨hu.1,hu.2,by linarith,hv.le⟩,⟨hu.1,hu.2,hv.ge,hv0⟩,?_,hx1,hAs,hKs'⟩
    linarith
  obtain ⟨hθ,hφ,_,_⟩ := HT c hc eps heT uIn huT Ω r φ hsol hdata
  have hΦ2 := Duphia302.phiA_contDiffOn_two hce ha1 hΛ huIn.2 θC φC hθ hφ
  obtain ⟨hvc,hR,hφa,hθa,hra⟩ :=
    Phia285.approximation_square_parameter (c := |ce|) (d := ce)
      (Λ := Λ) (uIn := uIn) (sq_abs ce) θC φC
  have hθ' : ContDiffOn ℝ 1 θC (Ico (vCurve |ce| Λ uIn) 0) := by rwa [hvc]
  obtain ⟨_,hder⟩ := Rii295.phiA_contDiffOn_and_partialV_arbitraryC
    (abs_pos.mpr hce) ((sq_abs ce).trans_lt ha1) hΛ huIn.2 θC φC hθ' (hφ.of_le (by norm_num))
  have hder' (p : ℝ × ℝ) (hp : p ∈ R) :
      partialV R Φ p = thetaA ce Λ θC p*dvRA ce Λ p / Real.sqrt (-p.1/2) := by
    have hp' : p ∈ regionII |ce| Λ uIn := by rwa [hR]
    have hd := hder p hp'
    change partialV (regionII |ce| Λ uIn) (phiA |ce| Λ θC φC) p =
      thetaA |ce| Λ θC p*dvRA |ce| Λ p / Real.sqrt (-p.1/2) at hd
    rw [hR,hφa,hθa,hra] at hd
    exact hd
  exact ⟨hΦ2,curveScalarError_of_geometry hΛ hA hH0 ha ha1 hKH hsol hdata hΦ2 hder' hgeom⟩

private theorem curveOutgoingScalarSize {c Λ uIn A H u : ℝ} {D : Set (ℝ × ℝ)}
    {Ω r φ : ℝ × ℝ → ℝ} (hΛ : Λ < 0) (hA : 0 ≤ A) (hc : 0 < c^2)
    (hc1 : c^2 < 1) (hK : Riid288.curveK c Λ ≤ H) (hu : u ∈ Ico uIn 0)
    (hu1 : |u| ≤ 1) (hdata : HasCurveCData c Λ uIn D A Ω r φ) :
    let v := vCurve c Λ u
    |partialV D φ (u,v)| ≤ (1+A*Real.sqrt H)* (|u|^(-(1/2):ℝ)*|v|^(-(1/2):ℝ)) := by
  intro v
  have hu0 := hu.2
  have hx := abs_pos.mpr hu0.ne
  have hK0 := Riid288.curveK_pos c hΛ
  have hv0 : v < 0 := by
    change vCurve c Λ u < 0
    rw [Riid288.vCurve_eq hc]
    exact neg_neg_of_pos (mul_pos hK0 (Real.rpow_pos_of_pos hx _))
  have hy := abs_pos.mpr hv0.ne
  have hY : |v| = Riid288.curveK c Λ*|u|^(c^2+2) := by
    change |vCurve c Λ u| = _
    rw [Riid288.vCurve_eq hc,abs_neg,abs_of_nonneg (by positivity)]
  have hvc : (u,v) ∈ curveC c Λ uIn := Riid288.mem_curveC_iff_vCurve.mpr ⟨hu,rfl⟩
  have hdev := (hdata (u,v) hvc).2.2.1
  change |partialV D φ (u,v)-c/(|v|+Real.sqrt (u*v))| ≤ A*|u|^(1-alphaC c) at hdev
  have hcabs : |c| ≤ 1 := by nlinarith only [sq_abs c,abs_nonneg c,hc1]
  have hs : Real.sqrt (u*v) = |u|^(1/2:ℝ)*|v|^(1/2:ℝ) := by
    rw [← Real.sqrt_eq_rpow,← Real.sqrt_eq_rpow,← Real.sqrt_mul hx.le,
      abs_of_neg hu0,abs_of_neg hv0,neg_mul_neg]
  have hlead : |c/(|v|+Real.sqrt (u*v))| ≤ |u|^(-(1/2):ℝ)*|v|^(-(1/2):ℝ) := by
    have hprod : 0 < |u|^(1/2:ℝ)*|v|^(1/2:ℝ) :=
      mul_pos (Real.rpow_pos_of_pos hx _) (Real.rpow_pos_of_pos hy _)
    have hden : 0 < |v|+|u|^(1/2:ℝ)*|v|^(1/2:ℝ) := add_pos hy hprod
    rw [abs_div,hs,abs_of_pos hden,Real.rpow_neg hx.le,Real.rpow_neg hy.le]
    calc
      _ ≤ 1/(|v|+|u|^(1/2:ℝ)*|v|^(1/2:ℝ)) := div_le_div_of_nonneg_right hcabs hden.le
      _ ≤ 1/(|u|^(1/2:ℝ)*|v|^(1/2:ℝ)) :=
        one_div_le_one_div_of_le hprod (le_add_of_nonneg_left hy.le)
      _ = _ := by rw [one_div,mul_inv_rev,mul_comm]
  have hsY : |v|^(1/2:ℝ) ≤ Real.sqrt H*|u|^((c^2+2)/2) := by
    rw [hY,Real.mul_rpow hK0.le (Real.rpow_nonneg hx.le _),← Real.rpow_mul hx.le,← Real.sqrt_eq_rpow,
      show (c^2+2)*(1/2) = (c^2+2)/2 by ring]
    exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hK) (Real.rpow_nonneg hx.le _)
  have hα : alphaC c ≤ 2 := by
    unfold alphaC
    nlinarith only [mul_nonneg (sub_nonneg.mpr hc1.le) (show 0 ≤ c^2+2 by positivity)]
  have hweak : |u|^(1-alphaC c+(c^2+2)/2) ≤ |u|^(-(1/2):ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge hx hu1 (by linarith)
  have hrem : |u|^(1-alphaC c) ≤
      Real.sqrt H*(|u|^(-(1/2):ℝ)*|v|^(-(1/2):ℝ)) := by
    rw [Real.rpow_neg hy.le,← mul_assoc,← div_eq_mul_inv,le_div_iff₀ (Real.rpow_pos_of_pos hy _)]
    calc
      _ ≤ |u|^(1-alphaC c)*(Real.sqrt H*|u|^((c^2+2)/2)) :=
        mul_le_mul_of_nonneg_left hsY (Real.rpow_nonneg hx.le _)
      _ = Real.sqrt H*|u|^(1-alphaC c+(c^2+2)/2) := by rw [Real.rpow_add hx]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hweak (Real.sqrt_nonneg _)
  calc
    _ ≤ |partialV D φ (u,v)-c/(|v|+Real.sqrt (u*v))|+|c/(|v|+Real.sqrt (u*v))| := by
      simpa only [sub_add_cancel] using abs_add_le
        (partialV D φ (u,v)-c/(|v|+Real.sqrt (u*v))) (c/(|v|+Real.sqrt (u*v)))
    _ ≤ A*(Real.sqrt H*(|u|^(-(1/2):ℝ)*|v|^(-(1/2):ℝ)))+
        |u|^(-(1/2):ℝ)*|v|^(-(1/2):ℝ) :=
      add_le_add (hdev.trans (mul_le_mul_of_nonneg_left hrem hA)) hlead
    _ = _ := by ring

private theorem curveOutgoingFluxWeight {n m X Y Z K : ℝ}
    (hm : (199/50:ℝ) ≤ m) (hmn : m ≤ n)
    (hX : 0 < X) (hY : 0 < Y) (hK : 0 < K) {H : ℝ} (hH : 1 ≤ H) (hKH : K ≤ H) :
    let a := RiiEps.squareParameter m
    let α := RiiEps.alphaParameter m
    Z = Y^(1-a) → Z = K*X^(2-α) →
    Z^(2*m-1)*(X^(-(1/2):ℝ)*Y^(-(1/2):ℝ))*X^(2-α) ≤
      H^n*Z^(m*(4*m-1)/(6*m-1)) := by
  intro a α hZ hcurve
  have hm0 : 0 < m := by linarith
  have hZ0 : 0 < Z := by rw [hZ]; exact Real.rpow_pos_of_pos hY _
  let β := 2-α
  let z := (3/2-α)/β
  let e := m*(4*m-1)/(6*m-1)
  have haeq : 1-a = 1/(2*m) := by dsimp [a,RiiEps.squareParameter]; ring
  have hβid : β = (6*m-1)/(4*m^2) := by
    dsimp [β,α,a,RiiEps.alphaParameter,RiiEps.squareParameter]
    field_simp
    ring
  have hβ : 0 < β := by rw [hβid]; exact div_pos (by linarith) (by positivity)
  have hz : z ≤ 0 := div_nonpos_of_nonpos_of_nonneg
    (by dsimp [α]; linarith only [(RiiEps.real_bulk_ranges hm).2.2.1]) hβ.le
  have he : m-1+z = e := by
    dsimp [z,e]
    rw [hβid]
    dsimp [α,a,RiiEps.alphaParameter,RiiEps.squareParameter]
    field_simp [(show 6*m-1 ≠ 0 by linarith)]
    ring_nf
    field_simp [(show -1+m*6 ≠ 0 by linarith)]
    ring
  have he0 : 0 ≤ e := by dsimp [e]; exact div_nonneg (mul_nonneg hm0.le (by linarith)) (by linarith)
  have hKpower : K^(-z) ≤ H^n :=
    (Real.rpow_le_rpow hK.le hKH (neg_nonneg.mpr hz)).trans
      (Real.rpow_le_rpow_of_exponent_le hH (by linarith only [he,he0,hmn]))
  have hYpower : Y^(-(1/2):ℝ) = Z^(-m) := by
    rw [hZ,← Real.rpow_mul hY.le,haeq,show 1/(2*m)*(-m) = -(1/2) by field_simp]
  have hXpower : X^(3/2-α) = K^(-z)*Z^z := by
    rw [hcurve,Real.mul_rpow hK.le (Real.rpow_nonneg hX.le _), ← Real.rpow_mul hX.le,
      ← mul_assoc,Real.rpow_neg hK.le,inv_mul_cancel₀ (Real.rpow_pos_of_pos hK _).ne',one_mul]
    congr 1
    dsimp [z,β]
    field_simp [(show 2-α ≠ 0 from hβ.ne')]
  calc
    _ = (Z^(2*m-1)*Z^(-m))*(X^(-(1/2):ℝ)*X^(2-α)) := by rw [hYpower]; ring
    _ = Z^(m-1)*X^(3/2-α) := by
      rw [← Real.rpow_add hZ0,← Real.rpow_add hX,
        show 2*m-1+(-m) = m-1 by ring,show -(1/2)+(2-α) = 3/2-α by ring]
    _ = K^(-z)*Z^e := by
      rw [hXpower]
      calc
        _ = K^(-z)*(Z^(m-1)*Z^z) := by ring
        _ = _ := by rw [← Real.rpow_add hZ0,he]
    _ ≤ _ := mul_le_mul_of_nonneg_right hKpower (Real.rpow_nonneg hZ0.le _)

/-- Graph node P:region-ii-epsilon-part-1-proposition#existence-and-c3-uV-eps,
RR-64-A (B2–B3), arXiv v1 L.1571–1587: absolute matching-curve traces in
the real power coordinate. The outgoing trace includes its exact chart
Jacobian, and the incoming trace retains the physical u derivative. -/
theorem firstStrip_curveFluxTraces_uniform (n Λ A : ℝ) (hn : 4 ≤ n)
    (hΛ : Λ < 0) (hA : 0 < A) :
    ∃ U > 0, ∃ E > 0, ∃ B > 0,
      ∀ c : ℝ, c^2 = 1-1/(2*n) → ∀ eps ∈ Icc (0:ℝ) E,
      let ce := cEps c eps
      let a := ce^2
      let m := 1/(2*(1-a))
      ∀ uIn ∈ Ico (-U) 0, ∀ Ω r φ : ℝ × ℝ → ℝ,
      let RI := regionI ce Λ uIn
      let R := regionII ce Λ uIn
      let θC := fun v => Real.sqrt (r (uCurve ce Λ v,v)) *
        partialV RI φ (uCurve ce Λ v,v) / partialV RI r (uCurve ce Λ v,v)
      let φC := fun u => φ (u,vCurve ce Λ u)
      let Φ := phiA ce Λ θC φC
      IsDoubleNullSolution 2 Λ RI Ω r φ → HasCurveCData ce Λ uIn RI A Ω r φ →
      ∀ u ∈ Ico uIn 0,
      let v := vCurve ce Λ u
      let V := negativePowerChart (1-a) v
      |2*m*|V|^(2*m-1)*(partialV RI φ (u,v)-partialV R Φ (u,v))| ≤
        B*|V|^(m*(4*m-1)/(6*m-1)) ∧
      |partialU RI φ (u,v)-partialU R Φ (u,v)| ≤ B*|u|^(1-alphaC ce) := by
  obtain ⟨UC,hUC,EC,hEC,C,hC,HC⟩ := firstStrip_curveScalarError_uniform n Λ A hn hΛ hA
  obtain ⟨EW,hEW,_,HW⟩ := firstStrip_perturbedIndexWindow n hn
  let H := max 1 (|Λ|^2)
  have hH : 1 ≤ H := le_max_left _ _
  have hH0 : 0 < H := by linarith
  have hn0 : 0 < n := by linarith
  let B₁ := 2*n*C*(1+A*Real.sqrt H)*H^n
  let B₂ := C*(1+A+Real.sqrt H)
  let B := B₁+B₂
  have hB₁ : 0 ≤ B₁ := by dsimp [B₁]; positivity
  have hB₂ : 0 < B₂ := by dsimp [B₂]; positivity
  have hB : 0 < B := by dsimp [B]; positivity
  refine ⟨min UC 1,lt_min hUC one_pos,min EC EW,lt_min hEC hEW,B,hB,?_⟩
  intro c hc eps heps ce a m uIn huIn Ω r φ RI R θC φC Φ hsol hdata u hu v V
  have heC : eps ∈ Icc (0:ℝ) EC := ⟨heps.1,heps.2.trans (min_le_left _ _)⟩
  have heW : eps ∈ Icc (0:ℝ) EW := ⟨heps.1,heps.2.trans (min_le_right _ _)⟩
  have huC : uIn ∈ Ico (-UC) 0 := ⟨by linarith [huIn.1,min_le_left UC 1],huIn.2⟩
  obtain ⟨ha,ha1,hml,hmn,hsquare⟩ := HW c hc eps heW
  change 3/4 ≤ a at ha
  change a < 1 at ha1
  change n-0.02 ≤ m at hml
  change m ≤ n at hmn
  change RiiEps.squareParameter m = a at hsquare
  have hm := RiiEps.real_parameter_lower hn hml
  have hm0 : 0 < m := by linarith
  have ha0 : 0 < a := by linarith
  have hce : ce ≠ 0 := sq_pos_iff.mp ha0
  have hX := abs_pos.mpr hu.2.ne
  have hX1 : |u| ≤ 1 := by rw [abs_of_neg hu.2]; linarith [huIn.1,min_le_right UC 1,hu.1]
  have hK : Riid288.curveK ce Λ ≤ H :=
    (firstStrip_curveCoefficient_uniform (c := c) (eps := eps) hΛ ha).2
  have hsK := Real.sqrt_le_sqrt hK
  have hv : v < 0 := by
    simpa only [Eps290.vCurveEps_eq_vCurve] using vCurveEps_neg c Λ eps u hΛ hce hu.2
  have hY := abs_pos.mpr hv.ne
  have hV : |V| = |v|^(1-a) := by
    dsimp [V,negativePowerChart]
    rw [abs_neg,abs_of_nonneg (Real.rpow_nonneg (neg_pos.mpr hv).le _),abs_of_neg hv]
  have hα : RiiEps.alphaParameter m = alphaC ce := by
    dsimp [RiiEps.alphaParameter,alphaC]
    rw [hsquare]
  let K := (curveCoeffEps c Λ eps)^(1-a)
  have hk := firstStripPower_coefficient_uniform (c := c) (eps := eps) hΛ ha ha1
  have hVC : |V| = K*|u|^(2-alphaC ce) := by
    have h := firstStripPower_matchingCurve (eps := eps) hΛ hce u
    rw [Eps290.vCurveEps_eq_vCurve] at h
    change V = -(K*|u|^(2-alphaC ce)) at h
    rw [h,abs_neg,abs_of_nonneg (mul_nonneg hk.1.le (Real.rpow_nonneg hX.le _))]
  have hpow := curveOutgoingFluxWeight (n := n) (m := m) (X := |u|) (Y := |v|)
    (Z := |V|) (K := K) hm hmn hX hY hk.1 hH hk.2
  have hweight := hpow (by simpa only [hsquare] using hV)
    (by simpa only [hα] using hVC)
  obtain ⟨hδV,hδU⟩ := (HC c hc eps heC uIn huC Ω r φ hsol hdata).2 (u,v)
    (Riid288.mem_curveC_iff_vCurve.mpr ⟨hu,rfl⟩)
  have hDv := curveOutgoingScalarSize hΛ hA.le ha0 ha1 hK hu hX1 hdata
  have hDu := (Duphia302.du_phi_curveC_error hce ha ha1 hΛ hA.le hdata hu hX1).2
  have hDu' : |partialU RI φ (u,v)| ≤ (1+A+Real.sqrt H)*|u|⁻¹ :=
    hDu.trans (mul_le_mul_of_nonneg_right (by linarith only [hsK]) (by positivity))
  have hj : 0 ≤ 2*m*|V|^(2*m-1) := by positivity
  have hUa : |u|⁻¹*|u|^(2-alphaC ce) = |u|^(1-alphaC ce) := by
    rw [← Real.rpow_neg_one,← Real.rpow_add hX,show -(1:ℝ)+(2-alphaC ce) = 1-alphaC ce by ring]
  constructor
  · rw [abs_mul,abs_of_nonneg hj,abs_sub_comm]
    calc
      _ ≤ (2*m*|V|^(2*m-1))*(C*|partialV RI φ (u,v)| * |u|^(2-alphaC ce)) :=
        mul_le_mul_of_nonneg_left hδV hj
      _ ≤ 2*m*C*(1+A*Real.sqrt H)*
          (|V|^(2*m-1)*(|u|^(-(1/2):ℝ)*|v|^(-(1/2):ℝ))*|u|^(2-alphaC ce)) := by
        refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hDv hC.le) (Real.rpow_nonneg hX.le _)) hj).trans_eq ?_
        ring
      _ ≤ B₁*|V|^(m*(4*m-1)/(6*m-1)) := by
        have hbound := mul_le_mul_of_nonneg_left (by simpa only [hα] using hweight)
          (show 0 ≤ 2*m*C*(1+A*Real.sqrt H) by positivity)
        refine hbound.trans ?_
        dsimp [B₁]
        have hCoeff : 2*m*C*(1+A*Real.sqrt H) ≤ 2*n*C*(1+A*Real.sqrt H) := by gcongr
        rw [mul_assoc (2*n*C*(1+A*Real.sqrt H)) (H^n)]
        exact mul_le_mul_of_nonneg_right hCoeff
          (mul_nonneg (Real.rpow_nonneg hH0.le n) (Real.rpow_nonneg (abs_nonneg V) _))
      _ ≤ _ := mul_le_mul_of_nonneg_right (by dsimp [B]; linarith) (Real.rpow_nonneg (abs_nonneg V) _)
  · rw [abs_sub_comm]
    refine hδU.trans ?_
    calc
      _ ≤ C*((1+A+Real.sqrt H)*|u|⁻¹)*|u|^(2-alphaC ce) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hDu' hC.le)
          (Real.rpow_nonneg hX.le _)
      _ = B₂*|u|^(1-alphaC ce) := by rw [← hUa]; dsimp [B₂]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by dsimp [B]; linarith)
        (Real.rpow_nonneg hX.le _)

/-- Graph node P:region-ii-epsilon-part-1-proposition#existence-and-c3-uV-eps,
RR-64-A (B2–B3): integrate both real-index scalar error fluxes computed
from the physical Region I matching data. The matching times and
power-chart factors in the outgoing integral are the actual ones. -/
theorem firstStrip_curveBoundaryFlux_uniform (n Λ A : ℝ) (hn : 4 ≤ n)
    (hΛ : Λ < 0) (hA : 0 < A) :
    ∃ U > 0, ∃ E > 0, ∃ B > 0,
      ∀ c : ℝ, c^2 = 1-1/(2*n) → ∀ eps ∈ Icc (0:ℝ) E,
      let ce := cEps c eps
      let a := ce^2
      let m := 1/(2*(1-a))
      ∀ uIn ∈ Ico (-U) 0, ∀ Ω r φ : ℝ × ℝ → ℝ,
      let RI := regionI ce Λ uIn
      let R := regionII ce Λ uIn
      let θC := fun v => Real.sqrt (r (uCurve ce Λ v,v)) *
        partialV RI φ (uCurve ce Λ v,v) / partialV RI r (uCurve ce Λ v,v)
      let φC := fun u => φ (u,vCurve ce Λ u)
      let Φ := phiA ce Λ θC φC
      IsDoubleNullSolution 2 Λ RI Ω r φ → HasCurveCData ce Λ uIn RI A Ω r φ →
      let VC := fun t => negativePowerChart (1-a) (vCurve ce Λ t)
      let w := negativePowerChart (1-a)⁻¹
      let s := fun W => uCurve ce Λ (w W)
      let dV := fun W => 2*m*|W|^(2*m-1) *
        (partialV RI φ (s W,w W)-partialV R Φ (s W,w W))
      let dU := fun t => partialU RI φ (t,vCurve ce Λ t)-partialU R Φ (t,vCurve ce Λ t)
      ∀ u uR : ℝ, uIn ≤ u → u ≤ uR → uR < 0 →
      (∫ W in VC u..VC uR, dV W^2) ≤ B*|u|^(2+(4*m-1)/(4*m^2)) ∧
      (∫ t in u..uR, |t|^a*dU t^2) ≤ B*|u|^((5*m-1)/(2*m^2)) := by
  obtain ⟨UT,hUT,ET,hET,M,hM,HT⟩ := firstStrip_curveFluxTraces_uniform n Λ A hn hΛ hA
  obtain ⟨EW,hEW,_,HW⟩ := firstStrip_perturbedIndexWindow n hn
  let H := max 1 (|Λ|^2)
  have hH : 1 ≤ H := le_max_left _ _
  have hH0 : 0 < H := by linarith
  have hn0 : 0 < n := by linarith
  let B := M^2*H^(2*n+1)+M^2*n
  have hB : 0 < B := by dsimp [B]; positivity
  refine ⟨UT,hUT,min ET EW,lt_min hET hEW,B,hB,?_⟩
  intro c hc eps heps ce a m uIn huIn Ω r φ RI R θC φC Φ hsol hdata VC w s dV dU
    u uR huInu huR huR0
  have heT : eps ∈ Icc (0:ℝ) ET := ⟨heps.1,heps.2.trans (min_le_left _ _)⟩
  have heW : eps ∈ Icc (0:ℝ) EW := ⟨heps.1,heps.2.trans (min_le_right _ _)⟩
  obtain ⟨ha,ha1,hml,hmn,hsquare⟩ := HW c hc eps heW
  change 3/4 ≤ a at ha
  change a < 1 at ha1
  change n-0.02 ≤ m at hml
  change m ≤ n at hmn
  change RiiEps.squareParameter m = a at hsquare
  have hm2 : 2 ≤ m := by linarith
  have ha0 : 0 < ce^2 := by change 0 < a; linarith
  have hce := sq_pos_iff.mp ha0
  have hb : 0 < 1-a := sub_pos.mpr ha1
  let β := 2-RiiEps.alphaParameter m
  let K := (curveCoeffEps c Λ eps)^(1-a)
  have hα : RiiEps.alphaParameter m = alphaC ce := by
    dsimp [RiiEps.alphaParameter,alphaC]
    rw [hsquare]
  have hβ : 0 < β := by
    dsimp [β]
    rw [hα]
    exact (Riid288.curveC_exponents ha ha1).2.1
  have hk := firstStripPower_coefficient_uniform (c := c) (eps := eps) hΛ ha ha1
  have hcurve (t : ℝ) : VC t = -(K*|t|^β) := by
    have H := firstStripPower_matchingCurve (eps := eps) hΛ hce t
    rw [Eps290.vCurveEps_eq_vCurve] at H
    change VC t = -(K*|t|^(2-alphaC ce)) at H
    simpa only [hα,β] using H
  have hV0 : VC uR < 0 := by
    rw [hcurve]
    exact neg_neg_of_pos (mul_pos hk.1 (Real.rpow_pos_of_pos (abs_pos.mpr huR0.ne) _))
  have hu0 : u < 0 := huR.trans_lt huR0
  have hV : VC u ≤ VC uR := by
    rw [hcurve,hcurve,abs_of_neg hu0,abs_of_neg huR0]
    exact neg_le_neg (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (neg_nonneg.mpr huR0.le) (neg_le_neg huR) hβ.le) hk.1.le)
  have htime (W : ℝ) (hW : W ∈ Icc (VC u) (VC uR)) :
      s W ∈ Icc u uR ∧ vCurve ce Λ (s W) = w W ∧ VC (s W) = W := by
    have hp : (u,W) ∈ {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 ≤ uR ∧
        -(K*|p.1|^β) ≤ p.2 ∧ p.2 ≤ -(K*|uR|^β)} := by
      refine ⟨huInu,huR,?_,?_⟩
      · rw [← hcurve]; exact hW.1
      · rw [← hcurve]; exact hW.2
    obtain ⟨t,⟨ht,ht'⟩,_⟩ := realFirstStrip_matchingPoint huR0 hk.1 hβ hp
    have ht0 := ht.2.trans_lt huR0
    have hcurve' : VC t = W := (hcurve t).trans ht'
    have hv0 : vCurve ce Λ t < 0 := by
      simpa only [Eps290.vCurveEps_eq_vCurve] using vCurveEps_neg c Λ eps t hΛ hce ht0
    have hwv : w W = vCurve ce Λ t := by
      rw [← hcurve']
      exact negativePowerChart_inverse hb.ne' hv0
    have hs : s W = t := by
      dsimp only [s]
      rw [hwv,Riid288.uCurve_vCurve ha0 hΛ ht0]
    rw [hs]
    exact ⟨ht,hwv.symm,hcurve'⟩
  have htraces := HT c hc eps heT uIn huIn Ω r φ hsol hdata
  have hflux := Prio12.strip2B_realFirstStripBoundaryEnergy (N := n) (Kmax := H) (M := M)
    hH hM.le (m := m) (K := K) (u := u) (V := VC uR) (t := uR)
    hm2 hmn hk.1 hk.2 huR huR0 hV0.le (F := dV) (G := dU)
  obtain ⟨hO,hI⟩ := hflux
    (by
      change -(K*(-u)^β) ≤ VC uR
      simpa only [hcurve,abs_of_neg hu0] using hV)
    (by
      change ∀ W ∈ Icc (-(K*(-u)^β)) (VC uR), _
      have hl : -(K*(-u)^β) = VC u := by rw [hcurve,abs_of_neg hu0]
      rw [hl]
      intro W hW
      obtain ⟨hs,hws,hvs⟩ := htime W hW
      have hsu : s W ∈ Ico uIn 0 := ⟨huInu.trans hs.1,hs.2.trans_lt huR0⟩
      have H := (htraces (s W) hsu).1
      change |2*m*|VC (s W)|^(2*m-1) *
        (partialV RI φ (s W,vCurve ce Λ (s W))-partialV R Φ (s W,vCurve ce Λ (s W)))| ≤
          M*|VC (s W)|^(m*(4*m-1)/(6*m-1)) at H
      rw [hws,hvs] at H
      exact H)
    (by
      intro t ht
      have H := (htraces t ⟨huInu.trans ht.1,ht.2.trans_lt huR0⟩).2
      change |dU t| ≤ M*|t|^(1-RiiEps.alphaParameter m)
      simpa only [hα] using H)
  have hl : -(K*(-u)^β) = VC u := by rw [hcurve,abs_of_neg hu0]
  change (∫ W in -(K*(-u)^β)..VC uR, dV W^2) ≤ _ at hO
  rw [hl,← abs_of_neg hu0] at hO
  change (∫ t in u..uR, |t|^(RiiEps.squareParameter m)*dU t^2) ≤ _ at hI
  rw [hsquare,← abs_of_neg hu0] at hI
  have hBO : M^2*H^(2*n+1) ≤ B :=
    le_add_of_nonneg_right (show 0 ≤ M^2*n by positivity)
  have hBI : M^2*n ≤ B :=
    le_add_of_nonneg_left (show 0 ≤ M^2*H^(2*n+1) by positivity)
  exact ⟨hO.trans (mul_le_mul_of_nonneg_right hBO (by positivity)),
    hI.trans (mul_le_mul_of_nonneg_right hBI (by positivity))⟩

/-- Graph node P:region-ii-epsilon-part-1-proposition#existence-and-c3-uV-eps,
RR-64-A (B2–B3): if the physical fields extend across the matching curve
in one development, the derivatives entering the actual first-strip
energy identity at the curve are exactly the scalar flux traces
computed from Region I. The domain and reciprocal Jacobian are explicit. -/
theorem firstStrip_curveFlux_derivativeIdentity {c Λ eps uIn uE : ℝ}
    {φ Φ : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (huE : uE < 0) (ha : 3/4 ≤ (cEps c eps)^2)
    (ha1 : (cEps c eps)^2 < 1)
    (huIn : -(max 1 (|Λ|^2))⁻¹ ≤ uIn) :
    let ce := cEps c eps
    let a := ce^2
    let b := 1-a
    let m := 1/(2*b)
    let RI := regionI ce Λ uIn
    let R := regionII ce Λ uIn
    let D := {q : ℝ × ℝ | q ∈ regionIIEps uIn uE c Λ eps ∧ q.2 ≤ vCurveEps c Λ eps uE}
    let E := (fun q : ℝ × ℝ => (q.1,negativePowerChart b q.2)) '' D
    let w := fun q : ℝ × ℝ => (q.1,negativePowerChart b⁻¹ q.2)
    let ψ := fun q => φ (w q)-Φ (w q)
    UniqueDiffOn ℝ RI → UniqueDiffOn ℝ D →
    ContDiffOn ℝ 1 φ (RI ∪ D) → ContDiffOn ℝ 1 Φ R →
    ∀ u ∈ Icc uIn uE,
      let v := vCurve ce Λ u
      let V := negativePowerChart b v
      partialU E ψ (u,V) = partialU RI φ (u,v)-partialU R Φ (u,v) ∧
      partialV E ψ (u,V) =
        2*m*|V|^(2*m-1) * (partialV RI φ (u,v)-partialV R Φ (u,v)) := by
  intro ce a b m RI R D E w ψ hRI hD hφ hΦ u hu v V
  let H := max 1 (|Λ|^2)
  have hH : 1 ≤ H := le_max_left _ _
  have hH0 : 0 < H := by linarith
  have ha0 : 0 < ce^2 := by change 0 < a; linarith
  have hce := sq_pos_iff.mp ha0
  have hb : 0 < b := sub_pos.mpr ha1
  have hu0 : u < 0 := hu.2.trans_lt huE
  have hX := abs_pos.mpr hu0.ne
  have hXH : |u| ≤ H⁻¹ := by
    rw [abs_of_neg hu0]
    change -H⁻¹ ≤ uIn at huIn
    linarith only [huIn,hu.1]
  have hX1 : |u| ≤ 1 := hXH.trans (inv_le_one_of_one_le₀ hH)
  have hK : Riid288.curveK ce Λ ≤ H :=
    (firstStrip_curveCoefficient_uniform (c := c) (eps := eps) hΛ ha).2
  have hK0 := Riid288.curveK_pos ce hΛ
  have hv : v < 0 := by
    simpa only [Eps290.vCurveEps_eq_vCurve] using vCurveEps_neg c Λ eps u hΛ hce hu0
  have hve := vCurveEps_neg c Λ eps uE hΛ hce huE
  have hneg (p : ℝ × ℝ) (hp : p ∈ D) : p.2 < 0 := hp.2.trans_lt hve
  have hsub : D ⊆ R := fun p hp => Eps290.regionIIEps_mem_regionII huE hp.1 (hneg p hp)
  have hvCurve : vCurveEps c Λ eps u = v :=
    congrFun (Eps290.vCurveEps_eq_vCurve c Λ eps) u
  have hveCurve : vCurveEps c Λ eps uE = vCurve ce Λ uE :=
    congrFun (Eps290.vCurveEps_eq_vCurve c Λ eps) uE
  have hvle : v ≤ vCurveEps c Λ eps uE := by
    change vCurve ce Λ u ≤ vCurveEps c Λ eps uE
    rw [hveCurve,Riid288.vCurve_eq ha0,Riid288.vCurve_eq ha0,abs_of_neg hu0,abs_of_neg huE]
    exact neg_le_neg (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (neg_nonneg.mpr huE.le) (neg_le_neg hu.2) (by positivity)) hK0.le)
  have hpD : (u,v) ∈ D := ⟨⟨hu.1,hu.2,hvCurve.le,hv.le⟩,hvle⟩
  have hvabs : |v| = Riid288.curveK ce Λ*|u|^(a+2) := by
    change |vCurve ce Λ u| = _
    rw [Riid288.vCurve_eq ha0,abs_neg,abs_of_nonneg (by positivity)]
  have hvu : |v| ≤ |u| := by
    have hpow : |u|^(a+1) ≤ |u| :=
      (Real.rpow_le_rpow_of_exponent_ge hX hX1 (show 1 ≤ a+1 by linarith)).trans_eq
        (Real.rpow_one _)
    have hbound : Riid288.curveK ce Λ*|u|^(a+1) ≤ 1 := calc
      _ ≤ H*H⁻¹ := mul_le_mul hK (hpow.trans hXH) (Real.rpow_nonneg hX.le _) hH0.le
      _ = _ := mul_inv_cancel₀ hH0.ne'
    rw [hvabs,show a+2 = (a+1)+1 by ring,Real.rpow_add_one hX.ne']
    calc
      _ = (Riid288.curveK ce Λ*|u|^(a+1))*|u| := by ring
      _ ≤ _ := mul_le_of_le_one_left hX.le hbound
  have hpRI : (u,v) ∈ RI := by
    rw [abs_of_neg hv,abs_of_neg hu0] at hvu
    exact ⟨hu.1,hu0,neg_le_neg_iff.mp hvu,le_rfl⟩
  have hpR := hsub hpD
  have hφD := hφ.mono (show D ⊆ RI ∪ D from subset_union_right)
  have hΦD := hΦ.mono hsub
  have hφp := hφ.differentiableOn one_ne_zero (u,v) (Or.inr hpD)
  have hΦp := hΦ.differentiableOn one_ne_zero (u,v) hpR
  have hDU : partialU D φ (u,v) = partialU RI φ (u,v) :=
    (Model2.partialU_subset subset_union_right hD hpD hφp).trans
      (Model2.partialU_subset subset_union_left hRI hpRI hφp).symm
  have hDV : partialV D φ (u,v) = partialV RI φ (u,v) :=
    (Model2.partialV_subset subset_union_right hD hpD hφp).trans
      (Model2.partialV_subset subset_union_left hRI hpRI hφp).symm
  have hs := negativePowerChart_partials hb hneg hD hpD
    ((hφD.sub hΦD).differentiableOn one_ne_zero _ hpD)
  have hu' : partialU E ψ (u,V) = partialU D (fun q => φ q-Φ q) (u,v) := hs.1
  have hv' : partialV E ψ (u,V) =
      (b*(-v)^(b-1))⁻¹*partialV D (fun q => φ q-Φ q) (u,v) := hs.2
  have hJ : (b*(-v)^(b-1))⁻¹ = 2*m*|V|^(2*m-1) := by
    have hvV : |V| = |v|^b := by
      change |-(-v)^b| = _
      rw [abs_neg,abs_of_nonneg (Real.rpow_nonneg (neg_pos.mpr hv).le _),abs_of_neg hv]
    have hpow : |V|^(2*m-1) = |v|^a := by
      rw [hvV,← Real.rpow_mul (abs_nonneg _)]
      congr 1
      dsimp [m]
      field_simp [hb.ne']
      dsimp [b]
      ring
    rw [hpow,← abs_of_neg hv]
    have H := firstStripPower_reciprocalJacobian (c := c) (eps := eps) (v := v) ha1
    dsimp only at H
    rw [firstStripPower_exponent ha1] at H
    exact H.symm
  rw [hu',hv',DoubleNull.partialU_sub (hD _ hpD)
    (hφD.differentiableOn one_ne_zero _ hpD) (hΦD.differentiableOn one_ne_zero _ hpD),
    DoubleNull.partialV_sub (hD _ hpD)
      (hφD.differentiableOn one_ne_zero _ hpD) (hΦD.differentiableOn one_ne_zero _ hpD),
    hDU,hDV,hJ,Model2.partialU_subset hsub hD hpD hΦp,Model2.partialV_subset hsub hD hpD hΦp]
  exact ⟨rfl,rfl⟩

end CriticalCollapse.EpsChainB
