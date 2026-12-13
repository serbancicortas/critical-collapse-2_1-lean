module

public import CriticalCollapse.Proofs.EpsChainB.Approximate
public import CriticalCollapse.Proofs.EpsChainB.PowerChartSolution
public import CriticalCollapse.Proofs.EpsChainB.SourcePowerJacobian
public import CriticalCollapse.Proofs.Model2.Restrict
public import CriticalCollapse.Proofs.Phia285.ParameterSign
public import CriticalCollapse.Proofs.RiiOwnerB.ScalarPointwise

@[expose] public section

namespace CriticalCollapse.EpsChainB
open Set NCData RiiX2

/-- Graph node P:region-ii-epsilon-part-1-proposition#existence-and-c3-uV-eps,
RR64B-CLOSE §3.1 (T4), source L.1457–1461: the outgoing derivative of
the actual approximate scalar in physical coordinates has its uniform
inverse-square-root bound at the real parameter. The matching theta
trace is an explicit numerical input. -/
theorem firstStrip_approximateScalarPhysical_uniform
    (c Λ T : ℝ) (hc1 : c^2 < 1) (hΛ : Λ < 0) (hT : 0 ≤ T) :
    ∃ B > 0, ∀ eps ∈ Icc (0:ℝ) 1,
      let ce := cEps c eps
      3/4 ≤ ce^2 → ∀ uIn ∈ Ico (-1:ℝ) 0, ∀ θC φC : ℝ → ℝ,
      ContDiffOn ℝ 1 θC (Ico (vCurve ce Λ uIn) 0) →
      ContDiffOn ℝ 1 φC (Ico uIn 0) →
      (∀ v ∈ Ico (vCurve ce Λ uIn) 0, |θC v| ≤ T*|v|^(-(1/2):ℝ)) →
      let R := regionII ce Λ uIn
      ContDiffOn ℝ 1 (phiA ce Λ θC φC) R ∧
      ∀ p ∈ R, |partialV R (phiA ce Λ θC φC) p| ≤
        B*(|p.1|^(-(1/2):ℝ) * |p.2|^(-(1/2):ℝ)) := by
  let β₀ := 2-c^2*(c^2+1)
  let C := 1+3/β₀
  let B := T*(1+C)+1
  have hβ₀ : 0 < β₀ := by
    dsimp [β₀]
    nlinarith only [mul_pos (sub_pos.mpr hc1) (show 0 < c^2+2 by positivity)]
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hB : 0 < B := by
    dsimp [B]
    linarith [mul_nonneg hT (show 0 ≤ 1+C by positivity)]
  refine ⟨B,hB,?_⟩
  intro eps heps ce ha uIn huIn θC φC hθ hφ hdata R
  have hce : |ce| ≤ |c| := by
    change |(1-eps)*c| ≤ |c|
    rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr heps.2)]
    exact mul_le_of_le_one_left (abs_nonneg c) (by linarith [heps.1])
  have hac : ce^2 ≤ c^2 := by
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg ce) (abs_nonneg c)).mpr hce
  have ha1 := hac.trans_lt hc1
  have ha0 : 0 < ce^2 := by linarith
  have hce0 : ce ≠ 0 := by
    intro hz
    simp [hz] at ha0
  obtain ⟨hvc,hR,hφa,hθa,hra⟩ :=
    Phia285.approximation_square_parameter (c := |ce|) (d := ce)
      (Λ := Λ) (uIn := uIn) (sq_abs ce) θC φC
  have hθ' : ContDiffOn ℝ 1 θC (Ico (vCurve |ce| Λ uIn) 0) := by rwa [hvc]
  obtain ⟨hreg,hder⟩ := Rii295.phiA_contDiffOn_and_partialV_arbitraryC
    (abs_pos.mpr hce0) ((sq_abs ce).trans_lt ha1) hΛ huIn.2 θC φC hθ' hφ
  rw [hR,hφa] at hreg
  have hder' (p : ℝ × ℝ) (hp : p ∈ R) :
      partialV R (phiA ce Λ θC φC) p =
        thetaA ce Λ θC p*dvRA ce Λ p / Real.sqrt (-p.1/2) := by
    have hp' : p ∈ regionII |ce| Λ uIn := by rwa [hR]
    have hd := hder p hp'
    change partialV (regionII |ce| Λ uIn) (phiA |ce| Λ θC φC) p =
      thetaA |ce| Λ θC p*dvRA |ce| Λ p / Real.sqrt (-p.1/2) at hd
    rw [hR,hφa,hθa,hra] at hd
    exact hd
  refine ⟨hreg,?_⟩
  intro p hp
  have hv0 : p.2 < 0 := hp.2.2.2
  have hu0 : p.1 < 0 := hp.2.1
  have hX := abs_pos.mpr hu0.ne
  have hX1 : |p.1| ≤ 1 := by rw [abs_of_neg hu0]; linarith [hp.1,huIn.1]
  have hv : p.2 ∈ Ico (vCurve ce Λ uIn) 0 := by
    refine ⟨?_,hv0⟩
    apply le_trans _ hp.2.2.1
    change vCurve ce Λ uIn ≤ vCurve ce Λ p.1
    rw [Riid288.vCurve_eq ha0,Riid288.vCurve_eq ha0]
    have hmag : |p.1| ≤ |uIn| := by rw [abs_of_neg hu0,abs_of_neg huIn.2]; linarith [hp.1]
    exact neg_le_neg (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (abs_nonneg _) hmag (by positivity)) (Riid288.curveK_pos ce hΛ).le)
  have huc : p.1 ≤ curveU |Λ| (ce^2) p.2 :=
    ((CompRem183.mem_regionII_iff hΛ ha0 hv0).mp hp).2
  obtain ⟨e,he,hexp⟩ := Mixed204.expFactor_slice hΛ ha0 ha1 hv0 huc
  have hβ : β₀ ≤ 2-regionAlpha (ce^2) := by
    unfold β₀ regionAlpha
    nlinarith only [mul_nonneg (sub_nonneg.mpr hac) (show 0 ≤ c^2+ce^2+1 by positivity)]
  have heC : |e| ≤ C := by
    have hq : 0 < 2-regionAlpha (ce^2) := hβ₀.trans_le hβ
    have h₁ : 1/(ce^2+2) ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by nlinarith)
    have h₂ : 3/(2-regionAlpha (ce^2)) ≤ 3/β₀ :=
      div_le_div_of_nonneg_left (by norm_num) hβ₀ hβ
    have h₃ := Real.rpow_le_one hX.le hX1 hq.le
    exact he.trans ((mul_le_mul (add_le_add h₁ h₂) h₃ (by positivity) hC).trans_eq (mul_one _))
  have hfactor : Real.exp (∫ t in uCurve ce Λ p.2..p.1,
      |Λ|/4 * |t| * gammaA ce Λ (t,p.2)) = (1/(2*dvRA ce Λ p))*(1+e) := by
    simp only [Mixed204.uCurve_eq_curveU hΛ.ne ha0 hv0,
      Mixed204.gammaA_eq_rii hΛ.ne ha0 hv0,dvRA]
    exact hexp
  have hdvr : 0 < dvRA ce Λ p := by
    unfold dvRA
    have hh : 0 ≤ 1/2*(4:ℝ)^(-2*ce^2-1/2)*(|Λ|/(ce^2+2)) * |p.2|^(-ce^2) * |p.1|^(ce^2+2) :=
      by positivity
    linarith only [hh]
  have hl : partialV R (phiA ce Λ θC φC) p =
      θC p.2*(1+e)/(2*Real.sqrt (-p.1/2)) := by
    rw [hder' p hp,thetaA,hfactor]
    field_simp [hdvr.ne']
  have hsqrt : 0 < Real.sqrt (-p.1/2) := Real.sqrt_pos.mpr (by linarith)
  have hroot : 1/(2*Real.sqrt (-p.1/2)) ≤ |p.1|^(-(1/2):ℝ) :=
    RiiOwnerB.inverse_sqrt_radius_le hX (by rw [abs_of_neg hu0]; linarith)
  have he' : |1+e| ≤ 1+C := (abs_add_le _ _).trans (by simpa only [abs_one] using add_le_add_right heC 1)
  rw [hl,abs_div,abs_mul,abs_of_pos (mul_pos (by norm_num) hsqrt),div_eq_mul_one_div]
  calc
    _ ≤ (T * |p.2|^(-(1/2):ℝ)*(1+C)) * |p.1|^(-(1/2):ℝ) :=
      mul_le_mul (mul_le_mul (hdata _ hv) he' (abs_nonneg _) (by positivity)) hroot
        (by positivity) (by positivity)
    _ = T*(1+C)*(|p.1|^(-(1/2):ℝ) * |p.2|^(-(1/2):ℝ)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by dsimp [B]; linarith) (by positivity)

/-- Graph node P:region-ii-epsilon-part-1-proposition#existence-and-c3-uV-eps,
RR64B-CLOSE §3.1 (T4): the explicit approximate scalar supplies the
outgoing coefficient and continuity used in the A1 scalar transport
component, on the actual first-strip power image. Its trace regularity
and numerical theta bound are the inputs of the approximate construction. -/
theorem firstStripPower_approximateScalar_uniform
    (c Λ T : ℝ) (hc1 : c^2 < 1) (hΛ : Λ < 0) (hT : 0 ≤ T) :
    ∃ B > 0, ∀ eps ∈ Icc (0:ℝ) 1,
      let ce := cEps c eps
      let a := ce^2
      let m := 1/(2*(1-a))
      3/4 ≤ a → ∀ uIn ∈ Ico (-1:ℝ) 0, ∀ uE < 0, ∀ θC φC : ℝ → ℝ,
      let D := {z : ℝ × ℝ | z ∈ regionIIEps uIn uE c Λ eps ∧ z.2 ≤ vCurveEps c Λ eps uE}
      let E := (fun z : ℝ × ℝ => (z.1,negativePowerChart (1-a) z.2)) '' D
      let w := fun z : ℝ × ℝ => (z.1,negativePowerChart (1-a)⁻¹ z.2)
      let Φa := phiA ce Λ θC φC ∘ w
      UniqueDiffOn ℝ D →
      ContDiffOn ℝ 1 θC (Ico (vCurve ce Λ uIn) 0) →
      ContDiffOn ℝ 1 φC (Ico uIn 0) →
      (∀ v ∈ Ico (vCurve ce Λ uIn) 0, |θC v| ≤ T*|v|^(-(1/2):ℝ)) →
      ContinuousOn (partialV E Φa) E ∧
      ∀ p ∈ E, |partialV E Φa p| ≤ B*(|p.2|^(m-1) * |p.1|^(-(1/2):ℝ)) := by
  obtain ⟨P,hP,HP⟩ := firstStrip_approximateScalarPhysical_uniform c Λ T hc1 hΛ hT
  let N := 1/(2*(1-c^2))
  let B := 2*N*P
  have hN : 0 < N := by dsimp [N]; positivity
  have hB : 0 < B := mul_pos (mul_pos (by norm_num) hN) hP
  refine ⟨B,hB,?_⟩
  intro eps heps ce a m ha uIn huIn uE huE θC φC D E w Φa hU hθ hφ hdata
  have hce : |ce| ≤ |c| := by
    change |(1-eps)*c| ≤ |c|
    rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr heps.2)]
    exact mul_le_of_le_one_left (abs_nonneg c) (by linarith [heps.1])
  have hac : a ≤ c^2 := by
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg ce) (abs_nonneg c)).mpr hce
  have ha1 := hac.trans_lt hc1
  have hcn : cEps c eps ≠ 0 := by
    intro hz
    have : (3/4:ℝ) ≤ 0 := by simpa [a,ce,hz] using ha
    norm_num at this
  have hp := sub_pos.mpr ha1
  have hm : 0 < m := one_div_pos.mpr (by linarith)
  have hmN : m ≤ N := one_div_le_one_div_of_le (by positivity) (by linarith)
  have hD (z : ℝ × ℝ) (hz : z ∈ D) : z.2 < 0 :=
    hz.2.trans_lt (vCurveEps_neg c Λ eps uE hΛ hcn huE)
  have hsub : D ⊆ regionII ce Λ uIn := by
    intro z hz
    refine ⟨hz.1.1,hz.1.2.1.trans_lt huE,?_,hD z hz⟩
    change vCurve (cEps c eps) Λ z.1 ≤ z.2
    rw [← Eps290.vCurveEps_eq_vCurve]
    exact hz.1.2.2.1
  have hE : UniqueDiffOn ℝ E :=
    (negativePowerChart_nullReparam hp hD 2).uniqueDiffOn_image (by norm_num) hU
  obtain ⟨hreg,hbound⟩ := HP eps heps ha uIn huIn θC φC hθ hφ hdata
  have hw (z : ℝ × ℝ) (hz : z ∈ D) :
      w (z.1,negativePowerChart (1-a) z.2) = z :=
    Prod.ext rfl (negativePowerChart_inverse hp.ne' (hD z hz))
  have hmaps : MapsTo w E D := by
    rintro _ ⟨z,hz,rfl⟩
    rw [hw z hz]
    exact hz
  have hsnd : MapsTo Prod.snd E (Iio (0:ℝ)) := by
    rintro _ ⟨z,hz,rfl⟩
    exact (negativePowerChart_diffeomorphism hp 1).mapsTo (hD z hz)
  have hwreg : ContDiffOn ℝ 1 w E := contDiff_fst.contDiffOn.prodMk
    ((negativePowerChart_contDiffOn _ 1).comp contDiff_snd.contDiffOn hsnd)
  have hΦreg : ContDiffOn ℝ 1 Φa E := (hreg.mono hsub).comp hwreg hmaps
  refine ⟨(DoubleNull.contDiffOn_partialV (n := 0) hΦreg hE).continuousOn,?_⟩
  rintro _ ⟨z,hz,rfl⟩
  let V := negativePowerChart (1-a) z.2
  have hzR := hsub hz
  have hd := (hreg.differentiableOn (by norm_num)) z hzR
  have hd' := (negativePowerChart_partials hp hD hU hz (hd.mono hsub)).2
  have hJ : ((1-a)*(-z.2)^((1-a)-1))⁻¹ = 2*m*|z.2|^a := by
    rw [← abs_of_neg (hD z hz)]
    have H := firstStripPower_reciprocalJacobian (c := c) (eps := eps) (v := z.2) ha1
    dsimp only at H
    rw [firstStripPower_exponent ha1] at H
    exact H.symm
  have hV : |V|^(m-1) = |z.2|^(a-1/2) := by
    change |-(-z.2)^(1-a)|^(m-1) = _
    have hpow : (1-a)*(m-1) = a-1/2 := by
      dsimp [m]
      field_simp [hp.ne']
      ring
    rw [abs_neg,abs_of_nonneg (Real.rpow_nonneg (neg_pos.mpr (hD z hz)).le _),
      ← Real.rpow_mul (neg_pos.mpr (hD z hz)).le,hpow,abs_of_neg (hD z hz)]
  change |partialV E Φa (z.1,V)| ≤ B*(|V|^(m-1) * |z.1|^(-(1/2):ℝ))
  rw [hd',Model2.partialV_subset hsub hU hz hd,hJ,abs_mul,abs_of_nonneg (by positivity),hV]
  have hmonomial : |z.2|^a * |z.2|^(-(1/2):ℝ) = |z.2|^(a-1/2) :=
    (Real.rpow_add (abs_pos.mpr (hD z hz).ne) _ _).symm
  calc
    _ ≤ (2*m*|z.2|^a)*(P*(|z.1|^(-(1/2):ℝ) * |z.2|^(-(1/2):ℝ))) :=
      mul_le_mul_of_nonneg_left (hbound z hzR) (by positivity)
    _ = (2*m*P)*(|z.2|^(a-1/2) * |z.1|^(-(1/2):ℝ)) := by
      rw [← hmonomial]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by dsimp [B]; nlinarith [mul_le_mul_of_nonneg_right hmN hP.le])
      (by positivity)

end CriticalCollapse.EpsChainB
