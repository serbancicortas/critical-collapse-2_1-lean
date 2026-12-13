module

public import CriticalCollapse.Proofs.EpsChainB.PerturbedIndexWindow
public import CriticalCollapse.Proofs.EpsChainB.RealScalarWeight
public import CriticalCollapse.Proofs.Rii283.CurveInputs
public import CriticalCollapse.Proofs.Rii283.CurveCalculus
public import CriticalCollapse.Proofs.Rii283.BoundaryControl
public import CriticalCollapse.Proofs.Duphia302.Regularity
public import CriticalCollapse.Proofs.Riia291.Smallness

@[expose] public section

namespace CriticalCollapse.EpsChainB
open Set

/-- Graph node P:region-ii-epsilon-part-1-proposition#existence-and-c3-uV-eps,
RR64B-CLOSE §§3.1 (T4) and 4.1–4.2, source L.1305–1311 and L.1427–1433:
the complete source curve-data predicate supplies the regularity and
numerical matching traces of the actual approximate scalar at real
n_epsilon. A is a standing parameter before all cutoffs. The same
solution fields and their original Region I derivative domain are used
throughout; no numerical theta or tangential derivative row is assumed. -/
theorem firstStrip_sourceTraces_uniform (n Λ A : ℝ) (hn : 4 ≤ n)
    (hΛ : Λ < 0) (hA : 0 < A) :
    ∃ U > 0, ∃ E > 0, ∃ L > 0,
      ∀ c : ℝ, c^2 = 1-1/(2*n) → ∀ eps ∈ Icc (0:ℝ) E,
      let ce := NCData.cEps c eps
      ∀ uIn ∈ Ico (-U) 0, ∀ Ω r φ : ℝ × ℝ → ℝ,
      let RI := regionI ce Λ uIn
      let θC := fun v => Real.sqrt (r (uCurve ce Λ v,v)) *
        partialV RI φ (uCurve ce Λ v,v) / partialV RI r (uCurve ce Λ v,v)
      let φC := fun u => φ (u,vCurve ce Λ u)
      IsDoubleNullSolution 2 Λ RI Ω r φ →
      HasCurveCData ce Λ uIn RI A Ω r φ →
      ContDiffOn ℝ 1 θC (Ico (vCurve ce Λ uIn) 0) ∧
      ContDiffOn ℝ 2 φC (Ico uIn 0) ∧
      (∀ v ∈ Ico (vCurve ce Λ uIn) 0, |θC v| ≤ 3 * |v|^(-(1/2):ℝ)) ∧
      (∀ u ∈ Ico uIn 0, |derivWithin φC (Ico uIn 0) u| ≤ L * |u|⁻¹) := by
  let q := 1-1/(2*n)
  let β₀ := 2-q*(q+1)
  have hn0 : 0 < n := by linarith
  have hq0 : 0 < q := by
    have hh : 1/(2*n) ≤ 1/8 := (div_le_iff₀ (by positivity)).mpr (by linarith)
    dsimp [q]; linarith
  have hq1 : q < 1 := by dsimp [q]; linarith only [one_div_pos.mpr (show 0 < 2*n by positivity)]
  have hβ₀ : 0 < β₀ := by
    dsimp [β₀]
    nlinarith only [mul_pos (sub_pos.mpr hq1) (show 0 < q+2 by linarith)]
  let H := max 1 (|Λ|^2)
  let M := A+H+Real.sqrt H+1
  have hH : 1 ≤ H := le_max_left _ _
  have hM : 0 < M := by dsimp [M]; positivity
  obtain ⟨U₀,hU₀,HU₀⟩ := Riia291.power_absorb (a := 0) (b := β₀) hβ₀ hM
    (show (0:ℝ) < 1/8 by norm_num)
  obtain ⟨E,hE,hE1,HE⟩ := firstStrip_perturbedIndexWindow n hn
  let U := min U₀ 1
  let C := 24*(1+A*H)
  let L := (1+C)*(1+A)
  have hC : 0 < C := by dsimp [C]; positivity
  have hL : 0 < L := by dsimp [L]; positivity
  refine ⟨U,lt_min hU₀ one_pos,E,hE,L,hL,?_⟩
  intro c hc eps heps ce uIn huIn Ω r φ RI θC φC hsol hdata
  obtain ⟨ha,ha1,_,_,_⟩ := HE c hc eps heps
  change 3/4 ≤ ce^2 at ha
  change ce^2 < 1 at ha1
  have hce : ce ≠ 0 := by intro hz; rw [hz] at ha; norm_num at ha
  have ha0 : 0 < ce^2 := by linarith
  have heps1 : eps ≤ 1 := heps.2.trans hE1
  have haq : ce^2 ≤ q := by
    change ((1-eps)*c)^2 ≤ q
    rw [mul_pow,show c^2 = q from hc]
    exact mul_le_of_le_one_left hq0.le
      (by nlinarith [mul_nonneg heps.1 (show 0 ≤ 2-eps by linarith)])
  let β := 2-alphaC ce
  have hβ : 0 < β := by
    dsimp [β,alphaC]
    nlinarith only [mul_pos (sub_pos.mpr ha1) (show 0 < ce^2+2 by positivity)]
  have hβlo : β₀ ≤ β := by
    dsimp [β₀,β,alphaC]
    nlinarith only [mul_nonneg (sub_nonneg.mpr haq) (show 0 ≤ q+ce^2+1 by positivity)]
  let K := Riid288.curveK ce Λ
  have hK : 0 < K := Riid288.curveK_pos ce hΛ
  have hKH : K ≤ H := (firstStrip_curveCoefficient_uniform (c := c) (eps := eps) hΛ ha).2
  have hsKH : Real.sqrt K ≤ Real.sqrt H := Real.sqrt_le_sqrt hKH
  have hAM : A ≤ M := by dsimp [M]; linarith [Real.sqrt_nonneg H]
  have hKM : K ≤ M := hKH.trans (by dsimp [M]; linarith [Real.sqrt_nonneg H])
  have hsKM : Real.sqrt K ≤ M := hsKH.trans (by dsimp [M]; linarith)
  have hpoint (p : ℝ × ℝ) (hp : p ∈ curveC ce Λ uIn) :
      p ∈ RI ∧ 0 < r p ∧ 0 < partialV RI r p ∧
      |p.1| ≤ 1 ∧ A*|p.1|^β ≤ 1/8 ∧ Real.sqrt K*|p.1|^β ≤ 1/2 := by
    obtain ⟨hu,hv⟩ := Riid288.mem_curveC_iff_vCurve.mp hp
    have hx : 0 < |p.1| := abs_pos.mpr hu.2.ne
    have hxU : |p.1| ≤ U := by rw [abs_of_neg hu.2]; linarith [huIn.1,hu.1]
    have hx1 : |p.1| ≤ 1 := hxU.trans (min_le_right _ _)
    have hMs : M*|p.1|^β ≤ 1/8 := by
      have hs := HU₀ |p.1| hx (hxU.trans (min_le_left _ _))
      simp only [Real.rpow_zero,mul_one] at hs
      exact (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_ge hx hx1 hβlo) hM.le).trans hs
    have hAs : A*|p.1|^β ≤ 1/8 :=
      (mul_le_mul_of_nonneg_right hAM (by positivity)).trans hMs
    have hKs : K*|p.1|^β ≤ 1/8 :=
      (mul_le_mul_of_nonneg_right hKM (by positivity)).trans hMs
    have hsKs : Real.sqrt K*|p.1|^β ≤ 1/2 := by
      have hh := (mul_le_mul_of_nonneg_right hsKM (show 0 ≤ |p.1|^β by positivity)).trans hMs
      linarith
    have he : β ≤ ce^2+1 := by dsimp [β,alphaC]; nlinarith only [ha,sq_nonneg (ce^2)]
    have hKy : K*|p.1|^(ce^2+1) ≤ 1/8 :=
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hx hx1 he) hK.le).trans hKs
    have hy : |p.2| = K*|p.1|^(ce^2+2) := by
      rw [hv,Riid288.vCurve_eq ha0,abs_neg,abs_of_nonneg (by positivity)]
    have hv0 : p.2 < 0 := by
      rw [hv,Riid288.vCurve_eq ha0]
      exact neg_neg_of_pos (mul_pos hK (Real.rpow_pos_of_pos hx _))
    have hsmallY : |p.2| ≤ |p.1|/8 := by
      rw [hy,show ce^2+2 = (ce^2+1)+1 by ring,Real.rpow_add_one hx.ne']
      nlinarith only [mul_le_mul_of_nonneg_right hKy hx.le]
    have hpRI : p ∈ RI := by
      refine ⟨hu.1,hu.2,?_,?_⟩
      · rw [abs_of_neg hv0,abs_of_neg hu.2] at hsmallY
        linarith
      · change p.2 ≤ vCurve ce Λ p.1
        exact hv.le
    have hrad : A*|p.1|^3 ≤ |p.1|/8 := by
      have hb2 : β ≤ 2 := by
        have hh : 0 ≤ alphaC ce := by unfold alphaC; positivity
        dsimp [β]; linarith
      have hh : A*|p.1|^(2:ℕ) ≤ 1/8 := by
        rw [← Real.rpow_natCast]
        exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hx hx1 hb2) hA.le).trans hAs
      nlinarith only [mul_le_mul_of_nonneg_right hh hx.le]
    have hrerr := (hdata p hp).2.2.2.2.1
    have hrv := (hdata p hp).2.2.2.2.2.2.1
    have hrpos : 0 < r p := by
      have hh := (abs_le.mp hrerr).1
      rw [abs_of_neg hu.2] at hh
      rw [abs_of_neg hv0,abs_of_neg hu.2] at hsmallY
      rw [abs_of_neg hu.2] at hrad hx
      linarith
    have hdvpos : 0 < partialV RI r p := by
      have hh := (abs_le.mp hrv).1
      change A*|p.1|^(2-alphaC ce) ≤ 1/8 at hAs
      linarith
    exact ⟨hpRI,hrpos,hdvpos,hx1,hAs,hsKs⟩
  have hcurve : ∀ p ∈ curveC ce Λ uIn,
      p ∈ RI ∧ 0 < r p ∧ 0 < partialV RI r p :=
    fun p hp => ⟨(hpoint p hp).1,(hpoint p hp).2.1,(hpoint p hp).2.2.1⟩
  have hreg := Rii283.scalarApproxOnCurveC_trace_regularity hce hΛ huIn.2 Ω r φ hsol hcurve
  have hφC2 : ContDiffOn ℝ 2 φC (Ico uIn 0) :=
    Duphia302.phiC_contDiffOn_two hce RI φ hsol.2.2.2.2.1 (fun u hu =>
      (hpoint (u,vCurve ce Λ u) (Riid288.mem_curveC_iff_vCurve.mpr ⟨hu,rfl⟩)).1)
  refine ⟨hreg.1,hφC2,?_,?_⟩
  · intro v hv
    let p := (uCurve ce Λ v,v)
    have hp : p ∈ curveC ce Λ uIn := (Riid288.mem_curveC_iff_uCurve ha0 hΛ huIn.2).2 ⟨hv,rfl⟩
    have hpt := hpoint p hp
    have hy : 0 < |v| := abs_pos.mpr hv.2.ne
    have hdvr := (hdata p hp).2.2.2.2.2.2.1
    have hθ := (hdata p hp).2.2.2.1
    have hrv : 3/8 ≤ partialV RI r p := by
      have hh := (abs_le.mp hdvr).1
      have hs := hpt.2.2.2.2.1
      change A*|p.1|^(2-alphaC ce) ≤ 1/8 at hs
      linarith
    have hθupper : (θC v)^2*partialV RI r p ≤ (9/8)*|v|⁻¹ := by
      have hh := (abs_le.mp hθ).2
      change (θC v)^2*partialV RI r p-ce^2/|v| ≤
        A*(|p.1|^β*|v|^(-1:ℝ)) at hh
      rw [← mul_assoc] at hh
      have hs := mul_le_mul_of_nonneg_right hpt.2.2.2.2.1 (inv_nonneg.mpr hy.le)
      rw [Real.rpow_neg_one] at hh
      have hcY : ce^2/|v| ≤ |v|⁻¹ := by
        rw [div_eq_mul_inv]
        exact mul_le_of_le_one_left (inv_nonneg.mpr hy.le) ha1.le
      linarith
    have hθsq : (θC v)^2 ≤ 3*|v|⁻¹ := by
      nlinarith only [hθupper,mul_le_mul_of_nonneg_right hrv (sq_nonneg (θC v))]
    have hpow : (|v|^(-(1/2):ℝ))^2 = |v|⁻¹ := by
      rw [← Real.rpow_mul_natCast hy.le _ 2]
      convert Real.rpow_neg_one (|v|) using 1
      norm_num
    apply (sq_le_sq₀ (abs_nonneg _) (show 0 ≤ 3*|v|^(-(1/2):ℝ) by positivity)).mp
    rw [sq_abs,mul_pow,hpow]
    nlinarith only [hθsq,inv_nonneg.mpr hy.le]
  · intro u hu
    let p := (u,vCurve ce Λ u)
    have hp : p ∈ curveC ce Λ uIn := Riid288.mem_curveC_iff_vCurve.mpr ⟨hu,rfl⟩
    have hpt := hpoint p hp
    have hx : 0 < |u| := abs_pos.mpr hu.2.ne
    have hx1 : |u| ≤ 1 := hpt.2.2.2.1
    have hY : |p.2| = K*|u|^(ce^2+2) := by
      rw [show p.2 = vCurve ce Λ u from rfl,Riid288.vCurve_eq ha0,abs_neg,abs_of_nonneg (by positivity)]
    have hv0 : p.2 < 0 := by
      rw [show p.2 = vCurve ce Λ u from rfl,Riid288.vCurve_eq ha0]
      exact neg_neg_of_pos (mul_pos hK (Real.rpow_pos_of_pos hx _))
    have hsqrt := (Riid288.curveC_sqrt_ratio hΛ ha ha1 hu.2 hv0 hY hx1).2.2.2.2
    have hcurveSmall : K^(1/2:ℝ)*|p.1|^(2-alphaC ce) ≤ 1/2 := by
      rw [← Real.sqrt_eq_rpow]
      exact hpt.2.2.2.2.2
    have hs : Real.sqrt (p.2/u) ≤ 1/2 := hsqrt.trans hcurveSmall
    have hcabs : |ce| ≤ 1 := by nlinarith only [sq_abs ce,ha1,abs_nonneg ce]
    have hex : (-1:ℝ) ≤ 1-alphaC ce+alphaC ce/(2*ce^2) := by
      have hα0 : 0 ≤ alphaC ce := by unfold alphaC; positivity
      have hh : 0 ≤ alphaC ce/(2*ce^2) := by positivity
      dsimp [β] at hβ
      linarith
    have herr : A*|u|^(1-alphaC ce+alphaC ce/(2*ce^2)) ≤ A*|u|⁻¹ := by
      rw [← Real.rpow_neg_one]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hx hx1 hex) hA.le
    have hmain : |-ce/u*(1-Real.sqrt (p.2/u))| ≤ |u|⁻¹ := by
      rw [abs_mul,abs_div,abs_neg,abs_of_nonneg (show 0 ≤ 1-Real.sqrt (p.2/u) by linarith)]
      have hh : |ce|/|u| ≤ |u|⁻¹ := by
        rw [div_eq_mul_inv]
        exact mul_le_of_le_one_left (inv_nonneg.mpr hx.le) hcabs
      exact (mul_le_mul_of_nonneg_right hh (by linarith)).trans
        (mul_le_of_le_one_right (inv_nonneg.mpr hx.le) (by linarith [Real.sqrt_nonneg (p.2/u)]))
    have hdu : |partialU RI φ p| ≤ (1+A)*|u|⁻¹ := by
      have htri := abs_add_le (partialU RI φ p-(-ce/u*(1-Real.sqrt (p.2/u))))
        (-ce/u*(1-Real.sqrt (p.2/u)))
      simp only [sub_add_cancel] at htri
      have hd := (hdata p hp).2.1
      change |partialU RI φ p-(-ce/u*(1-Real.sqrt (p.2/u)))| ≤ _ at hd
      linarith only [htri,hd.trans herr,hmain]
    let k := K*(ce^2+2)*|u|^(ce^2+1)
    have hcontrol := Rii283.scalarApproxOnCurveC_derivative_control hΛ ha ha1 hA RI Ω r φ
      hdata hp hx1 hpt.2.2.2.2.1 hcurveSmall
    have hcoeff : 8*(ce^2+2)*(1+A*K) ≤ C := by
      dsimp [C]
      nlinarith only [mul_le_mul_of_nonneg_left hKH hA.le,
        mul_nonneg (show 0 ≤ 1-ce^2 by linarith) (show 0 ≤ 1+A*K by positivity)]
    have hmaps : MapsTo (fun t => (t,vCurve ce Λ t)) (Ico uIn 0) RI := by
      intro t ht
      exact (hpoint _ (Riid288.mem_curveC_iff_vCurve.mpr ⟨ht,rfl⟩)).1
    have hder := Rii283.hasDerivWithinAt_curve_trace
      (hsol.2.2.2.2.1.differentiableOn (by norm_num)) hmaps hu
      (Rii283.vCurve_hasDerivAt hce hu.2).hasDerivWithinAt
    have heq : derivWithin φC (Ico uIn 0) u = partialU RI φ p+k*partialV RI φ p :=
      hder.derivWithin (uniqueDiffOn_Ico uIn 0 u hu)
    rw [heq]
    calc
      _ ≤ |partialU RI φ p|+|k*partialV RI φ p| := abs_add_le _ _
      _ ≤ |partialU RI φ p|+C*|partialU RI φ p| := add_le_add_right
        (hcontrol.trans (mul_le_mul_of_nonneg_right hcoeff (abs_nonneg _))) _
      _ = (1+C)*|partialU RI φ p| := by ring
      _ ≤ (1+C)*((1+A)*|u|⁻¹) := mul_le_mul_of_nonneg_left hdu (by positivity)
      _ = _ := by dsimp [L]; ring

end CriticalCollapse.EpsChainB
