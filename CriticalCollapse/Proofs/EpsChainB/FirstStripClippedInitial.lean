module

public import CriticalCollapse.Proofs.EpsChainB.FirstStripLapseQuadrature
public import CriticalCollapse.Proofs.EpsChainB.PerturbedIndexWindow
public import CriticalCollapse.Proofs.Rii295.BootstrapInitial
public import CriticalCollapse.Proofs.EpsChainB.RealFirstStripSource
public import CriticalCollapse.Proofs.EpsChainB.FirstStripPowerTransfer
public import CriticalCollapse.Proofs.Eps290.Approximate
public import CriticalCollapse.Proofs.RiiOwnerA.BootstrapSublevels

@[expose] public section

namespace CriticalCollapse.EpsChainB
open Set MeasureTheory NCData Riixi300 Elem

/-- RR-64-B1, source L.1542–1546. The complete matching data initialize
A3 and A4 at each point of the closed matching segment. The actual
normalized expressions include the inactive slope floor. The constant A
is fixed before the uniform cutoffs. -/
theorem firstStrip_clippedInitialCoefficients (n c Λ A : ℝ) (hn : 4 ≤ n)
    (hc : c^2 = 1-1/(2*n)) (hΛ : Λ < 0) (hA : 0 < A) :
    ∃ U > 0, ∃ E > 0, ∀ eps ∈ Ioo (0:ℝ) E, ∀ uIn ∈ Ico (-U) 0,
      let d := cEps c eps
      let a := d^2
      let β := 2-alphaC d
      ∀ p ∈ curveEps uIn (uEps eps) c Λ eps, ∀ Ω ν : ℝ, 0 < Ω →
      |ν - 1/2| ≤ A*|p.1|^β →
      |Real.log (Ω/ν) -
        (Real.log 2-2*d^2*Real.log (4*Real.sqrt (p.2/p.1)))| ≤ A*|p.1|^β →
      1/4 ≤ ν ∧
      |p.1|^(-β/2)*(|p.2|^a*|p.1|^(-a)+|p.1|^2) *
        |Ω/max ν (1/8)-gammaA d Λ p| ≤ 1/2 ∧
      |p.1|^(-β/2)*(1+|p.1|^(a+2)*|p.2|^(-a))⁻¹*
        |ν-dvRA d Λ p| ≤ 1/2 := by
  obtain ⟨E,hE,_,HE⟩ := firstStrip_perturbedIndexWindow n hn
  have hn₀ : 0 < n := by linarith
  have hΛ₀ := abs_pos.mpr hΛ.ne
  let τ := min 1 (min (|Λ|/32) (1/(8*(A+1))))
  have hτ : 0 < τ := lt_min one_pos (lt_min (by positivity) (by positivity))
  let U := τ^(2*n)
  refine ⟨U,Real.rpow_pos_of_pos hτ _,E,hE,?_⟩
  intro eps he uIn hu d a β p hp Ω ν hΩ hSlope hLog
  obtain ⟨ha,ha₁,_,hm,_⟩ := HE c hc eps ⟨he.1.le,he.2.le⟩
  change 3/4 ≤ a at ha
  change a < 1 at ha₁
  change 1/(2*(1-a)) ≤ n at hm
  have ha₀ : 0 < a := (by norm_num : (0:ℝ) < 3/4).trans_le ha
  have hd := sq_pos_iff.mp ha₀
  have hβeq : β = (1-a)*(a+2) := by dsimp [β,a,alphaC]; ring
  have hβ : 0 < β := by rw [hβeq]; positivity
  have hGap : (2*n)⁻¹ ≤ 1-a := by
    have h := (div_le_iff₀ (show 0 < 2*(1-a) by positivity)).mp hm
    exact (inv_le_iff_one_le_mul₀ (show 0 < 2*n by positivity)).mpr (by nlinarith only [h])
  have hHalfGap : (2*n)⁻¹ ≤ β/2 := by
    rw [hβeq]
    nlinarith only [hGap,mul_nonneg (sub_nonneg.mpr ha₁.le) ha₀.le]
  have hpU : p.1 ∈ Ico uIn 0 := ⟨hp.1,hp.2.1.trans_lt (uEps_neg he.1)⟩
  have hpv : p.2 = vCurve d Λ p.1 := by
    rw [← Eps290.vCurveEps_eq_vCurve]
    exact hp.2.2
  have hpEq : p = (p.1,vCurve d Λ p.1) := Prod.ext rfl hpv
  let X := |p.1|
  let s := X^(β/2)
  let S := |p.2|^a*X^(-a)
  let Z := X^2
  let W := (S+Z)⁻¹
  have hX : 0 < X := abs_pos.mpr hpU.2.ne
  have hXU : X ≤ U := by
    dsimp [X]
    rw [abs_of_neg hpU.2]
    exact neg_le.mp (hu.1.trans hpU.1)
  have hX₁ : X ≤ 1 := hXU.trans (Real.rpow_le_one hτ.le (min_le_left _ _) (by positivity))
  have hs : s ≤ τ := calc
    _ ≤ X^((2*n)⁻¹) := Real.rpow_le_rpow_of_exponent_ge hX hX₁ hHalfGap
    _ ≤ U^((2*n)⁻¹) := Real.rpow_le_rpow hX.le hXU (by positivity)
    _ = τ := by dsimp only [U]; rw [← Real.rpow_mul hτ.le,mul_inv_cancel₀ (by positivity),Real.rpow_one]
  have hs₀ : 0 < s := Real.rpow_pos_of_pos hX _
  have hs₁ := hs.trans (min_le_left _ _)
  have hsSq : X^β = s^2 := by
    dsimp [s]
    rw [← Real.rpow_two (X^(β/2)),← Real.rpow_mul hX.le]
    congr 1
    ring
  have hsSmall : s ≤ 1/(8*(A+1)) := (hs.trans (min_le_right _ _)).trans (min_le_right _ _)
  have hAbsSmall : A*X^β ≤ 1/4 := by
    have hmul := (le_div_iff₀ (show 0 < 8*(A+1) by positivity)).mp hsSmall
    have hs₂ := mul_le_mul_of_nonneg_left hs₁ hs₀.le
    rw [hsSq]
    nlinarith only [hmul, hs₀, mul_le_mul_of_nonneg_left hs₂ hA.le]
  have hν : 1/4 ≤ ν := by linarith only [(abs_le.mp hSlope).1,hAbsSmall]
  let γ := Ω/ν
  let γa := gammaA d Λ p
  have hγ : 0 < γ := div_pos hΩ ((by norm_num : (0:ℝ) < 1/4).trans_le hν)
  have hγaEq : γa = 4*|Λ|⁻¹*X^(-alphaC d) := by
    change gammaA d Λ p = _
    conv_lhs => rw [hpEq]
    exact (Rii295.gammaA_on_curveC hd hΛ hpU.2).2
  have hγa : 0 < γa := by
    rw [hγaEq]
    exact mul_pos (by positivity) (Real.rpow_pos_of_pos hX _)
  have hLogEq : Real.log 2-2*d^2*Real.log (4*Real.sqrt (p.2/p.1)) = Real.log γa := by
    rw [hγaEq,hpv,curveC_log_gamma_exact ha₀ hΛ hpU.2]
  have hLogRatio : |Real.log (γ/γa)| ≤ A*X^β := by
    rw [Real.log_div hγ.ne' hγa.ne',← hLogEq]
    exact hLog
  have hRel : |γ/γa-1| ≤ 2*(A*X^β) := by
    have H := Real.abs_exp_sub_one_le (hLogRatio.trans (hAbsSmall.trans (by norm_num)))
    rw [Real.exp_log (div_pos hγ hγa)] at H
    exact H.trans (mul_le_mul_of_nonneg_left hLogRatio (by norm_num))
  have hSform : S = (4:ℝ)^(-2*a-1/2) * |Λ| * X^(alphaC d) := by
    simpa [S,X,hpv,a] using (Rii295.abs_vCurve_rpow_csq_mul hd hΛ.ne hpU.2)
  have hCoef : (1/32:ℝ) ≤ (4:ℝ)^(-2*a-1/2) := calc
    _ = (4:ℝ)^(-(5/2):ℝ) := by
      rw [Real.rpow_neg (by norm_num),show (5/2:ℝ) = 1/2+2 by norm_num,
        Real.rpow_add (by norm_num),Real.rpow_two,← Real.sqrt_eq_rpow]
      norm_num
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hZ : Z ≤ S := by
    have hXβ : X^β ≤ |Λ|/32 := by
      rw [hsSq]
      exact (show s^2 ≤ s by nlinarith only [hs₀, mul_le_mul_of_nonneg_left hs₁ hs₀.le]).trans
        ((hs.trans (min_le_right _ _)).trans (min_le_left _ _))
    have hZeq : Z = X^β*X^(alphaC d) := by
      rw [← Real.rpow_add hX]
      simp [β,Z]
    rw [hZeq,hSform]
    exact mul_le_mul_of_nonneg_right (hXβ.trans
      (by simpa only [div_eq_mul_inv,mul_comm,one_mul] using
        mul_le_mul_of_nonneg_right hCoef (abs_nonneg Λ))) (by positivity)
  have hS : 0 < S := by rw [hSform]; positivity
  have hV : 0 < |p.2| := abs_pos.mpr (show p.2 < 0 by rw [hpv]; exact xi_vCurve_neg_of_neg hd hΛ hpU.2).ne
  have hγaS : γa ≤ S⁻¹ := by
    have hγaForm : γa = (4:ℝ)^(1/2-2*a)*X^a*|p.2|^(-a) := by
      change gammaA d Λ p = _
      conv_lhs => rw [hpEq]
      simpa [X,a,hpv] using (Rii295.gammaA_on_curveC hd hΛ hpU.2).1
    rw [hγaForm]
    have hFac : (4:ℝ)^(1/2-2*a) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)
    have hInv : S⁻¹ = X^a*|p.2|^(-a) := by
      dsimp [S]
      rw [mul_inv,← Real.rpow_neg hX.le,neg_neg,← Real.rpow_neg hV.le]
      ring
    rw [hInv]
    simpa only [one_mul,mul_assoc] using mul_le_mul_of_nonneg_right hFac
      (show 0 ≤ X^a*|p.2|^(-a) by positivity)
  have hγaW : γa ≤ 2*W := hγaS.trans (by
    dsimp [W]
    rw [← div_eq_mul_inv, ← one_div]
    exact (div_le_div_iff₀ hS (by positivity)).2 (by linarith only [hZ]))
  have hγDiff : |γ-γa| = γa*|γ/γa-1| := by
    calc
      _ = |γa*(γ/γa-1)| := by
        congr 1
        field_simp [hγa.ne']
      _ = _ := by rw [abs_mul,abs_of_pos hγa]
  have hSlopeA : |ν-dvRA d Λ p| ≤ (A+1)*X^β := by
    have h := Rii295.dvRA_on_curveC hd hΛ.ne hpU.2
    have hpA : dvRA d Λ p = 1/2+1/(2*(a+2))*X^β := by
      conv_lhs => rw [hpEq]
      exact h
    have hh : 0 ≤ (1/(2*(a+2)))*X^β := by positivity
    rw [hpA,show ∀ x y z : ℝ, x-(y+z) = (x-y)-z by intros; ring]
    calc
      _ ≤ |ν-1/2|+|(1/(2*(a+2)))*X^β| := abs_sub _ _
      _ ≤ A*X^β+1*X^β := by
        rw [abs_of_nonneg hh]
        exact add_le_add hSlope (mul_le_mul_of_nonneg_right
          ((div_le_one (by positivity)).mpr (by linarith)) (by positivity))
      _ = _ := by ring
  have hSmallHalf : (A+1)*s ≤ 1/8 := by
    have hh := (le_div_iff₀ (show 0 < 8*(A+1) by positivity)).mp hsSmall
    nlinarith only [hh]
  let B := 1+X^(a+2)*|p.2|^(-a)
  have hG : |γ-γa| ≤ (1/2)*s*W := by
    calc
      |γ-γa| = γa*|γ/γa-1| := hγDiff
      _ ≤ (2*W)*(2*(A*X^β)) := mul_le_mul hγaW hRel (abs_nonneg _) (by positivity)
      _ = (4*A*s)*(s*W) := by rw [hsSq]; ring
      _ ≤ (1/2)*(s*W) := by
        have hFour : 4*A*s ≤ 1/2 := by nlinarith only [hSmallHalf,hs₀]
        exact mul_le_mul_of_nonneg_right hFour (by positivity)
      _ = _ := by ring
  have hR : |ν-dvRA d Λ p| ≤ (1/2)*s*B := by
    refine hSlopeA.trans ?_
    change (A+1)*X^β ≤ (1/2)*s*(1+X^(a+2)*|p.2|^(-a))
    rw [hsSq]
    calc
      _ = ((A+1)*s)*s := by ring
      _ ≤ (1/2)*s := mul_le_mul_of_nonneg_right (hSmallHalf.trans (by norm_num)) hs₀.le
      _ ≤ _ := le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (by positivity))

  have hW : 0 < W := inv_pos.mpr (by positivity)
  have hB : 0 < B := by dsimp [B]; positivity
  have hMax : max ν (1/8) = ν := max_eq_left ((by norm_num : (1:ℝ)/8 ≤ 1/4).trans hν)
  refine ⟨hν,?_⟩
  rw [hMax]
  constructor
  · change X^(-β/2)*(S+Z)*|γ-γa| ≤ 1/2
    rw [← inv_inv (S+Z),neg_div]
    exact (RiiOwnerA.normalized_source_bound_iff hX hW).2 hG
  · change X^(-β/2)*B⁻¹*|ν-dvRA d Λ p| ≤ 1/2
    rw [neg_div]
    exact (RiiOwnerA.normalized_source_bound_iff hX hB).2 hR

end CriticalCollapse.EpsChainB
