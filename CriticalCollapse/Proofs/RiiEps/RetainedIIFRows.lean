module

public import CriticalCollapse.Proofs.RiiEps.RetainedScalarLossPlacement

@[expose] public section

namespace CriticalCollapse.RiiEps

/-- The IIF scalar bounds preserve separate incoming and outgoing losses when
passed to the common radial quotient in review C-AQ. -/
theorem retained_iif_scalar_rows
    {n U W a theta eta loss B eps phiV phiVE Vratio VratioE NE N : ℝ}
    (hU : 0 < U) (hU₁ : U ≤ 1) (hW : 0 < W) (hθ : 0 < theta)
    (hη : 0 < eta) (hLoss : 2*theta ≤ loss) (ha : -1 ≤ a)
    (hB : 1 ≤ B) (he₀ : 0 ≤ eps) (he₁ : eps ≤ 1) :
    let X := U^(a+2)
    let Y := W^(2*n-1)
    let b := W^(-n)*U^(-(1/2 : ℝ))*min 1 (Y/X)
    let l := U^(-loss)
    let m := l*W^(-eta)
    ∀ ell : ℝ,
      ell ≤ B*eta⁻¹*W^(-eta) →
      (X+Y)/B ≤ Vratio →
      |Vratio/VratioE| ≤ B →
      |Vratio/VratioE-1| ≤ B*eps*l →
      |phiV| ≤ B*(U^(a+1)+W^(n-1)*U^(-(1/2 : ℝ))) →
      |phiVE-(1-eps)*phiV| ≤
        B*theta⁻¹^2*eps*(U^(a+1-2*theta)+ell*W^(n-1)*U^(-(1/2 : ℝ))) →
      |NE-(1-eps)*N| ≤ B*theta⁻¹^2*eps*U^((a-1)/2-2*theta) →
      let C := (2*(B^2*(1+theta⁻¹^2*(1+eta⁻¹))))^3
      |phiVE/VratioE-(1-eps)*(phiV/Vratio)| ≤ C*eps*(l*U^(-(1 : ℝ))+(l+m)*b) ∧
      |NE-(1-eps)*N| ≤ C*eps*l*U^(-(1 : ℝ)) := by
  intro X Y b l m ell hell hR hRatio hRatioErr hphi hDelta hN
  let C₁ := B^2*(1+theta⁻¹^2*(1+eta⁻¹))
  have hB₀ : 0 ≤ B := zero_le_one.trans hB
  have hB₂ : B ≤ B^2 := by nlinarith only [mul_nonneg hB₀ (sub_nonneg.mpr hB)]
  have hC₁ : 1 ≤ C₁ := by
    exact hB.trans (hB₂.trans (le_mul_of_one_le_right (by positivity)
      (le_add_of_nonneg_right (by positivity))))
  have hBC : B ≤ C₁ := hB₂.trans (le_mul_of_one_le_right (by positivity)
    (le_add_of_nonneg_right (by positivity)))
  have hLoss₀ : 0 ≤ loss := (by positivity : 0 ≤ 2*theta).trans hLoss
  have hL₁ : 1 ≤ l := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hU hU₁ (neg_nonpos.mpr hLoss₀)
  have hθC : B*theta⁻¹^2 ≤ C₁ := by
    dsimp only [C₁]
    nlinarith only [mul_le_mul_of_nonneg_right hB₂ (show 0 ≤ theta⁻¹^2 by positivity),
      show 0 ≤ B^2*theta⁻¹^2*eta⁻¹ by positivity, sq_nonneg B]
  have hηC : B*theta⁻¹^2*(B*eta⁻¹) ≤ C₁ := by
    dsimp only [C₁]
    nlinarith only [sq_nonneg B,show 0 ≤ B^2*theta⁻¹^2 by positivity]
  let out := W^(n-1)*U^(-(1/2 : ℝ))
  let inn := U^(-(1 : ℝ))
  have hInn : X*inn = U^(a+1) := by
    dsimp only [X,inn]
    rw [← Real.rpow_add hU]
    congr 1
    ring
  have hInLoss : U^(a+1-2*theta) ≤ l*(X*inn) := by
    rw [hInn]
    dsimp only [l]
    rw [← Real.rpow_add hU]
    exact Real.rpow_le_rpow_of_exponent_ge hU hU₁ (by linarith)
  have hOutLoss : ell*out ≤ (B*eta⁻¹)*(m*out) := by
    have ho := mul_le_mul_of_nonneg_right hell (show 0 ≤ out by dsimp only [out]; positivity)
    refine ho.trans ?_
    dsimp only [m]
    calc
      _ = (B*eta⁻¹)*(1*W^(-eta)*out) := by ring
      _ ≤ _ := by gcongr
  have hphi' : |phiV| ≤ C₁*(X*inn+out) := by
    rw [hInn]
    exact hphi.trans (by gcongr)
  have hDelta' : |phiVE-(1-eps)*phiV| ≤ C₁*eps*(l*X*inn+m*out) := by
    apply hDelta.trans
    rw [mul_assoc ell]
    calc
      _ ≤ B*theta⁻¹^2*eps*(l*(X*inn)+(B*eta⁻¹)*(m*out)) := by gcongr
      _ = (B*theta⁻¹^2)*eps*(l*X*inn)+(B*theta⁻¹^2*(B*eta⁻¹))*eps*(m*out) := by ring
      _ ≤ C₁*eps*(l*X*inn)+C₁*eps*(m*out) := by gcongr
      _ = _ := by ring
  have hX : 0 < X := Real.rpow_pos_of_pos hU _
  have hY : 0 < Y := Real.rpow_pos_of_pos hW _
  have hr : (X+Y)/C₁ ≤ Vratio :=
    (div_le_div_of_nonneg_left (by positivity) (zero_lt_one.trans_le hB) hBC).trans hR
  have hq := retained_scalar_loss_placement hY.le (add_pos hX hY)
    (show 0 ≤ inn by dsimp only [inn]; positivity) (zero_le_one.trans hL₁) hC₁ he₀ he₁ hr
    (hRatio.trans hBC) (hRatioErr.trans (by gcongr)) hphi' hDelta'
  have hout : out/(X+Y) ≤ b := by
    have hYeq : W^(-n)*Y = W^(n-1) := by
      dsimp only [Y]
      rw [← Real.rpow_add hW]
      congr 1
      ring
    have hfrac : Y/(X+Y) ≤ min 1 (Y/X) := le_min
      ((div_le_one (add_pos hX hY)).mpr (le_add_of_nonneg_left hX.le))
      (div_le_div_of_nonneg_left hY.le hX (le_add_of_nonneg_right hY.le))
    calc
      _ = W^(-n)*U^(-(1/2 : ℝ))*(Y/(X+Y)) := by
        dsimp only [out]
        rw [← hYeq]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hfrac (by positivity)
  let C := (2*C₁)^3
  have hC₀ : 2*C₁^3 ≤ C := by dsimp only [C]; nlinarith only [show 0 ≤ C₁^3 by positivity]
  have hCC : C₁ ≤ C := (le_mul_of_one_le_left (by positivity : 0 ≤ C₁) (by norm_num : 1 ≤ (2 : ℝ))).trans
    (le_self_pow₀ (by linarith only [hC₁] : 1 ≤ 2*C₁) (by norm_num : 3 ≠ 0))
  constructor
  · apply hq.trans
    calc
      _ ≤ C₁^3*eps*(2*l*inn+(l+m)*b) := by gcongr
      _ ≤ C₁^3*eps*(2*(l*inn+(l+m)*b)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        linarith only [show 0 ≤ (l+m)*b by dsimp only [b,m]; positivity]
      _ = (2*C₁^3)*eps*(l*inn+(l+m)*b) := by ring
      _ ≤ _ := by gcongr
  · apply hN.trans
    have hx : U^((a-1)/2-2*theta) ≤ l*inn := by
      dsimp only [l,inn]
      rw [← Real.rpow_add hU]
      exact Real.rpow_le_rpow_of_exponent_ge hU hU₁ (by linarith)
    calc
      _ ≤ C*eps*(l*inn) := mul_le_mul
        (mul_le_mul_of_nonneg_right (hθC.trans hCC) he₀) hx (by positivity) (by positivity)
      _ = _ := by ring

end CriticalCollapse.RiiEps
