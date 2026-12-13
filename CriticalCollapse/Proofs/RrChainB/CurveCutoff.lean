module

public import CriticalCollapse.Proofs.RrChainB.CurveData
public import CriticalCollapse.Proofs.RrChainA.TableActual
public import CriticalCollapse.Proofs.RrChainA.CurveInclusions

@[expose] public section
namespace CriticalCollapse.RrChainB
open Set NCData Elem

/-- RR-64-A §2.0: the reviewed cutoff with the frozen coefficient K₀
places the curve above the centre and ensures Y ≤ U/2. -/
theorem rr64A_reviewedCurveCutoff
    {K₀ K U s : ℝ} (hK₀ : 0 < K₀) (hK : 0 < K) (hKbound : K ≤ (2:ℝ)^(13/20:ℝ)*K₀)
    (hs : 3/4 ≤ s) (hU : 0 < U) (hU1 : U ≤ 1)
    (hcut : U ≤ ((2:ℝ)^(33/20:ℝ)*K₀)^(-4/7:ℝ)) :
    K*U^(s+2) ≤ U/2 := by
  let A := (2:ℝ)^(33/20:ℝ)*K₀
  have hA : 0 < A := by dsimp [A]; positivity
  have hHalf : (2:ℝ)^(13/20:ℝ)*K₀ = A/2 := by
    suffices (2:ℝ)^(33/20:ℝ) = (2:ℝ)^(13/20:ℝ)*2 by dsimp [A]; rw [this]; ring
    rw [show (33/20:ℝ) = 13/20+1 by norm_num,Real.rpow_add (by norm_num),Real.rpow_one]
  have hBase : U^(7/4:ℝ) ≤ A⁻¹ := by
    calc
      _ ≤ (A^(-4/7:ℝ))^(7/4:ℝ) :=
        Real.rpow_le_rpow hU.le hcut (by norm_num)
      _ = _ := by
        rw [← Real.rpow_mul hA.le,show (-4/7:ℝ)*(7/4) = -1 by norm_num,Real.rpow_neg_one]
  have hPower : U^(s+1) ≤ A⁻¹ :=
    (Real.rpow_le_rpow_of_exponent_ge hU hU1 (by linarith only [hs])).trans hBase
  calc
    _ = U*(K*U^(s+1)) := by
      rw [show s+2 = s+1+1 by ring,Real.rpow_add hU,Real.rpow_one]
      ring
    _ ≤ U*((A/2)*A⁻¹) := by
      have hKA := hKbound.trans_eq hHalf
      gcongr
    _ = _ := by field_simp

/-- RR-64-A §2.0: the exact reviewed u_A is independent of the
cone and epsilon, and the actual matching curve lies on the closed
outgoing edge of the epsilon Region I. -/
theorem rr64A_sourceCurveCutoff {n : ℕ} {L : ℝ} (hn : 4 ≤ n) (hL : L < 0) :
    let d := (2*(n:ℝ)-1)/(2*(n:ℝ))
    let K₀ := curveCoeffEps (Real.sqrt d) L 0
    let uA := ((2:ℝ)^(33/20:ℝ)*K₀)^(-4/7:ℝ)
    0 < uA ∧ ∀ c : ℝ, c^2 = d →
      ∀ uIn ∈ Ico (-(min 1 uA)) 0,
      ∀ eps ∈ Ioc (0:ℝ) (min (1/16) (1/(16*(1+|Real.log |L| /Real.log 4|)))),
      ∀ u ∈ Icc uIn (uEps eps),
        (u,vCurveEps c L eps u) ∈ regionIEps uIn (uEps eps) c L eps ∧
        |vCurveEps c L eps u| ≤ |u|/2 := by
  intro d K₀ uA
  have hnR : (4:ℝ) ≤ n := by exact_mod_cast hn
  have hd : 0 ≤ d := by dsimp [d]; exact div_nonneg (by linarith only [hnR]) (by positivity)
  have hK₀ : 0 < K₀ := RrChainA.rrP_curveCoefficient_pos hL
  refine ⟨by dsimp only [uA]; positivity,?_⟩
  intro c hc uIn huIn eps he u hu
  obtain ⟨hc0,hc1⟩ := RrChainA.rrP_sourceParameterBounds hn hc
  have he16 := he.2.trans (min_le_left _ _)
  have heP := he.2.trans (min_le_right _ _)
  have hparams := Rrx294.rrP_parameterShifts hc0 hc1 he.1.le he16
  have hce : cEps c eps ≠ 0 := sq_pos_iff.mp (by linarith only [hparams.2.2.2.1])
  have hu0 := hu.2.trans_lt (uEps_neg he.1)
  have hU : 0 < |u| := abs_pos.mpr hu0.ne
  have hUcap : |u| ≤ min 1 uA := by rw [abs_of_neg hu0]; linarith only [huIn.1,hu.1]
  have hCanonical : curveCoeffEps c L 0 = K₀ := by
    have hEq : c^2 = (Real.sqrt d)^2 := hc.trans (Real.sq_sqrt hd).symm
    dsimp [K₀,curveCoeffEps,zEps,cEps]
    simp only [sub_zero,one_mul,hEq]
  have hKupper := (RrChainA.rrP_curveCoefficientRatio hL hc0 hc1 he.1.le he16 heP).2
  have hK : curveCoeffEps c L eps ≤ (2:ℝ)^(13/20:ℝ)*K₀ := by
    rw [hCanonical] at hKupper
    have H := (div_le_iff₀ hK₀).1 hKupper
    exact H.trans (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num : (1/2:ℝ) ≤ 13/20)) hK₀.le)
  have hb := rr64A_reviewedCurveCutoff hK₀ (RrChainA.rrP_curveCoefficient_pos hL) hK
    hparams.2.2.2.1.le hU (hUcap.trans (min_le_left _ _)) (hUcap.trans (min_le_right _ _))
  have hv := vCurveEps_neg c L eps u hL hce hu0
  have hY : |vCurveEps c L eps u| ≤ |u|/2 := by
    rw [abs_of_neg hv,RrChainA.rrP_curveFormula hce,neg_neg]
    exact hb
  refine ⟨⟨hu.1,hu.2,?_,le_rfl⟩,hY⟩
  rw [abs_of_neg hv,abs_of_neg hu0] at hY
  linarith only [hY,hu0]

end CriticalCollapse.RrChainB
