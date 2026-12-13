module

public import CriticalCollapse.Proofs.A3g306.Main

@[expose] public section

namespace CriticalCollapse.RrChainC
open Set MeasureTheory

/-- RR-64-B1 (RR-64-B §3.3, source L.1606). The integrated inverse-lapse
quadrature and the bound on its scalar primitive give the improved gamma
comparison at any real similarity parameter. The terminal datum enters
through its logarithmic relative error L. The estimate keeps both terms
of the exact model denominator and uses positivity on the whole slice. -/
theorem rr64b1_gammaFromQuadrature {c Λ CJ A u v γ L : ℝ} {J : ℝ → ℝ}
    (hΛ : Λ < 0) (hu : u < 0) (hv : v < 0)
    (hCJ : 0 ≤ CJ) (hA : 0 ≤ A) (hγ : 0 < γ)
    (hb : 0 < 2-alphaC c) (hus : u ≤ uCurve c Λ v)
    (hs : uCurve c Λ v < 0)
    (hJ : ContinuousOn J (Icc u (uCurve c Λ v)))
    (hJsize : ∀ t ∈ Icc u (uCurve c Λ v), |J t| ≤ CJ*|t|^(2-alphaC c))
    (hL : |L| ≤ A*|u|^(2-alphaC c))
    (hSmall : (2*CJ+A)*|u|^(2-alphaC c) ≤ 1)
    (hInv : Real.exp L / γ =
      (4:ℝ)^(2*c^2-1/2) * (|v|^(c^2)/|u|^(c^2)) *
        Real.exp ((|uCurve c Λ v|^(2-alphaC c)-|u|^(2-alphaC c))/(2-alphaC c)-J u) -
      |Λ|/4 * ∫ t in uCurve c Λ v..u, (|t|^(c^2+1)/|u|^(c^2)) *
        Real.exp ((|t|^(2-alphaC c)-|u|^(2-alphaC c))/(2-alphaC c)+J t-J u)) :
    |γ/gammaA c Λ (u,v)-1| ≤ 2*(2*CJ+A)*|u|^(2-alphaC c) := by
  let s := uCurve c Λ v
  let b := 2-alphaC c
  let E := CJ*|u|^b
  let δ := (2*CJ+A)*|u|^b
  let W (t : ℝ) := (|t|^b-|u|^b)/b
  let g (t : ℝ) := |t|^(c^2+1)/|u|^(c^2)
  let H := (4:ℝ)^(2*c^2-1/2)*(|v|^(c^2)/|u|^(c^2))
  let K := |Λ|/4
  let D := H*Real.exp (W s)+K*(∫ t in u..s, g t*Real.exp (W t))
  let P := H*Real.exp (W s-J u)+K*(∫ t in u..s, g t*Real.exp (W t+J t-J u))
  have hUp : 0 < |u| := abs_pos.mpr hu.ne
  have hVp : 0 < |v| := abs_pos.mpr hv.ne
  have hH : 0 < H := by dsimp [H]; positivity
  have hK : 0 ≤ K := (div_pos (abs_pos.mpr hΛ.ne) (by norm_num) : 0 < |Λ|/4).le
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hJbound (t : ℝ) (ht : t ∈ Icc u s) : |J t| ≤ E := by
    have htNeg := ht.2.trans_lt hs
    have htAbs : |t| ≤ |u| := by rw [abs_of_neg htNeg,abs_of_neg hu]; linarith only [ht.1]
    exact (hJsize t ht).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) htAbs hb.le) hCJ)
  have hJu := abs_le.mp (hJbound u ⟨le_rfl,hus⟩)
  have hW : ContinuousOn W (Icc u s) := by
    exact ((continuous_abs.continuousOn.rpow_const (fun t ht => Or.inl
      (abs_pos.mpr (ht.2.trans_lt hs).ne).ne')).sub continuousOn_const).div_const _
  have hg : ContinuousOn g (Icc u s) := by
    exact (continuous_abs.continuousOn.rpow_const (fun _ _ => Or.inr (by positivity))).div_const _
  have hg0 (t : ℝ) : 0 ≤ g t := by dsimp [g]; positivity
  have hbase : ContinuousOn (fun t => g t*Real.exp (W t)) (Icc u s) :=
    hg.mul (Real.continuous_exp.comp_continuousOn hW)
  have hpert : ContinuousOn (fun t => g t*Real.exp (W t+J t-J u)) (Icc u s) :=
    hg.mul (Real.continuous_exp.comp_continuousOn ((hW.add hJ).sub continuousOn_const))
  have hbaseI := hbase.intervalIntegrable_of_Icc (μ := volume) hus
  have hpertI := hpert.intervalIntegrable_of_Icc (μ := volume) hus
  have hI0 : 0 ≤ ∫ t in u..s, g t*Real.exp (W t) :=
    intervalIntegral.integral_nonneg hus (fun t _ => mul_nonneg (hg0 t) (Real.exp_pos _).le)
  have hD : 0 < D := by
    dsimp only [D]
    exact add_pos_of_pos_of_nonneg (mul_pos hH (Real.exp_pos _)) (mul_nonneg hK hI0)
  have hLo (t : ℝ) (ht : t ∈ Icc u s) :
      Real.exp (-2*E)*(g t*Real.exp (W t)) ≤ g t*Real.exp (W t+J t-J u) := by
    have hj := (abs_le.mp (hJbound t ht)).1
    calc
      _ = g t*Real.exp (W t + -2*E) := by rw [Real.exp_add]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [hj,hJu.2])) (hg0 t)
  have hHi (t : ℝ) (ht : t ∈ Icc u s) :
      g t*Real.exp (W t+J t-J u) ≤ Real.exp (2*E)*(g t*Real.exp (W t)) := by
    have hj := (abs_le.mp (hJbound t ht)).2
    calc
      _ ≤ g t*Real.exp (W t+2*E) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [hj,hJu.1])) (hg0 t)
      _ = _ := by rw [Real.exp_add]; ring
  have hHeadLo : Real.exp (-2*E)*(H*Real.exp (W s)) ≤ H*Real.exp (W s-J u) := by
    rw [show Real.exp (-2*E)*(H*Real.exp (W s)) = H*Real.exp (W s + -2*E) by
      rw [Real.exp_add]; ring]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [hE,hJu.2])) hH.le
  have hHeadHi : H*Real.exp (W s-J u) ≤ Real.exp (2*E)*(H*Real.exp (W s)) := by
    rw [show Real.exp (2*E)*(H*Real.exp (W s)) = H*Real.exp (W s + 2*E) by
      rw [Real.exp_add]; ring]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [hE,hJu.1])) hH.le
  have hIntLo := intervalIntegral.integral_mono_on hus (hbaseI.const_mul (Real.exp (-2*E))) hpertI hLo
  have hIntHi := intervalIntegral.integral_mono_on hus hpertI (hbaseI.const_mul (Real.exp (2*E))) hHi
  rw [intervalIntegral.integral_const_mul] at hIntLo hIntHi
  have hPLo : Real.exp (-2*E)*D ≤ P := by
    dsimp only [D,P]
    rw [mul_add,mul_left_comm (Real.exp (-2*E)) K]
    exact add_le_add hHeadLo (mul_le_mul_of_nonneg_left hIntLo hK)
  have hPHi : P ≤ Real.exp (2*E)*D := by
    dsimp only [D,P]
    rw [mul_add,mul_left_comm (Real.exp (2*E)) K]
    exact add_le_add hHeadHi (mul_le_mul_of_nonneg_left hIntHi hK)
  have hP : 0 < P := (mul_pos (Real.exp_pos _) hD).trans_le hPLo
  have hModel : gammaA c Λ (u,v) = D⁻¹ := by
    unfold gammaA
    dsimp only [D,H,W,K,g,s,b]
    rw [intervalIntegral.integral_symm (uCurve c Λ v) u]
    ring_nf
  have hPhys : Real.exp L/γ = P := by
    rw [hInv]
    dsimp only [P,H,W,K,g,s,b]
    rw [intervalIntegral.integral_symm (uCurve c Λ v) u]
    ring_nf
  have hRatio : γ/gammaA c Λ (u,v) = Real.exp L*D/P := by
    rw [hModel, ← hPhys]
    field_simp [hD.ne',hγ.ne', (Real.exp_pos L).ne']
  have hL' := abs_le.mp hL
  have hδEq : δ = 2*E+A*|u|^b := by dsimp [δ,E]; ring
  have hUpper : Real.exp L*D/P ≤ Real.exp δ := by
    apply (div_le_iff₀ hP).mpr
    calc
      _ ≤ Real.exp (A*|u|^b)*D := mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hL'.2) hD.le
      _ = Real.exp δ*(Real.exp (-2*E)*D) := by
        rw [← mul_assoc,← Real.exp_add,hδEq,show 2*E+A*|u|^b + -2*E = A*|u|^b by ring]
      _ ≤ _ := mul_le_mul_of_nonneg_left hPLo (Real.exp_pos _).le
  have hLower : Real.exp (-δ) ≤ Real.exp L*D/P := by
    apply (le_div_iff₀ hP).mpr
    calc
      _ ≤ Real.exp (-δ)*(Real.exp (2*E)*D) := mul_le_mul_of_nonneg_left hPHi (Real.exp_pos _).le
      _ = Real.exp (-(A*|u|^b))*D := by
        rw [← mul_assoc,← Real.exp_add,hδEq,show -(2*E+A*|u|^b)+2*E = -(A*|u|^b) by ring]
      _ ≤ _ := mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hL'.1) hD.le
  have hδ : 0 ≤ δ := by dsimp [δ]; positivity
  have hδpos := A3g306.abs_exp_sub_one_le_two_mul (show |δ| ≤ δ by rw [abs_of_nonneg hδ]) hSmall
  have hδneg := A3g306.abs_exp_sub_one_le_two_mul
    (show |-δ| ≤ δ by rw [abs_neg,abs_of_nonneg hδ]) hSmall
  change |γ/gammaA c Λ (u,v)-1| ≤ 2*(2*CJ+A)*|u|^b
  rw [hRatio,show 2*(2*CJ+A)*|u|^b = 2*δ by dsimp [δ]; ring,abs_le]
  exact ⟨by linarith only [hLower,(abs_le.mp hδneg).1],by linarith only [hUpper,(abs_le.mp hδpos).2]⟩

end CriticalCollapse.RrChainC
