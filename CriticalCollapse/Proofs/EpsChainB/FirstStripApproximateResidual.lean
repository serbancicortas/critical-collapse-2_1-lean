module

public import CriticalCollapse.Proofs.EpsChainB.FirstStripApproximateIncoming
public import CriticalCollapse.Proofs.Faest305.FaEstimate

@[expose] public section

namespace CriticalCollapse.EpsChainB
open Set NCData DoubleNull

/-- Graph node P:region-ii-epsilon-part-1-proposition#existence-and-c3-uV-eps,
RR64B-CLOSE §3.1 (T4), source L.1469–1472: the residual of the actual
approximate scalar has its two-monomial physical bound, uniformly in
the real perturbed index. No scalar derivative or cancellation estimate
is assumed as an additional input. -/
theorem firstStrip_approximateResidual_uniform
    (c Λ T L : ℝ) (hc1 : c^2 < 1) (hΛ : Λ < 0) (hT : 0 ≤ T) (hL : 0 ≤ L) :
    ∃ U > 0, ∃ B > 0, ∀ eps ∈ Icc (0:ℝ) 1,
      let ce := cEps c eps
      3/4 ≤ ce^2 → ∀ uIn ∈ Ico (-U) 0, ∀ θC φC : ℝ → ℝ,
      ContDiffOn ℝ 1 θC (Ico (vCurve ce Λ uIn) 0) →
      ContDiffOn ℝ 2 φC (Ico uIn 0) →
      (∀ v ∈ Ico (vCurve ce Λ uIn) 0, |θC v| ≤ T * |v|^(-(1/2):ℝ)) →
      (∀ u ∈ Ico uIn 0, |derivWithin φC (Ico uIn 0) u| ≤ L * |u|⁻¹) →
      let R := regionII ce Λ uIn
      let Φ := phiA ce Λ θC φC
      ∀ p ∈ R,
      |2 * partialU R (partialV R Φ) p +
        (-p.1/2)⁻¹ * (-(1/2)) * partialV R Φ p +
        (-p.1/2)⁻¹ * dvRA ce Λ p * partialU R Φ p| ≤
      B * (|p.1|^(1/2-alphaC ce) * |p.2|^(-(1/2):ℝ) +
        |p.1|^(ce^2) * |p.2|^(-ce^2)) := by
  obtain ⟨UC,hUC,C,hC,HC⟩ := firstStrip_approximateScalarCancellation_uniform c Λ T hc1 hΛ hT
  obtain ⟨UD,hUD,D,hD,HD⟩ := firstStrip_approximateIncoming_uniform c Λ T L hc1 hΛ hT hL
  obtain ⟨P,hP,HP⟩ := firstStrip_approximateScalarPhysical_uniform c Λ T hc1 hΛ hT
  let U := min UC (min UD 1)
  let H := max 1 (|Λ|^2)
  let B := C * P + D * Real.sqrt H + 2 * D * |Λ| + 1
  have hB : 0 < B := by dsimp [B]; positivity
  refine ⟨U,lt_min hUC (lt_min hUD one_pos),B,hB,?_⟩
  intro eps heps ce ha uIn huIn θC φC hθ hφ hdata hφdata R Φ p hp
  have hce : |ce| ≤ |c| := by
    change |(1-eps) * c| ≤ |c|
    rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr heps.2)]
    exact mul_le_of_le_one_left (abs_nonneg c) (by linarith [heps.1])
  have hac : ce^2 ≤ c^2 := by
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg ce) (abs_nonneg c)).mpr hce
  have ha1 := hac.trans_lt hc1
  have ha0 : 0 < ce^2 := by linarith
  have huC : uIn ∈ Ico (-UC) 0 := ⟨by linarith [huIn.1,min_le_left UC (min UD 1)],huIn.2⟩
  have huD : uIn ∈ Ico (-UD) 0 := ⟨by linarith [huIn.1,min_le_right UC (min UD 1),min_le_left UD 1],huIn.2⟩
  have hu1 : uIn ∈ Ico (-1:ℝ) 0 := ⟨by linarith [huIn.1,min_le_right UC (min UD 1),min_le_right UD 1],huIn.2⟩
  have hX : 0 < |p.1| := abs_pos.mpr hp.2.1.ne
  have hX1 : |p.1| ≤ 1 := by rw [abs_of_neg hp.2.1]; linarith [hp.1,hu1.1]
  have hcancel := (HC eps heps ha uIn huC θC φC hθ hφ hdata p hp).1
  have hdu := HD eps heps ha uIn huD θC φC hθ hφ hdata hφdata p hp
  have hdv := (HP eps heps ha uIn hu1 θC φC hθ (hφ.of_le (by norm_num)) hdata).2 p hp
  have hdvr := Faest305.dvRA_le_half_add (Λ := Λ) ha0 p
  have hgeom := Faest305.abs_u_inv_sq_le_regionII ha ha1 hΛ hp hX1
  have hKH : Riid288.curveK ce Λ ≤ H :=
    (firstStrip_curveCoefficient_uniform (c := c) (eps := eps) hΛ ha).2
  have hgeomH : |p.1|^(-2:ℝ) ≤ Real.sqrt H *
      (|p.1|^(1/2-alphaC ce) * |p.2|^(-(1/2):ℝ)) :=
    hgeom.trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hKH) (by positivity))
  have hpow1 : |p.1|^(1-alphaC ce) * |p.1|^(-(1/2):ℝ) = |p.1|^(1/2-alphaC ce) := by
    rw [← Real.rpow_add hX]; congr 1; ring
  have hterm1 : C * (|p.1|^(1-alphaC ce) * |partialV R Φ p|) ≤
      (C * P) * (|p.1|^(1/2-alphaC ce) * |p.2|^(-(1/2):ℝ)) := by
    calc
      _ ≤ C * (|p.1|^(1-alphaC ce) * (P * (|p.1|^(-(1/2):ℝ) * |p.2|^(-(1/2):ℝ)))) := by gcongr
      _ = _ := by rw [← hpow1]; ring
  have hinv : (-p.1/2)⁻¹ = 2 * |p.1|⁻¹ := by
    rw [abs_of_neg hp.2.1]; field_simp [hp.2.1.ne]
  have hinv2 : |p.1|⁻¹ * |p.1|⁻¹ = |p.1|^(-2:ℝ) := by
    rw [← Real.rpow_neg_one,← Real.rpow_add hX]; congr 1; ring
  have hpow2 : |p.1|^(-2:ℝ) * (|p.2|^(-ce^2) * |p.1|^(ce^2+2)) =
      |p.1|^(ce^2) * |p.2|^(-ce^2) := by
    have hh : |p.1|^(-2:ℝ) * |p.1|^(ce^2+2) = |p.1|^(ce^2) := by
      rw [← Real.rpow_add hX]; congr 1; ring
    calc
      _ = (|p.1|^(-2:ℝ) * |p.1|^(ce^2+2)) * |p.2|^(-ce^2) := by ring
      _ = _ := by rw [hh]
  have hterm2 : |(-p.1/2)⁻¹ * dvRA ce Λ p * partialU R Φ p| ≤
      (D * Real.sqrt H) * (|p.1|^(1/2-alphaC ce) * |p.2|^(-(1/2):ℝ)) +
      (2 * D * |Λ|) * (|p.1|^(ce^2) * |p.2|^(-ce^2)) := by
    rw [hinv,abs_mul,abs_mul,abs_of_pos (by positivity : 0 < 2 * |p.1|⁻¹),
      abs_of_pos (Phias301.dvRA_pos (c := ce) (Λ := Λ) (p := p))]
    calc
      _ ≤ (2 * |p.1|⁻¹) * dvRA ce Λ p * (D * |p.1|⁻¹) :=
        mul_le_mul_of_nonneg_left hdu (mul_nonneg (by positivity)
          (Phias301.dvRA_pos (c := ce) (Λ := Λ) (p := p)).le)
      _ = 2 * D * (|p.1|^(-2:ℝ) * dvRA ce Λ p) := by rw [← hinv2]; ring
      _ ≤ 2 * D * (|p.1|^(-2:ℝ) * (1/2+|Λ| * (|p.2|^(-ce^2) * |p.1|^(ce^2+2)))) := by gcongr
      _ = D * |p.1|^(-2:ℝ) + 2 * D * |Λ| *
          (|p.1|^(-2:ℝ) * (|p.2|^(-ce^2) * |p.1|^(ce^2+2))) := by ring
      _ = D * |p.1|^(-2:ℝ) + 2 * D * |Λ| * (|p.1|^(ce^2) * |p.2|^(-ce^2)) := by rw [hpow2]
      _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_left hgeomH hD.le]
  have hbound := (abs_add_le
    (2 * partialU R (partialV R Φ) p+(-p.1/2)⁻¹ * (-(1/2)) * partialV R Φ p)
    ((-p.1/2)⁻¹ * dvRA ce Λ p * partialU R Φ p)).trans (add_le_add hcancel hterm2)
  have hA : 0 ≤ |p.1|^(1/2-alphaC ce) * |p.2|^(-(1/2):ℝ) := by positivity
  have hZ : 0 ≤ |p.1|^(ce^2) * |p.2|^(-ce^2) := by positivity
  have hfinal : C * P + D * Real.sqrt H ≤ B := by
    dsimp [B]; nlinarith only [mul_nonneg (show 0≤2 * D by positivity) (abs_nonneg Λ)]
  have hfinal' : 2 * D * |Λ| ≤ B := by
    dsimp [B]
    nlinarith only [mul_nonneg hC.le hP.le,mul_nonneg hD.le (Real.sqrt_nonneg H)]
  exact hbound.trans ((by linarith only [hterm1] :
    C * (|p.1|^(1-alphaC ce) * |partialV R Φ p|) +
      ((D * Real.sqrt H) * (|p.1|^(1/2-alphaC ce) * |p.2|^(-(1/2):ℝ)) +
        (2 * D * |Λ|) * (|p.1|^(ce^2) * |p.2|^(-ce^2))) ≤
      (C * P+D * Real.sqrt H) * (|p.1|^(1/2-alphaC ce) * |p.2|^(-(1/2):ℝ)) +
        (2 * D * |Λ|) * (|p.1|^(ce^2) * |p.2|^(-ce^2))).trans
    (by nlinarith only [mul_le_mul_of_nonneg_right hfinal hA,mul_le_mul_of_nonneg_right hfinal' hZ]))

end CriticalCollapse.EpsChainB
