module

public import CriticalCollapse.Proofs.EpsChainB.FirstStripApproximateResidual

@[expose] public section

namespace CriticalCollapse.EpsChainB
open Set NCData

/-- Graph node P:region-ii-epsilon-part-1-proposition#existence-and-c3-uV-eps,
RR64B-CLOSE §3.1 (T4), source L.1643: the exact real-index power conversion
of the squared approximate residual. This is a numerical implication;
the actual approximate field is instantiated by the next theorem. -/
theorem realFirstStrip_residualWeight {a α u v F C : ℝ}
    (ha : a < 1) (hu : u < 0) (hv : v < 0) (hC : 0 ≤ C)
    (hF : |F| ≤ C * (|u|^(1/2-α) * |v|^(-(1/2):ℝ) + |u|^a * |v|^(-a))) :
    let m := 1/(2*(1-a))
    let V := negativePowerChart (1-a) v
    |u| * |V|^(4*m-2) * F^2 ≤
      (2*C^2) * (|u|^(2-2*α) * |V|^(2*m-2) + |u|^(2*a+1)) := by
  intro m V
  have hX : 0 < |u| := abs_pos.mpr hu.ne
  have hY : 0 < |v| := abs_pos.mpr hv.ne
  have hp : 0 < 1-a := sub_pos.mpr ha
  have hVa : |V| = |v|^(1-a) := by
    dsimp [V,negativePowerChart]
    rw [abs_neg,abs_of_nonneg (Real.rpow_nonneg (neg_pos.mpr hv).le _),abs_of_neg hv]
  have hV : 0 < |V| := by rw [hVa]; positivity
  have h₁ : |V|^(-m) = |v|^(-(1/2):ℝ) := by
    rw [hVa,← Real.rpow_mul hY.le]
    congr 1
    dsimp [m]
    field_simp [hp.ne']
  have h₂ : |V|^(-2*m+1) = |v|^(-a) := by
    rw [hVa,← Real.rpow_mul hY.le]
    congr 1
    dsimp [m]
    field_simp [hp.ne']
    ring
  let A := |u|^(1/2-α) * |V|^(-m)
  let Z := |u|^a * |V|^(-2*m+1)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hZ : 0 ≤ Z := by dsimp [Z]; positivity
  have hF' : |F| ≤ C * (A+Z) := by simpa only [A,Z,h₁,h₂] using hF
  have hsq : F^2 ≤ 2*C^2*(A^2+Z^2) := by
    have hs := (sq_le_sq₀ (abs_nonneg F) (mul_nonneg hC (add_nonneg hA hZ))).mpr hF'
    rw [sq_abs] at hs
    nlinarith only [hs,mul_nonneg (sq_nonneg C) (sq_nonneg (A-Z))]
  have hAA : A^2 = |u|^(1-2*α) * |V|^(-2*m) := by
    dsimp [A]
    rw [mul_pow,← Real.rpow_mul_natCast hX.le _ 2,← Real.rpow_mul_natCast hV.le _ 2]
    congr 2 <;> ring
  have hZZ : Z^2 = |u|^(2*a) * |V|^(-4*m+2) := by
    dsimp [Z]
    rw [mul_pow,← Real.rpow_mul_natCast hX.le _ 2,← Real.rpow_mul_natCast hV.le _ 2]
    congr 2 <;> ring
  have hUA : |u| * |u|^(1-2*α) = |u|^(2-2*α) := by
    calc
      _ = |u|^(1:ℝ) * |u|^(1-2*α) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add hX]; congr 1; ring
  have hUZ : |u| * |u|^(2*a) = |u|^(2*a+1) := by
    calc
      _ = |u|^(1:ℝ) * |u|^(2*a) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add hX]; congr 1; ring
  have hWA : |V|^(4*m-2) * |V|^(-2*m) = |V|^(2*m-2) := by
    rw [← Real.rpow_add hV]; congr 1; ring
  have hWZ : |V|^(4*m-2) * |V|^(-4*m+2) = 1 := by
    rw [← Real.rpow_add hV,show 4*m-2+(-4*m+2) = 0 by ring,Real.rpow_zero]
  have hweightA : |u| * |V|^(4*m-2) * A^2 = |u|^(2-2*α) * |V|^(2*m-2) := by
    rw [hAA]
    calc
      _ = (|u| * |u|^(1-2*α)) * (|V|^(4*m-2) * |V|^(-2*m)) := by ring
      _ = _ := by rw [hUA,hWA]
  have hweightZ : |u| * |V|^(4*m-2) * Z^2 = |u|^(2*a+1) := by
    rw [hZZ]
    calc
      _ = (|u| * |u|^(2*a)) * (|V|^(4*m-2) * |V|^(-4*m+2)) := by ring
      _ = _ := by rw [hUZ,hWZ,mul_one]
  calc
    _ ≤ |u| * |V|^(4*m-2) * (2*C^2*(A^2+Z^2)) :=
      mul_le_mul_of_nonneg_left hsq (by positivity)
    _ = 2*C^2*((|u| * |V|^(4*m-2) * A^2)+(|u| * |V|^(4*m-2) * Z^2)) := by ring
    _ = _ := by rw [hweightA,hweightZ]

/-- Graph node P:region-ii-epsilon-part-1-proposition#existence-and-c3-uV-eps,
RR64B-CLOSE §3.1 (T4), source L.1643: the explicit approximate scalar
supplies the squared residual input of the A1 bootstrap at real
n_epsilon, with common constants chosen before epsilon and the cone. -/
theorem firstStrip_approximateResidualWeight_uniform
    (c Λ T L : ℝ) (hc1 : c^2 < 1) (hΛ : Λ < 0) (hT : 0 ≤ T) (hL : 0 ≤ L) :
    ∃ U > 0, ∃ B > 0, ∀ eps ∈ Icc (0:ℝ) 1,
      let ce := cEps c eps
      let m := 1/(2*(1-ce^2))
      3/4 ≤ ce^2 → ∀ uIn ∈ Ico (-U) 0, ∀ θC φC : ℝ → ℝ,
      ContDiffOn ℝ 1 θC (Ico (vCurve ce Λ uIn) 0) →
      ContDiffOn ℝ 2 φC (Ico uIn 0) →
      (∀ v ∈ Ico (vCurve ce Λ uIn) 0, |θC v| ≤ T * |v|^(-(1/2):ℝ)) →
      (∀ u ∈ Ico uIn 0, |derivWithin φC (Ico uIn 0) u| ≤ L * |u|⁻¹) →
      let R := regionII ce Λ uIn
      let Φ := phiA ce Λ θC φC
      ∀ p ∈ R,
      let V := negativePowerChart (1-ce^2) p.2
      |p.1| * |V|^(4*m-2) *
        (2 * partialU R (partialV R Φ) p +
          (-p.1/2)⁻¹ * (-(1/2)) * partialV R Φ p +
          (-p.1/2)⁻¹ * dvRA ce Λ p * partialU R Φ p)^2 ≤
        B * (|p.1|^(2-2*alphaC ce) * |V|^(2*m-2) + |p.1|^(2*ce^2+1)) := by
  obtain ⟨U,hU,C,hC,HC⟩ := firstStrip_approximateResidual_uniform c Λ T L hc1 hΛ hT hL
  refine ⟨U,hU,2*C^2,by positivity,?_⟩
  intro eps heps ce m ha uIn huIn θC φC hθ hφ hdata hφdata R Φ p hp V
  have hce : |ce| ≤ |c| := by
    change |(1-eps) * c| ≤ |c|
    rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr heps.2)]
    exact mul_le_of_le_one_left (abs_nonneg c) (by linarith [heps.1])
  have hac : ce^2 ≤ c^2 := by
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg ce) (abs_nonneg c)).mpr hce
  exact realFirstStrip_residualWeight (hac.trans_lt hc1) hp.2.1 hp.2.2.2 hC.le
    (HC eps heps ha uIn huIn θC φC hθ hφ hdata hφdata p hp)

end CriticalCollapse.EpsChainB
