module

public import CriticalCollapse.Proofs.Upg277.ScheduledTraceBound

@[expose] public section
namespace CriticalCollapse.Upg277
open Set CentreExt DoubleNull Loc4b YClass ZClass BdBondi CextO2 CextO3
open scoped ENNReal

/-- Graph node C3-UPG(iv), uniform full physical restart norm
(619–622): the actual scheduled length lies in
(eta,8eta], so every overlap coefficient can be fixed before tau.
The displayed norm bound is affine in the old scalar size P and far
size Q and uses only source low constants in its coefficients. -/
theorem c3Upg_scheduledTrace_y3Norm_uniform_of_far_inputs
    {Λ R a α K M τ eta l0 C P Q : ℝ} {d : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hdev : IsDevelopment 2 Λ R d D Ω r φ) (hd : MemY3 α R d)
    (hNorm : yNorm α R d ≤ M) (hα : 1/2 < α ∧ α < 1)
    (hK : 0 ≤ K) (ha : 0 ≤ a) (hη : 0 < eta) (hητ : eta ≤ τ) (hτa : τ < a)
    (hstep : eta=l0/4) (hD : centreTriangle 0 a ⊆ D)
    (hb : LowerBounds K (lowerRegion a D) D Ω r φ)
    (hC : 0 ≤ C) (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (hTop : ∀ t ∈ Ioc 0 a, truncatedTopTwo α t Ω r φ ≤ ENNReal.ofReal C)
    (hφ : ContDiffOn ℝ 3 φ (centreTriangle 0 τ))
    (hp : c3xWeightedDerivativeSize 3 α (rhoTDomain (centreTriangle 0 τ)) (pullbackRhoT φ) ≤ ENNReal.ofReal P)
    (hFar : ContDiffOn ℝ 3 φ (c3RestartFar a τ eta l0))
    (hq : c3xWeightedDerivativeSize 3 α (rhoTDomain (c3RestartFar a τ eta l0)) (pullbackRhoT φ) ≤ ENNReal.ofReal Q) :
    let u := τ-eta
    let l := min a (u+2*l0)-u
    let B0 := 4*(M+a*K+K+2*C)
    let A := B0+2*B0/eta+8*P*eta^(α-1/2)+(181/100)*P
    let H := 8*((eta/4)^(-(1/2:ℝ))+(eta/8)^(-(1/2:ℝ)))*Q
    let B := B0+4*B0/eta+H*(8*eta)^α
    MemY3 α l (fun x => φ (u,u+x)) ∧
      y3Norm α l (fun x => φ (u,u+x)) ≤
        (2+2*(8*eta)^(1/2:ℝ)*(eta/2)^(-α))*(A+B)+(8*eta)^(1/2:ℝ)*H := by
  dsimp only
  let u := τ-eta
  let l := min a (u+2*l0)-u
  let B0 := 4*(M+a*K+K+2*C)
  let A := B0+2*B0/eta+8*P*eta^(α-1/2)+(181/100)*P
  let H := 8*((eta/4)^(-(1/2:ℝ))+(eta/8)^(-(1/2:ℝ)))*Q
  let B := B0+2*B0/(l-eta/2)+H*(l-eta/2)^α
  let Bstar := B0+4*B0/eta+H*(8*eta)^α
  have hres := c3Upg_scheduledTrace_y3Norm_of_far_inputs hdev hd hNorm hα hK ha hη hητ hτa hstep hD hb hC hP hQ hTop hφ hp hFar hq
  refine ⟨hres.1,hres.2.trans ?_⟩
  have hM : 0 ≤ M := yNorm_nonneg.trans hNorm
  have hB0 : 0 ≤ B0 := by dsimp [B0]; positivity
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hH : 0 ≤ H := by dsimp [H]; positivity
  have hBs : 0 ≤ Bstar := by dsimp [Bstar]; positivity
  have hl : eta < l := by
    have hh : τ < min a (u+2*l0) := by dsimp [u]; apply lt_min hτa; linarith
    dsimp [l,u] at *
    linarith
  have hlD : l ≤ 8*eta := by dsimp [l]; linarith [min_le_right a (u+2*l0)]
  have hgap : 0 < l-eta/2 := by linarith
  have hdiv : 2*B0/(l-eta/2) ≤ 4*B0/eta := by
    calc _ ≤ 2*B0/(eta/2) := div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
      _ = _ := by ring
  have hpw : (l-eta/2)^α ≤ (8*eta)^α :=
    Real.rpow_le_rpow hgap.le (by linarith) (by linarith only [hα.1])
  have hB : B ≤ Bstar := by
    have hh := mul_le_mul_of_nonneg_left hpw hH
    dsimp [B,Bstar]
    linarith
  have hpwh : l^(1/2:ℝ) ≤ (8*eta)^(1/2:ℝ) :=
    Real.rpow_le_rpow (by linarith) hlD (by norm_num)
  have hmax : max A B ≤ A+Bstar := max_le (by linarith) (by linarith)
  have hmax2 : max A (l^(1/2:ℝ)*H) ≤ A+(8*eta)^(1/2:ℝ)*H := by
    apply max_le
    · linarith [show 0 ≤ (8*eta)^(1/2:ℝ)*H by positivity]
    · have hh := mul_le_mul_of_nonneg_right hpwh hH
      linarith
  change max A B+max A (l^(1/2:ℝ)*H)+2*l^(1/2:ℝ)*(eta-eta/2)^(-α)*max A B ≤ _
  have hlast : 2*l^(1/2:ℝ)*(eta-eta/2)^(-α)*max A B ≤
      2*(8*eta)^(1/2:ℝ)*(eta/2)^(-α)*(A+Bstar) := by
    rw [show eta-eta/2=eta/2 by ring]
    gcongr
  have hh := add_le_add (add_le_add hmax hmax2) hlast
  change max A B+max A (l^(1/2:ℝ)*H)+2*l^(1/2:ℝ)*(eta-eta/2)^(-α)*max A B ≤
    (2+2*(8*eta)^(1/2:ℝ)*(eta/2)^(-α))*(A+Bstar)+(8*eta)^(1/2:ℝ)*H
  nlinarith only [hh,hBs]

end CriticalCollapse.Upg277
