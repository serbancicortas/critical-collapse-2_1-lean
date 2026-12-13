module

public import CriticalCollapse.Proofs.Upg277.ScheduledRadiusBound
public import CriticalCollapse.Proofs.Upg277.ScheduledTraceUniform
public import CriticalCollapse.Proofs.Upg277.RestartInverseBound

@[expose] public section
namespace CriticalCollapse.Upg277
open Set CentreExt DoubleNull Loc4b YClass ZClass CextO2 CextO3 BdBondi Rs264
open scoped ENNReal

/-- Graph node C3-UPG(iv), actual canonical restart datum
(619–622): physical trace gluing, the source low
radius chart and interpolation supply every input of the inverse-radius
estimate. All displayed coefficients precede the restart time; only
old scalar/radius and far tracked sizes occur at high order. -/
theorem c3Upg_scheduledCanonical_y3Norm_le {Λ R a α K M C τ eta l0 P T Q : ℝ}
    {d : ℝ → ℝ} {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hdev : IsDevelopment 2 Λ R d D Ω r φ) (hΛ : Λ < 0)
    (hd : MemY3 α R d) (hNorm : yNorm α R d ≤ M) (hα : 1/2 < α ∧ α < 1)
    (ha : 0 < a) (haR : a ≤ 2*R) (hK : 1 ≤ K)
    (hD : centreTriangle 0 a ⊆ D)
    (hv : ∀ p ∈ centreTriangle 0 a, 0 < partialV D r p)
    (hb : LowerBounds K (lowerRegion a D) D Ω r φ)
    (hC : 0 ≤ C) (hTop : ∀ t ∈ Ioc 0 a, truncatedTopTwo α t Ω r φ ≤ ENNReal.ofReal C)
    (hη : 0 < eta) (hητ : eta ≤ τ) (hτa : τ < a) (hstep : eta=l0/4) (hl01 : l0 ≤ 1)
    (hP : 0 ≤ P) (hT : 0 ≤ T) (hQ : 0 ≤ Q)
    (hp : c3xWeightedDerivativeSize 3 α (rhoTDomain (centreTriangle 0 τ)) (pullbackRhoT φ) ≤ ENNReal.ofReal P)
    (hr : c3xHolderDerivativeSize 4 (α-1/2) (rhoTDomain (centreTriangle 0 τ)) (pullbackRhoT r) ≤ ENNReal.ofReal T)
    (hfp : c3xWeightedDerivativeSize 3 α (rhoTDomain (c3RestartFar a τ eta l0)) (pullbackRhoT φ) ≤ ENNReal.ofReal Q)
    (hfr : c3xHolderDerivativeSize 4 (α-1/2) (rhoTDomain (c3RestartFar a τ eta l0)) (pullbackRhoT r) ≤ ENNReal.ofReal Q) :
    let u := τ-eta
    let l := min a (u+2*l0)-u
    let H := a*K+K+|geometryBound K a (|Λ|)|+C
    let F := 2*max (16*T) (16*Q)+2*(2/eta)^(α-1/2)*
      (4*H/eta+(16*T+16*Q)*(8*eta)^(α-1/2))
    let T4 := 2*H/eta+F*(8*eta)^(α-1/2)
    let H3 := 8*eta+K+H*K^3+H*K^4+3*H^2*K^5
    let H4 := K^5*T4+10*H^2*K^6+15*H^3*K^7
    let B0 := 4*(M+a*K+K+2*C)
    let A := B0+2*B0/eta+8*P*eta^(α-1/2)+(181/100)*P
    let J := 8*((eta/4)^(-(1/2:ℝ))+(eta/8)^(-(1/2:ℝ)))*Q
    let B := B0+4*B0/eta+J*(8*eta)^α
    let Y := (2+2*(8*eta)^(1/2:ℝ)*(eta/2)^(-α))*(A+B)+(8*eta)^(1/2:ℝ)*J
    MemY3 α (r (u,u+l)) (coneDatum r φ u l) ∧
      y3Norm α (r (u,u+l)) (coneDatum r φ u l) ≤ 16*K^6*(1+H3)^3*Y+H4*B0 := by
  dsimp only
  let u := τ-eta
  let t := min a (u+2*l0)
  let l := t-u
  let H := a*K+K+|geometryBound K a (|Λ|)|+C
  let F := 2*max (16*T) (16*Q)+2*(2/eta)^(α-1/2)*
    (4*H/eta+(16*T+16*Q)*(8*eta)^(α-1/2))
  let T4 := 2*H/eta+F*(8*eta)^(α-1/2)
  let H3 := 8*eta+K+H*K^3+H*K^4+3*H^2*K^5
  let H4 := K^5*T4+10*H^2*K^6+15*H^3*K^7
  let B0 := 4*(M+a*K+K+2*C)
  have hK0 : 0 < K := zero_lt_one.trans_le hK
  have hM : 0 ≤ M := yNorm_nonneg.trans hNorm
  have hH : 0 ≤ H := by dsimp [H]; positivity
  have hF : 0 ≤ F := by dsimp [F]; positivity
  have hH4 : 0 ≤ H4 := by dsimp [H4,T4]; positivity
  have hB0 : 0 ≤ B0 := by dsimp [B0]; positivity
  have hut : τ < t := by dsimp [t,u]; apply lt_min hτa; linarith
  have hl : 0 < l := by dsimp [l,u]; linarith
  have hl8 : l ≤ 8*eta := by dsimp [l,t]; linarith [min_le_right a (u+2*l0)]
  have hll0 : l ≤ 2*l0 := by dsimp [l,t]; linarith [min_le_right a (u+2*l0)]
  have hu0 : 0 ≤ u := by dsimp [u]; linarith
  have ht : t ∈ Ioc 0 a := ⟨(hη.trans_le hητ).trans hut,min_le_left _ _⟩
  have hend : u+l=t := by dsimp [l]; ring
  have hS : ∀ v ∈ Icc u (u+l), (u,v) ∈ D := by
    intro v hv'
    exact hD ⟨hu0,hv'.1,by rw [hend] at hv'; exact hv'.2.trans ht.2⟩
  have hpos : ∀ v ∈ Icc u (u+l), 0 < partialV D r (u,v) := by
    intro v hv'
    exact hv _ ⟨hu0,hv'.1,by rw [hend] at hv'; exact hv'.2.trans ht.2⟩
  have hreg := Cxt273.c3Upg_classical_tracked hΛ hα ha haR hdev hd hD hv
  have hFarD : c3RestartFar a τ eta l0 ⊆ centreTriangle 0 a := by
    intro p hp'
    exact ⟨hp'.1.1,by linarith [hp'.1.2,hp'.2.1],hp'.2.2.trans (min_le_left _ _)⟩
  have hφold : ContDiffOn ℝ 3 φ (centreTriangle 0 τ) :=
    hreg.2.2.1.mono (fun p hp' => ⟨hp'.1,hp'.2.1,hp'.2.2.trans hτa.le⟩)
  have hphys := c3Upg_scheduledTrace_y3Norm_uniform_of_far_inputs hdev hd hNorm hα
    hK0.le ha.le hη hητ hτa hstep hD hb hC hP hQ hTop hφold hp (hreg.2.2.1.mono hFarD) hfp
  have hchart := c3Upg_scheduledRadius_bounds hdev hΛ hd hα ha haR hK hD hv hb hC hTop
    hη hητ hτa hstep hT hQ hr hfr
  have hρ : 0 < r (u,u+l) := (gtCtRs_coneChart hdev hl hS hpos).2.2.1
  have hρ1 : r (u,u+l) ≤ 1 := by
    have hh := (BpMon4.gt08_radiusFlatBound hdev hΛ (hS (u+l) ⟨by linarith,le_rfl⟩)).2
    linarith
  have hcap : ∀ x ∈ Icc (0:ℝ) l,
      K⁻¹ ≤ derivWithin (fun x => r (u,u+x)) (Icc 0 l) x ∧
      derivWithin (fun x => r (u,u+x)) (Icc 0 l) x ≤ (K⁻¹)⁻¹ ∧
      |iteratedDerivWithin 2 (fun x => r (u,u+x)) (Icc 0 l) x| ≤ H ∧
      |iteratedDerivWithin 3 (fun x => r (u,u+x)) (Icc 0 l) x| ≤ H ∧
      |iteratedDerivWithin 4 (fun x => r (u,u+x)) (Icc 0 l) x| ≤ T4 := by
    simpa only [inv_inv] using hchart.2.2.1
  have hbnd := c3Upg_coneDatum_y3Norm_bound hdev hα hl
    ⟨inv_pos.mpr hK0,inv_le_one_of_one_le₀ hK⟩ hS hpos hphys.1 hchart.1 hρ1 hcap
  have hlo := Pers270.ctxPers_modelDatum hdev hb (gtCtY1_c3_mem hd.1 α hα.2) hNorm
    hα hK0.le ha.le ht.1
    (fun p hp' => ⟨hp'.1,hp'.2.1,hp'.2.2.trans ht.2,hD ⟨hp'.1,hp'.2.1,hp'.2.2.trans ht.2⟩⟩)
    hC (hTop t ht) (show u ∈ Ico 0 t from ⟨hu0,by dsimp [u]; linarith⟩)
  have hck : ckNorm 1 l (fun x => φ (u,u+x)) ≤ B0 :=
    ((ckNorm_mono hlo.1.1 (by norm_num : 1 ≤ 2)).trans (le_add_of_nonneg_right ySemi_nonneg)).trans hlo.2
  have hck0 : 0 ≤ ckNorm 1 l (fun x => φ (u,u+x)) := ckNorm_nonneg
  have hy0 : 0 ≤ y3Norm α l (fun x => φ (u,u+x)) := y3Norm_nonneg
  refine ⟨hbnd.1,hbnd.2.trans ?_⟩
  simp only [inv_inv,inv_pow] at *
  have hH3 : l+K+H*K^3+H*K^4+3*H^2*K^5 ≤ H3 := by dsimp [H3]; linarith
  have hpow : r (u,u+l)^(1-(α-1/2)) ≤ 1 :=
    Real.rpow_le_one hρ.le hρ1 (by linarith only [hα.2])
  have hlast : r (u,u+l)^(1-(α-1/2))*H4*ckNorm 1 l (fun x => φ (u,u+x)) ≤ H4*B0 := by
    calc _ ≤ 1*H4*B0 := by gcongr
      _ = _ := by ring
  apply add_le_add ?_ hlast
  gcongr
  exact hphys.2

end CriticalCollapse.Upg277
