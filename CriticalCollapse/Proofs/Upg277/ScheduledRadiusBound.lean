module

public import CriticalCollapse.Proofs.Upg277.OutgoingHolderBound
public import CriticalCollapse.Proofs.Upg277.PhysicalRadiusChart
public import CriticalCollapse.Proofs.Upg277.GaugeUniformBound
public import CriticalCollapse.Proofs.Upg277.BottomSupBound
public import CriticalCollapse.Proofs.Cxt273.Upgrade

@[expose] public section
namespace CriticalCollapse.Upg277
open Set CentreExt DoubleNull Loc4b YClass ZClass CextO2 CextO3 BdBondi
open scoped ENNReal

/-- Graph node C3-UPG(iv), actual full restart radius chart
(619–622): the uniform physical C3 cap and old/far
fourth Holder sizes bound the full fourth jet by interpolation.
Classical C4 regularity is supplied by landed C3-UPG(i), independently
of this numerical estimate; no compact high cap enters the bound. -/
theorem c3Upg_scheduledRadius_bounds {Λ R a α K C τ eta l0 T Q : ℝ}
    {d : ℝ → ℝ} {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hdev : IsDevelopment 2 Λ R d D Ω r φ) (hΛ : Λ < 0)
    (hd : MemY3 α R d) (hα : 1/2 < α ∧ α < 1)
    (ha : 0 < a) (haR : a ≤ 2*R) (hK : 1 ≤ K)
    (hD : centreTriangle 0 a ⊆ D)
    (hv : ∀ p ∈ centreTriangle 0 a, 0 < partialV D r p)
    (hb : LowerBounds K (lowerRegion a D) D Ω r φ)
    (hC : 0 ≤ C) (hTop : ∀ t ∈ Ioc 0 a, truncatedTopTwo α t Ω r φ ≤ ENNReal.ofReal C)
    (hη : 0 < eta) (hητ : eta ≤ τ) (hτa : τ < a) (hstep : eta=l0/4)
    (hT : 0 ≤ T) (hQ : 0 ≤ Q)
    (hOld : c3xHolderDerivativeSize 4 (α-1/2)
      (rhoTDomain (centreTriangle 0 τ)) (pullbackRhoT r) ≤ ENNReal.ofReal T)
    (hFar : c3xHolderDerivativeSize 4 (α-1/2)
      (rhoTDomain (c3RestartFar a τ eta l0)) (pullbackRhoT r) ≤ ENNReal.ofReal Q) :
    let u := τ-eta
    let l := min a (u+2*l0)-u
    let χ := fun x => r (u,u+x)
    let H := a*K+K+|geometryBound K a (|Λ|)|+C
    let F := 2*max (16*T) (16*Q)+2*(2/eta)^(α-1/2)*
      (4*H/eta+(16*T+16*Q)*(8*eta)^(α-1/2))
    ContDiffOn ℝ 4 χ (Icc 0 l) ∧ ckNorm 3 l χ ≤ H ∧
      (∀ x ∈ Icc 0 l,
        K⁻¹ ≤ derivWithin χ (Icc 0 l) x ∧ derivWithin χ (Icc 0 l) x ≤ K ∧
        |iteratedDerivWithin 2 χ (Icc 0 l) x| ≤ H ∧
        |iteratedDerivWithin 3 χ (Icc 0 l) x| ≤ H ∧
        |iteratedDerivWithin 4 χ (Icc 0 l) x| ≤ 2*H/eta+F*(8*eta)^(α-1/2)) ∧
      holderSemi1 (α-1/2) (Icc 0 l) (iteratedDerivWithin 4 χ (Icc 0 l)) ≤ ENNReal.ofReal F := by
  dsimp only
  let u := τ-eta
  let t := min a (u+2*l0)
  let l := t-u
  let χ := fun x => r (u,u+x)
  let H := a*K+K+|geometryBound K a (|Λ|)|+C
  let F := 2*max (16*T) (16*Q)+2*(2/eta)^(α-1/2)*
    (4*H/eta+(16*T+16*Q)*(8*eta)^(α-1/2))
  have hH : 0 ≤ H := by dsimp [H]; positivity
  have hF : 0 ≤ F := by dsimp [F]; positivity
  have hβ : 0 ≤ α-1/2 := by linarith only [hα.1]
  have hut : τ < t := by dsimp [t,u]; apply lt_min hτa; linarith
  have hl : eta < l := by dsimp [l,u]; linarith
  have hl8 : l ≤ 8*eta := by dsimp [l,t]; linarith [min_le_right a (u+2*l0)]
  have hu0 : 0 ≤ u := by dsimp [u]; linarith
  have ht : t ∈ Ioc 0 a := ⟨(hη.trans_le hητ).trans hut,min_le_left _ _⟩
  have hmap : ∀ x ∈ Icc (0:ℝ) l, (u,u+x) ∈ centreTriangle 0 a := by
    intro x hx
    exact ⟨hu0,by linarith [hx.1],by dsimp [l] at hx; linarith [hx.2,ht.2]⟩
  have hreg := Cxt273.c3Upg_classical_tracked hΛ hα ha haR hdev hd hD hv
  have hχ : ContDiffOn ℝ 4 χ (Icc 0 l) := hreg.2.1.comp (by fun_prop) hmap
  have hlow := c3Upg_physicalRadius_low_chart hdev hb ha.le hK ht.1
    (fun p hp => ⟨hp.1,hp.2.1,hp.2.2.trans ht.2,hD ⟨hp.1,hp.2.1,hp.2.2.trans ht.2⟩⟩)
    hC (hTop t ht) (show u ∈ Ico 0 t from ⟨hu0,by dsimp [u]; linarith⟩)
  have hLow : ∀ x ∈ Icc (0:ℝ) l, |iteratedDerivWithin 3 χ (Icc 0 l) x| ≤ H :=
    fun x hx => (hlow.2.2 x hx).2.2.2
  have hτ : 0 < τ := hη.trans_le hητ
  have oldMap : ∀ x ∈ Icc (0:ℝ) eta, (u,u+x) ∈ centreTriangle 0 τ := by
    intro x hx
    exact ⟨hu0,by linarith [hx.1],by dsimp [u]; linarith [hx.2]⟩
  have farMap : ∀ x ∈ Icc (eta/2) l, (u,u+x) ∈ c3RestartFar a τ eta l0 := by
    intro x hx
    exact ⟨⟨hu0,by dsimp [u]; linarith⟩,by dsimp [u]; linarith [hx.1],by dsimp [l] at hx; linarith [hx.2]⟩
  have hFarD : c3RestartFar a τ eta l0 ⊆ centreTriangle 0 a := by
    intro p hp
    exact ⟨hp.1.1,by linarith [hp.1.2,hp.2.1],hp.2.2.trans (min_le_left _ _)⟩
  have hQud : UniqueDiffOn ℝ (c3RestartFar a τ eta l0) :=
    (uniqueDiffOn_Icc (by linarith : (0:ℝ) < τ-eta+eta/4)).prod
      (uniqueDiffOn_Icc (by dsimp [t,u] at hut; linarith : τ-eta/2 < min a (τ-eta+2*l0)))
  have hold := c3Upg_outgoing_holder_le hη (uniqueDiffOn_centreTriangle hτ)
    (hreg.2.1.mono (fun p hp => ⟨hp.1,hp.2.1,hp.2.2.trans hτa.le⟩)) hβ oldMap hOld
  have hfar := c3Upg_outgoing_holder_le (by linarith : eta/2 < l) hQud
    (hreg.2.1.mono hFarD) hβ farMap hFar
  norm_num only [Nat.reducePow] at hold hfar
  have hh := c3Upg_restartGauge_uniform_holder_le (τ := eta) (t := l) hη hβ hl
    (by linarith) hH (by positivity : 0 ≤ 16*T) (by positivity : 0 ≤ 16*Q)
    (by simpa only [sub_self] using hχ) (by simpa only [sub_self] using hLow)
    (by simpa only [sub_self] using hold) (by simpa only [show eta-eta/2=eta/2 by ring] using hfar)
  have hh' : holderSemi1 (α-1/2) (Icc 0 l) (iteratedDerivWithin 4 χ (Icc 0 l)) ≤ ENNReal.ofReal F := by
    simpa only [sub_self] using hh
  have hsup := c3Upg_top_sup_of_lower_and_holder (hη.trans hl) hβ hF
    (hχ.continuousOn_iteratedDerivWithin (by norm_num) (uniqueDiffOn_Icc (hη.trans hl)))
    (fun x hx => YClass.hasDerivWithinAt_iter hχ (hη.trans hl) (by norm_num : 3 < 4) hx)
    hLow (holder1_pairs_of_le hF hh')
  refine ⟨hχ,hlow.2.1,?_,hh'⟩
  intro x hx
  refine ⟨(hlow.2.2 x hx).1,(hlow.2.2 x hx).2.1,(hlow.2.2 x hx).2.2.1,(hlow.2.2 x hx).2.2.2,?_⟩
  have hdiv : 2*H/l ≤ 2*H/eta := div_le_div_of_nonneg_left (by positivity) hη hl.le
  have hp := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (hη.trans hl).le hl8 hβ) hF
  have hs := hsup x hx
  simp only [sub_zero] at hs
  linarith

end CriticalCollapse.Upg277
