module

public import CriticalCollapse.Proofs.Upg277.BoundedLogGauge
public import CriticalCollapse.Proofs.Upg277.BoundedGaugeBounds
public import CriticalCollapse.Proofs.Upg277.TranslatedJetBounds
public import CriticalCollapse.Proofs.Upg277.ScheduledGaugeBound

@[expose] public section
namespace CriticalCollapse.Upg277
open Set CentreExt DoubleNull Loc4b YClass ZClass CextO2 CextO3 BdBondi Rs264
open scoped ENNReal Pointwise

/-- Graph node C3-UPG(iv), actual scheduled second-chart inputs
(619–622): all low jets and slopes and the affine
fourth sup/Holder and third log-slope Holder caps of G(v)=2r(u,v)
are derived on the actual unshifted cone interval. One choice of
coefficients precedes the fields, time and old/far radius sizes. -/
theorem c3Upg_scheduledChart_boundedScale (K s L α eta C : ℝ)
    (hK : 1 ≤ K) (hs : 0 < s) (hL0 : 0 ≤ L) (hα : 1/2 < α ∧ α < 1)
    (hη : 0 < eta) (hC : 0 ≤ C) :
    ∃ B U E J : ℝ, 1 ≤ B ∧ 0 ≤ U ∧ 0 ≤ E ∧ 0 ≤ J ∧
    ∀ (a : ℝ), 0 < a → a ≤ s →
    ∀ (Λ R τ l0 : ℝ) (d : ℝ → ℝ) (D : Set (ℝ × ℝ)) (Ω r φ : ℝ × ℝ → ℝ),
      |Λ|=L → Λ<0 → a ≤ 2*R → IsDevelopment 2 Λ R d D Ω r φ →
      MemY3 α R d → centreTriangle 0 a ⊆ D →
      (∀ p ∈ centreTriangle 0 a, 0 < partialV D r p) →
      LowerBounds K (lowerRegion a D) D Ω r φ →
      (∀ t ∈ Ioc 0 a, truncatedTopTwo α t Ω r φ ≤ ENNReal.ofReal C) →
      eta ≤ τ → τ<a → eta=l0/4 →
      ∀ T Q : ℝ, 0 ≤ T → 0 ≤ Q →
      c3xHolderDerivativeSize 4 (α-1/2) (rhoTDomain (centreTriangle 0 τ)) (pullbackRhoT r) ≤ ENNReal.ofReal T →
      c3xHolderDerivativeSize 4 (α-1/2) (rhoTDomain (c3RestartFar a τ eta l0)) (pullbackRhoT r) ≤ ENNReal.ofReal Q →
      let u := τ-eta
      let t := min a (u+2*l0)
      let G := fun v => 2*r (u,v)
      let I := Icc u t
      IsIncrDiffeoOn 4 G (Function.invFunOn G I) I (G '' I) ∧ G u=0 ∧
      (∀ v ∈ I, (2*K)⁻¹ ≤ derivWithin G I v ∧ derivWithin G I v ≤ ((2*K)⁻¹)⁻¹) ∧
      (∀ j, 1 ≤ j → j ≤ 3 → ∀ v ∈ I, |iteratedDerivWithin j G I v| ≤ B) ∧
      (∀ v ∈ I, |iteratedDerivWithin 4 G I v| ≤ U*(1+T+Q)) ∧
      holderSemi1 (α-1/2) I (iteratedDerivWithin 4 G I) ≤ ENNReal.ofReal (E*(1+T+Q)) ∧
      ContDiffOn ℝ 3 (fun v => Real.log (derivWithin G I v)) I ∧
      holderSemi1 (α-1/2) I
        (iteratedDerivWithin 3 (fun v => Real.log (derivWithin G I v)) I) ≤ ENNReal.ofReal (J*(1+T+Q)) := by
  let H := s*K+K+|geometryBound K s L|+C
  let v := (8*eta)^(α-1/2)
  let z := (2/eta)^(α-1/2)
  let F0 := 32+2*z*(4*H/eta+16*v)
  let B := 2*K+2*H+1
  let U := 2*(2*H/eta+F0*v)
  let E := 2*F0
  have hK0 := zero_le_one.trans hK
  have hH : 0 ≤ H := by dsimp [H]; positivity
  have hv0 : 0 ≤ v := by dsimp [v]; positivity
  have hz0 : 0 ≤ z := by dsimp [z]; positivity
  have hF0 : 0 ≤ F0 := by dsimp [F0]; positivity
  have hB : 1 ≤ B := by dsimp [B]; linarith only [hK,hH]
  have hU : 0 ≤ U := by dsimp [U]; positivity
  have hE : 0 ≤ E := by dsimp [E]; positivity
  obtain ⟨J,hJ,hlog⟩ := c3Upg_scheduledLogGauge_boundedScale K s L α eta C hK hs hL0 hα hη hC
  refine ⟨B,U,E,J,hB,hU,hE,hJ,?_⟩
  intro a ha has Λ R τ l0 d D Ω r φ hL hΛ haR hdev hd hD hv hb hTop hητ hτa hstep T Q hT hQ hOld hFar
  dsimp only
  let u := τ-eta
  let t := min a (u+2*l0)
  let l := t-u
  let G := fun v => 2*r (u,v)
  let G0 := fun x => 2*r (u,u+x)
  let I := Icc u t
  let F := 2*max (16*T) (16*Q)+2*z*(4*H/eta+(16*T+16*Q)*v)
  let Z := 1+T+Q
  have hZ : 1 ≤ Z := by dsimp [Z]; linarith only [hT,hQ]
  have hFE : F ≤ F0*Z := by
    have hm : max (16*T) (16*Q) ≤ 16*Z := max_le (by dsimp [Z]; linarith only [hQ]) (by dsimp [Z]; linarith only [hT])
    have h0 : 4*H/eta ≤ (4*H/eta)*Z := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hZ (show 0 ≤ 4*H/eta by positivity)
    calc F ≤ 2*(16*Z)+2*z*((4*H/eta)*Z+(16*Z)*v) := by
           dsimp [F]; gcongr; dsimp [Z]; linarith only [hT,hQ]
         _ = F0*Z := by dsimp [F0]; ring
  have htn : τ < t := by dsimp [t,u]; apply lt_min hτa; linarith only [hη,hstep]
  have hl : 0 < l := by dsimp [l,u]; linarith only [htn,hη]
  have hend : u+l=t := by dsimp [l]; ring
  have hg0 := c3Upg_scheduledGauge_boundedScale hdev hΛ hd hα ha has haR hK hD hv hb hC hTop
    hη hητ hτa hstep hT hQ hOld hFar
  rw [hL] at hg0
  have hGc : ContDiffOn ℝ 4 G I := hg0.1
  have hraw := hg0.2.1
  have h4 := hg0.2.2
  have hlow : ∀ x ∈ I, 0 < derivWithin G I x := fun x hx =>
    (show 0 < 2*K⁻¹ by positivity).trans_le (hraw x hx).1
  have hmono := Model2.isIncrDiffeoOn_of_contDiffOn_derivWithin_pos ordConnected_Icc
    (show I.Nontrivial from ⟨u,⟨le_rfl,by dsimp [l] at hl; linarith only [hl]⟩,t,
      ⟨by dsimp [l] at hl; linarith only [hl],le_rfl⟩,by dsimp [l] at hl; linarith only [hl]⟩)
    hGc (by norm_num) hlow
  have hS : ∀ x ∈ Icc u (u+l), (u,x) ∈ D := by
    intro x hx
    apply hD
    rw [hend] at hx
    exact ⟨by dsimp [u]; linarith only [hητ],hx.1,hx.2.trans (min_le_left _ _)⟩
  have hpos : ∀ x ∈ Icc u (u+l), 0 < partialV D r (u,x) := by
    intro x hx
    apply hv
    rw [hend] at hx
    exact ⟨by dsimp [u]; linarith only [hητ],hx.1,hx.2.trans (min_le_left _ _)⟩
  have hzero := (gtCtRs_coneChart hdev hl hS hpos).2.1
  have hl0 := hlog a ha has Λ R τ l0 d D Ω r φ hL hΛ haR hdev hd hD hv hb hTop hητ hτa hstep T Q hT hQ hOld hFar
  have hJZ : 0 ≤ J*Z := by positivity
  have htrans := c3Upg_translatedJet_holder_le (u := u) hJZ hl0.1 hl0.2
  have heSet : -u +ᵥ Icc u (u+l)=Icc (0:ℝ) l := by
    ext x; constructor
    · rintro ⟨y,hy,rfl⟩; simp only [vadd_eq_add]; exact ⟨by linarith only [hy.1],by linarith only [hy.2]⟩
    · intro hx; exact ⟨u+x,⟨by linarith only [hx.1],by linarith only [hx.2]⟩,by simp [vadd_eq_add]⟩
  have heG : (fun x => G0 (x-u))=G := by funext x; dsimp [G0,G]; rw [add_sub_cancel]
  have heJ : (fun x => Real.log (derivWithin G I x))=
      (fun x => Real.log (derivWithin G0 (Icc 0 l) (x-u))) := by
    funext x
    congr 1
    rw [← heG]
    have hj : iteratedDerivWithin 1 (fun x => G0 (x-u)) (Icc u (u+l)) x=
        iteratedDerivWithin 1 G0 (Icc 0 l) (x-u) := by
      rw [iteratedDerivWithin_comp_sub_const,heSet]
    simpa only [iteratedDerivWithin_one,hend] using hj
  have hshiftC : ContDiffOn ℝ 3 (fun x => Real.log (derivWithin G I x)) I := by
    rw [heJ]
    have hc := htrans.1
    change ContDiffOn ℝ 3 (fun x => Real.log (derivWithin G0 (Icc 0 l) (x-u))) (Icc u (u+l)) at hc
    rw [hend] at hc
    exact hc
  have hshiftH : holderSemi1 (α-1/2) I
      (iteratedDerivWithin 3 (fun x => Real.log (derivWithin G I x)) I) ≤ ENNReal.ofReal (J*Z) := by
    rw [heJ]
    have hh := htrans.2
    change holderSemi1 (α-1/2) (Icc u (u+l))
      (iteratedDerivWithin 3 (fun x => Real.log (derivWithin G0 (Icc 0 l) (x-u))) (Icc u (u+l))) ≤ ENNReal.ofReal (J*Z) at hh
    rw [hend] at hh
    exact hh
  refine ⟨hmono,hzero,?_,?_,?_,?_,hshiftC,hshiftH⟩
  · intro x hx
    constructor
    · have hc : (2*K)⁻¹ ≤ 2*K⁻¹ := by rw [mul_inv_rev]; norm_num; linarith [inv_nonneg.mpr hK0]
      exact hc.trans (hraw x hx).1
    · simpa only [inv_inv] using (hraw x hx).2.1
  · intro j hj hj3 x hx
    rcases (by omega : j=1 ∨ j=2 ∨ j=3) with rfl | rfl | rfl
    · rw [iteratedDerivWithin_one,abs_of_pos (hlow x hx)]
      exact (hraw x hx).2.1.trans (by dsimp [B]; linarith only [hH])
    · exact (hraw x hx).2.2.1.trans (by dsimp [B]; linarith only [hK0])
    · exact (hraw x hx).2.2.2.1.trans (by dsimp [B]; linarith only [hK0])
  · intro x hx
    apply (hraw x hx).2.2.2.2.trans
    have hc : 2*H/eta ≤ (2*H/eta)*Z := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hZ (show 0 ≤ 2*H/eta by positivity)
    calc _ ≤ 2*((2*H/eta)*Z+(F0*Z)*v) := by change 2*(2*H/eta+F*v) ≤ _; gcongr
         _ = U*Z := by dsimp [U]; ring
  · apply h4.trans (ENNReal.ofReal_le_ofReal ?_)
    change 2*F ≤ E*Z
    calc 2*F ≤ 2*(F0*Z) := mul_le_mul_of_nonneg_left hFE (by norm_num)
         _ = E*Z := by dsimp [E]; ring

end CriticalCollapse.Upg277
