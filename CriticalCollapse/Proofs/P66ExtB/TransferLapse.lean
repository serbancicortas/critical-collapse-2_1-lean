module

public import CriticalCollapse.Proofs.P66ExtB.PositiveCoordinate
public import CriticalCollapse.Proofs.BnChainA.LapseRescaling

set_option autoImplicit false

@[expose] public section
namespace CriticalCollapse.P66ExtB
open Set B0 BnChainA

/-- Graph node P66-TRANS (P66-BOOTSTRAP L406–420, TeX L2686–2692).
The positive-chart comparison uses the characteristic lapse normalization
of BN-02 and the inverse of the physical integral chart, even when that
chart starts at a different negative endpoint. -/
theorem p66Trans_lapse_on_positive_chart
    {n : ℕ} {a V₀ lo ε : ℝ} {Ω r : ℝ × ℝ → ℝ} {OB : ℝ → ℝ}
    (hV₀ : 0 < V₀) (hlo : lo ≤ 0) (hε : 0 < ε)
    (hΩ : ContDiffOn ℝ 3 Ω (regionExt a V₀))
    (hr : ContDiffOn ℝ 4 r (regionExt a V₀))
    (hb : Elem.uEps ε ∈ Ico a 0)
    (hΩpos : ∀ v ∈ Icc 0 V₀, 0 < Ω (Elem.uEps ε,v))
    (hrpos : ∀ v ∈ Icc 0 V₀, 0 < partialV (regionExt a V₀) r (Elem.uEps ε,v))
    (hrOld : DifferentiableOn ℝ (fun v => r (Elem.uEps ε,v)) (Icc lo V₀))
    (hScale : ∀ v ∈ Icc 0 V₀,
      OB v / bnTildeJacobian n a V₀ Ω r ε v =
        |Elem.uEps ε|^(-ε*Elem.b0c n^2*(2-ε))*Ω (Elem.uEps ε,v)) :
    let b := Elem.uEps ε
    let S := Icc lo V₀
    let γ := fun v => Ω (b,v) / derivWithin (fun v => r (b,v)) S v
    let F := fun v => ∫ t in (0 : ℝ)..v, (2*|b|^(Elem.b0c n^2)/γ t)^(ε*(2-ε))
    let W := F V₀
    let T := Icc (F lo) W
    let V := Function.invFunOn F S
    let P := Icc 0 W
    0 < W → P ⊆ T → ContDiffOn ℝ 4 V T →
    MapsTo V P (Icc 0 V₀) → RightInvOn V F T →
    EqOn (fun w => Real.log (OB (V w) * derivWithin V T w))
      (fun w => -ε*Elem.b0c n^2*(2-ε)*Real.log |b| + Real.log (Ω (b,V w))) P := by
  intro b S γ F W T V P hW hPT hV hMap hRight
  have hcone : ∀ v ∈ Icc (0 : ℝ) V₀, (b,v) ∈ regionExt a V₀ :=
    fun _ hv => ⟨hb.1,hb.2,hv.1,hv.2⟩
  have hDiff : UniqueDiffOn ℝ (Icc (0 : ℝ) V₀) := uniqueDiffOn_Icc hV₀
  have hsub : Icc (0 : ℝ) V₀ ⊆ S := Icc_subset_Icc hlo le_rfl
  have hSlope : ∀ v ∈ Icc (0 : ℝ) V₀,
      derivWithin (fun x => r (b,x)) S v = partialV (regionExt a V₀) r (b,v) := by
    intro v hv
    rw [← derivWithin_subset hsub (hDiff v hv) (hrOld v (hsub hv))]
    exact (GammaCe.trace_hasDerivWithinAt hcone
      (hr.differentiableOn (by norm_num) _ (hcone v hv))).derivWithin (hDiff v hv)
  have hF : EqOn F (bnTildeV n a V₀ Ω r ε) (Icc 0 V₀) := by
    intro v hv
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hv.1] at ht
    dsimp [γ,bnTildeJacobian]
    rw [hSlope t ⟨ht.1,ht.2.trans hv.2⟩]
  intro w hw
  have hwUnique := uniqueDiffOn_Icc hW w hw
  have hv := hMap hw
  have hFD := (bn10i_coordinate_derivative (n := n) hV₀ hb hΩ hr hΩpos hrpos (V w) hv).1
  have hVD := ((hV.differentiableOn (by norm_num)) w (hPT hw)).hasDerivWithinAt.mono hPT
  have hComp := (hFD.congr_of_mem hF hv).comp w hVD hMap
  have hID : HasDerivWithinAt (fun t : ℝ => t)
      (bnTildeJacobian n a V₀ Ω r ε (V w) * derivWithin V T w) P w :=
    hComp.congr_of_mem (fun z hz => (hRight (hPT hz)).symm) hw
  have hProd := hID.derivWithin hwUnique
  rw [derivWithin_id' w P hwUnique] at hProd
  have hDen : 0 < bnTildeJacobian n a V₀ Ω r ε (V w) := by
    unfold bnTildeJacobian
    exact Real.rpow_pos_of_pos
      (div_pos (mul_pos two_pos (Real.rpow_pos_of_pos (abs_pos.mpr (Elem.uEps_neg hε).ne) _))
        (div_pos (hΩpos _ hv) (hrpos _ hv))) _
  have hInv : derivWithin V T w = (bnTildeJacobian n a V₀ Ω r ε (V w))⁻¹ := by
    apply (mul_left_cancel₀ hDen.ne')
    rw [← hProd,mul_inv_cancel₀ hDen.ne']
  change Real.log (OB (V w) * derivWithin V T w) = _
  rw [hInv, ← div_eq_mul_inv, hScale (V w) hv]
  have hbpos : 0 < |b| := abs_pos.mpr (Elem.uEps_neg hε).ne
  rw [Real.log_mul (Real.rpow_pos_of_pos hbpos _).ne' (hΩpos _ hv).ne', Real.log_rpow hbpos]

end CriticalCollapse.P66ExtB
