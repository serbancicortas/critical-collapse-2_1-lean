module

public import CriticalCollapse.Proofs.DsS3.NearPairs
public import CriticalCollapse.Proofs.DsS3.SeminormBounds

/-! # C3X-DS: first derivatives on the weighted Hölder class
Source: L.241–268. The only data assumptions
are continuity and finiteness of the landed Z seminorm, on `0 < δ ≤ 1`,
`1/2 < α < 1`. Both operator and coordinate choices are covered.
-/

@[expose] public section
namespace CriticalCollapse.DsS3
open Real Set MeasureTheory intervalIntegral Filter Topology
  CriticalCollapse.Abel CriticalCollapse.SideS CriticalCollapse.SideS2 CriticalCollapse.SideS3
  CriticalCollapse.ZClass CriticalCollapse.D1K0

/-- Graph node C3X-DS: every first derivative of S or D
has sup bound `(2/3)δ‖G‖₀`, seminorm bound
`9δ⟨G⟩+7δ^(1-β)‖G‖₀ ≤ 9δ^(1-β)‖G‖Z`, and zero centre trace.
Here `β=α-1/2`; the operators and partials are the landed integral operators
and frozen within-triangle derivatives. No input derivative is assumed. -/
theorem c3xDS {t₀ δ α : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hα : 1/2 < α) (hα1 : α < 1) (isS radial : Bool)
    {G : ℝ × ℝ → ℝ} (hG : ContinuousOn G (sideTriangle t₀ δ))
    (hsemi : zSemi α (sideTriangle t₀ δ) G < ⊤) :
    supNorm (sideTriangle t₀ δ) (firstPartial (sideTriangle t₀ δ) radial (sideOperator isS G)) ≤
        ENNReal.ofReal ((2/3)*δ)*supNorm (sideTriangle t₀ δ) G ∧
    zSemi α (sideTriangle t₀ δ) (firstPartial (sideTriangle t₀ δ) radial (sideOperator isS G)) ≤
        ENNReal.ofReal (9*δ)*zSemi α (sideTriangle t₀ δ) G+
          ENNReal.ofReal (7*δ^(1-(α-1/2)))*supNorm (sideTriangle t₀ δ) G ∧
    ENNReal.ofReal (9*δ)*zSemi α (sideTriangle t₀ δ) G+
        ENNReal.ofReal (7*δ^(1-(α-1/2)))*supNorm (sideTriangle t₀ δ) G ≤
      ENNReal.ofReal (9*δ^(1-(α-1/2)))*zNorm α (sideTriangle t₀ δ) G ∧
    (∀ t : ℝ, (0,t) ∈ sideTriangle t₀ δ →
      firstPartial (sideTriangle t₀ δ) radial (sideOperator isS G) (0,t) = 0) := by
  have hSupBound : supNorm (sideTriangle t₀ δ) G ≤ ENNReal.ofReal (sideC0Norm t₀ δ G) :=
    supNorm_le_ofReal (fun q hq => abs_le_sideC0Norm hG hq)
  have hSupFin : supNorm (sideTriangle t₀ δ) G ≠ ⊤ :=
    ne_top_of_le_ne_top (by simp) hSupBound
  have hHFin : holderSemi (α-1/2) (sideTriangle t₀ δ) G ≠ ⊤ :=
    ne_top_of_le_ne_top hsemi.ne le_self_add
  have hWFin : weightedSemi α (sideTriangle t₀ δ) G ≠ ⊤ :=
    ne_top_of_le_ne_top hsemi.ne le_add_self
  let M := (supNorm (sideTriangle t₀ δ) G).toReal
  let g := (holderSemi (α-1/2) (sideTriangle t₀ δ) G).toReal
  let w := (weightedSemi α (sideTriangle t₀ δ) G).toReal
  have hM0 : 0 ≤ M := ENNReal.toReal_nonneg
  have hg0 : 0 ≤ g := ENNReal.toReal_nonneg
  have hw0 : 0 ≤ w := ENNReal.toReal_nonneg
  have hM : ∀ q ∈ sideTriangle t₀ δ, |G q| ≤ M := fun q hq => abs_le_supNorm hSupFin hq
  have hHold : ∀ x ∈ sideTriangle t₀ δ, ∀ y ∈ sideTriangle t₀ δ,
      |G x-G y| ≤ g*zDist x y^(α-1/2) :=
    fun x hx y hy => abs_sub_le_holderSemi hHFin hx hy
  have hWeight : ∀ x ∈ sideTriangle t₀ δ, ∀ y ∈ sideTriangle t₀ δ,
      0 < zDist x y → zDist x y ≤ x.1/2 → sqrt x.1*|G x-G y| ≤ w*zDist x y^α := by
    intro x hx y hy hd hn
    simpa only [Real.sqrt_eq_rpow] using weighted_le_weightedSemi hWFin hx hy hd hn
  have hRad := fun (p : ℝ × ℝ) (hp : p ∈ sideTriangle t₀ δ) =>
    firstPartial_radial_bound hδ isS radial hG hM hp
  have hNear := fun (x : ℝ × ℝ) (hx : x ∈ sideTriangle t₀ δ)
      (y : ℝ × ℝ) (hy : y ∈ sideTriangle t₀ δ) (hd : 0 < zDist x y)
      (hn : zDist x y ≤ max x.1 y.1/2) =>
    firstPartial_near_of_bounds hδ hα hα1 hg0 hw0 isS radial hG hM hHold hWeight hx hy hd hn
  have hOut := c3xDS_seminorms_of_pair_bounds hδ hα hα1 (add_nonneg hg0 hw0) hM0
    hRad hNear
  have hAg : ENNReal.ofReal (g+w) = zSemi α (sideTriangle t₀ δ) G :=
    ofReal_toReal_add_le hHFin hWFin
  have hMg : ENNReal.ofReal M = supNorm (sideTriangle t₀ δ) G := ENNReal.ofReal_toReal hSupFin
  refine ⟨?_,?_,?_,(c3xDS_sup_and_center hδ isS radial hG).2⟩
  · calc
      _ ≤ ENNReal.ofReal ((2/3)*δ*M) := supNorm_le_ofReal (fun p hp => by
        have hb := hRad p hp
        nlinarith [mul_le_mul_of_nonneg_right hp.2.1 hM0])
      _ = _ := ofReal_mul_toReal (by positivity) hSupFin
  · calc
      _ ≤ ENNReal.ofReal (4*δ*(g+w)+(16/3)*δ^(1-(α-1/2))*M)+
          ENNReal.ofReal (5*δ*(g+w)+δ^(1-(α-1/2))*M) := add_le_add hOut.1 hOut.2
      _ = ENNReal.ofReal ((4*δ*(g+w)+(16/3)*δ^(1-(α-1/2))*M)+
          (5*δ*(g+w)+δ^(1-(α-1/2))*M)) := (ENNReal.ofReal_add (by positivity) (by positivity)).symm
      _ ≤ ENNReal.ofReal (9*δ*(g+w)+7*δ^(1-(α-1/2))*M) := by
        apply ENNReal.ofReal_le_ofReal
        nlinarith [mul_nonneg (Real.rpow_nonneg hδ.le (1-(α-1/2))) hM0]
      _ = _ := by
        rw [ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_mul (by positivity : 0 ≤ 9*δ),hAg,
          ENNReal.ofReal_mul (by positivity : 0 ≤ 7*δ^(1-(α-1/2))),hMg]
  · have hδpow : δ ≤ δ^(1-(α-1/2)) := by
      calc δ = δ^(1:ℝ) := (Real.rpow_one _).symm
           _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by linarith)
    have hc9 : ENNReal.ofReal (9*δ) ≤ ENNReal.ofReal (9*δ^(1-(α-1/2))) :=
      ENNReal.ofReal_le_ofReal (by linarith)
    have hc7 : ENNReal.ofReal (7*δ^(1-(α-1/2))) ≤ ENNReal.ofReal (9*δ^(1-(α-1/2))) :=
      ENNReal.ofReal_le_ofReal (by nlinarith [Real.rpow_nonneg hδ.le (1-(α-1/2))])
    calc
      _ ≤ ENNReal.ofReal (9*δ^(1-(α-1/2)))*zSemi α (sideTriangle t₀ δ) G+
          ENNReal.ofReal (9*δ^(1-(α-1/2)))*supNorm (sideTriangle t₀ δ) G := by
        exact add_le_add (mul_le_mul hc9 le_rfl bot_le bot_le) (mul_le_mul hc7 le_rfl bot_le bot_le)
      _ = _ := by rw [zNorm,mul_add,add_comm]

/-- Graph node C3X-DS (L.241, L.244): the output first partial is continuous
on the closed triangle, under continuity of the source alone. -/
theorem c3xDS_firstPartial_continuous {t₀ δ : ℝ} (hδ : 0 < δ) (isS radial : Bool)
    {G : ℝ × ℝ → ℝ} (hG : ContinuousOn G (sideTriangle t₀ δ)) :
    ContinuousOn (firstPartial (sideTriangle t₀ δ) radial (sideOperator isS G))
      (sideTriangle t₀ δ) := by
  have hreg : ContDiffOn ℝ 1 (sideOperator isS G) (sideTriangle t₀ δ) := by
    cases isS
    · exact gtCtD1_k0_contDiffOn t₀ hδ hG
    · exact (gtCtS3a_oneDerivative hG).1
  have hc := hreg.continuousOn_fderivWithin (uniqueDiffOn_sideTriangle hδ) (by norm_num)
  cases radial <;> exact hc.clm_apply continuousOn_const

end CriticalCollapse.DsS3
