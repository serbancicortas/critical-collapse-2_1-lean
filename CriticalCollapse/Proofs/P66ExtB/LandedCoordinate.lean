module

public import CriticalCollapse.Proofs.RrChainC.Coordinate
public import CriticalCollapse.Proofs.P66ExtB.PowerCoordinate

set_option autoImplicit false

@[expose] public section
namespace CriticalCollapse.P66ExtB
open Set GammaCe

/-- Source L.2686 and L.2779: on the original closed cone the actual
quotient lapse has three continuous derivatives. Its denominator is the
within derivative of the radius trace, on that same interval. -/
theorem sourceMetricGamma_regular {b ε Λ vC VC V₀ : ℝ}
    {D : NonCollapsingInteriorData b ε Λ}
    (E : NonCollapsingExteriorData D vC VC V₀) :
    let S := Icc VC V₀
    let γ := fun v => E.OmegaSq (b,v)/partialV E.domain E.radius (b,v)
    ContDiffOn ℝ 3 γ S ∧ (∀ v ∈ S, 0 < γ v) ∧
    (∀ v ∈ S, derivWithin (fun v => E.radius (b,v)) S v =
      partialV E.domain E.radius (b,v)) := by
  dsimp only
  have hΩ : ContDiffOn ℝ 3 (fun v => E.OmegaSq (b,v)) (Icc VC V₀) :=
    E.solution.2.2.1.comp (contDiffOn_const.prodMk contDiffOn_id) E.cone
  have hr : ContDiffOn ℝ 4 (fun v => E.radius (b,v)) (Icc VC V₀) :=
    E.solution.2.2.2.1.comp (contDiffOn_const.prodMk contDiffOn_id) E.cone
  have hder : ∀ v ∈ Icc VC V₀,
      derivWithin (fun v => E.radius (b,v)) (Icc VC V₀) v =
        partialV E.domain E.radius (b,v) := by
    intro v hv
    exact (trace_hasDerivWithinAt E.cone
      (E.solution.2.2.2.1.differentiableOn (by norm_num) _ (E.cone v hv))).derivWithin
      (uniqueDiffOn_Icc E.hVCV0 v hv)
  have hR : ContDiffOn ℝ 3 (fun v => partialV E.domain E.radius (b,v)) (Icc VC V₀) :=
    (hr.derivWithin (uniqueDiffOn_Icc E.hVCV0) (by norm_num)).congr
      (fun v hv => (hder v hv).symm)
  exact ⟨hΩ.div hR (fun v hv => (E.dRadius_pos v hv).ne'),
    fun v hv => div_pos (E.solution.2.2.2.2.2.1 _ (E.cone v hv)) (E.dRadius_pos v hv),hder⟩

/-- Graph predecessor P:region-ii-epsilon-part-2-proposition#renormalized-coordinate
(source L.2681-2695, extended at L.2779), inverse-chart bridge for P66-TRANS.
The new squared lapse is the actual metric transformation Omega_old^2 dV/dw.
All four source identities, C4 chart regularity and every outgoing jet
identification are derived from the existing source-data carrier. No
normalization identity is imposed on a free new lapse. -/
theorem sourceRenormalizedCoordinate_inverse {b ε Λ vC VC V₀ q : ℝ}
    {D : NonCollapsingInteriorData b ε Λ}
    (E : NonCollapsingExteriorData D vC VC V₀) (hVC : VC ≤ 0) (hV₀ : 0 < V₀) :
    let S := Icc VC V₀
    let γ := fun v => E.OmegaSq (b,v)/derivWithin (fun v => E.radius (b,v)) S v
    let F := fun v => ∫ t in (0 : ℝ)..v, (2*|b|^q/γ t)^(ε*(2-ε))
    let T := Icc (F VC) (F V₀)
    let V := Function.invFunOn F S
    let Ωnew := fun w => E.OmegaEpsSq (b,V w)*derivWithin V T w
    let φnew := fun w => E.phiEps (b,V w)
    let rnew := fun w => E.radiusEps (b,V w)
    F 0 = 0 ∧ F VC < F V₀ ∧ F '' S = T ∧
    ContDiffOn ℝ 4 F S ∧ ContDiffOn ℝ 4 V T ∧
    MapsTo V T S ∧ LeftInvOn V F S ∧ RightInvOn V F T ∧
    (∀ v ∈ S,
      derivWithin (fun v => Real.log (E.OmegaEpsSq (b,v))) S v =
        derivWithin (fun v => Real.log (E.OmegaSq (b,v))) S v-
          ε*(2-ε)*derivWithin (fun v => Real.log (γ v)) S v) ∧
    (∀ w ∈ T, Ωnew w = |b|^(-ε*q*(2-ε))*E.OmegaSq (b,V w)) ∧
    (∀ w ∈ T,
      derivWithin (fun w => Real.log (Ωnew w)) T w =
        derivWithin V T w*
          derivWithin (fun v => Real.log (E.OmegaSq (b,v))) S (V w)) ∧
    ContDiffOn ℝ 3 (fun w => Real.log (Ωnew w)) T ∧
    ContDiffOn ℝ 3 φnew T ∧ ContDiffOn ℝ 4 rnew T ∧
    (∀ j : ℕ, ∀ w ∈ T,
      iteratedDerivWithin j φnew T w =
        iteratedDerivWithin j (fun w => (1-ε)*E.phi (b,V w)) T w ∧
      iteratedDerivWithin j (fun w => Real.log (Ωnew w)) T w =
        iteratedDerivWithin j
          (fun w => -ε*q*(2-ε)*Real.log |b|+Real.log (E.OmegaSq (b,V w))) T w ∧
      iteratedDerivWithin j rnew T w =
        iteratedDerivWithin j (fun w => E.radius (b,V w)) T w) := by
  dsimp only
  let S := Icc VC V₀
  let γ := fun v => E.OmegaSq (b,v)/derivWithin (fun v => E.radius (b,v)) S v
  let F := fun v => ∫ t in (0 : ℝ)..v, (2*|b|^q/γ t)^(ε*(2-ε))
  let T := Icc (F VC) (F V₀)
  let V := Function.invFunOn F S
  let Ωnew := fun w => E.OmegaEpsSq (b,V w)*derivWithin V T w
  obtain ⟨hγ₀,hγpos₀,hden⟩ := sourceMetricGamma_regular E
  have hγeq : EqOn γ (fun v => E.OmegaSq (b,v)/partialV E.domain E.radius (b,v)) S := by
    intro v hv
    dsimp [γ]
    rw [hden v hv]
  have hγ : ContDiffOn ℝ 3 γ S := hγ₀.congr (fun v hv => hγeq hv)
  have hγpos : ∀ v ∈ S, 0 < γ v := fun v hv => by rw [hγeq hv]; exact hγpos₀ v hv
  have hbase : 0 < 2*|b|^q := mul_pos (by norm_num) (Real.rpow_pos_of_pos (abs_pos.mpr D.ha.ne) _)
  obtain ⟨hz,hends,himage,hF,hmap,hleft,hright,hV,hdF,hdV⟩ :=
    P66ExtB.integralCoordinate_chart hVC hV₀
      ((contDiffOn_const.div hγ (fun v hv => (hγpos v hv).ne')).rpow_const_of_ne
        (fun v hv => (div_pos hbase (hγpos v hv)).ne'))
      (fun v hv => Real.rpow_pos_of_pos (div_pos hbase (hγpos v hv)) (ε*(2-ε)))
  change F 0 = 0 at hz
  change F VC < F V₀ at hends
  change F '' S = T at himage
  change ContDiffOn ℝ 4 F S at hF
  change MapsTo V T S at hmap
  change LeftInvOn V F S at hleft
  change RightInvOn V F T at hright
  change ContDiffOn ℝ 4 V T at hV
  change ∀ w ∈ T, derivWithin V T w = ((2*|b|^q/γ (V w))^(ε*(2-ε)))⁻¹ at hdV
  have hnorm : ∀ w ∈ T, Ωnew w = |b|^(-ε*q*(2-ε))*E.OmegaSq (b,V w) := by
    intro w hw
    dsimp [Ωnew]
    rw [hdV w hw]
    rw [← div_eq_mul_inv]
    rw [hγeq (hmap hw)]
    convert Rrx294.rrP_actualLapseNormalization (a := q) E (hmap hw)
      (abs_pos.mpr D.ha.ne) using 1
    congr 2
    ring
  have hlog : EqOn (fun w => Real.log (Ωnew w))
      (fun w => -ε*q*(2-ε)*Real.log |b|+Real.log (E.OmegaSq (b,V w))) T := by
    intro w hw
    change Real.log (Ωnew w) = _
    rw [hnorm w hw,Real.log_mul (Real.rpow_pos_of_pos (abs_pos.mpr D.ha.ne) _).ne'
      (E.solution.2.2.2.2.2.1 _ (E.cone _ (hmap hw))).ne',Real.log_rpow (abs_pos.mpr D.ha.ne)]
  have hΩ : ContDiffOn ℝ 3 (fun v => Real.log (E.OmegaSq (b,v))) S :=
    (E.solution.2.2.1.comp (contDiffOn_const.prodMk contDiffOn_id) E.cone).log
      (fun v hv => (E.solution.2.2.2.2.2.1 _ (E.cone v hv)).ne')
  have hφ : EqOn (fun w => E.phiEps (b,V w)) (fun w => (1-ε)*E.phi (b,V w)) T :=
    fun w hw => E.scalar_data _ (hmap hw)
  have hr : EqOn (fun w => E.radiusEps (b,V w)) (fun w => E.radius (b,V w)) T :=
    fun w hw => E.radius_data _ (hmap hw)
  refine ⟨hz,hends,himage,hF,hV,hmap,hleft,hright,?_,hnorm,?_,?_,?_,?_,?_⟩
  · intro v hv
    have heq := iteratedDerivWithin_congr
      (fun v hv => congrArg Real.log (hγeq hv)) hv (n := 1)
    simp only [iteratedDerivWithin_one] at heq
    rw [heq]
    exact RrChainC.renormalizedCoordinate_badRelation E hv
  · intro w hw
    have hd := ((hΩ.differentiableOn (by norm_num) _ (hmap hw)).hasDerivWithinAt.comp w
      ((hV.differentiableOn (by norm_num) w hw).hasDerivWithinAt) hmap).const_add
        (-ε*q*(2-ε)*Real.log |b|)
    have he := (hd.congr_of_mem hlog hw).derivWithin (uniqueDiffOn_Icc hends w hw)
    change derivWithin (fun w => Real.log (Ωnew w)) T w = _
    exact he.trans (mul_comm _ _)
  · exact (contDiffOn_const.add (hΩ.comp (hV.of_le (by norm_num)) hmap)).congr
      (fun w hw => hlog hw)
  · exact (contDiffOn_const.mul
      ((E.solution.2.2.2.2.1.comp (contDiffOn_const.prodMk contDiffOn_id) E.cone).comp
        (hV.of_le (by norm_num)) hmap)).congr (fun w hw => hφ hw)
  · exact ((E.solution.2.2.2.1.comp (contDiffOn_const.prodMk contDiffOn_id) E.cone).comp
      hV hmap).congr (fun w hw => hr hw)
  · intro j w hw
    exact ⟨iteratedDerivWithin_congr hφ hw,iteratedDerivWithin_congr hlog hw,
      iteratedDerivWithin_congr hr hw⟩

/-- P66-TRANS coordinate adapter (source L.2681-2695 and L.2779):
all four source clauses in exactly the image-set convention used by the
actual-data export. The new lapse is the transformed actual metric lapse.
This is an adapter for an existing source-data instance, not a producer
of that instance. -/
theorem sourceRenormalizedCoordinate_contract {b ε Λ vC VC V₀ q : ℝ}
    {D : NonCollapsingInteriorData b ε Λ}
    (E : NonCollapsingExteriorData D vC VC V₀) (hVC : VC ≤ 0) (hV₀ : 0 < V₀) :
    let S := Icc VC V₀
    let Ωbg := fun v => E.OmegaSq (b,v)
    let Ωold := fun v => E.OmegaEpsSq (b,v)
    let γ := fun v => Ωbg v/derivWithin (fun v => E.radius (b,v)) S v
    let F := fun v => ∫ t in (0 : ℝ)..v, (2*|b|^q/γ t)^(ε*(2-ε))
    let V := Function.invFunOn F S
    let T := F '' S
    let Ωnew := fun w => Ωold (V w)*derivWithin V T w
    (∀ v ∈ S,
      derivWithin (fun v => Real.log (Ωold v)) S v =
        derivWithin (fun v => Real.log (Ωbg v)) S v-
          ε*(2-ε)*derivWithin (fun v => Real.log (γ v)) S v) ∧
    (∀ v ∈ S, F v = ∫ t in (0 : ℝ)..v, (2*|b|^q/γ t)^(ε*(2-ε))) ∧
    (∀ w ∈ T, Ωnew w = |b|^(-ε*q*(2-ε))*Ωbg (V w)) ∧
    (∀ w ∈ T,
      derivWithin (fun w => Real.log (Ωnew w)) T w =
        derivWithin V T w*derivWithin (fun v => Real.log (Ωbg v)) S (V w)) := by
  dsimp only
  obtain ⟨_,_,hImage,_,_,_,_,_,hBad,hNorm,hLog,_⟩ :=
    sourceRenormalizedCoordinate_inverse (q := q) E hVC hV₀
  rw [hImage]
  exact ⟨hBad,fun _ _ => rfl,hNorm,hLog⟩

end CriticalCollapse.P66ExtB
