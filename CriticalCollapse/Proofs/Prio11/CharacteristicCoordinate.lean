module

public import CriticalCollapse.Proofs.Prio11.CharacteristicGamma
public import CriticalCollapse.Proofs.P66ExtB.PowerCoordinate

set_option autoImplicit false

@[expose] public section
namespace CriticalCollapse.Prio11
open Set

/-- Source L.2681-2695 and L.2779: the quotient-lapse identity on the
characteristic data gives the full integral coordinate and actual metric
normalization. No perturbed spacetime solution is used. The new lapse is
the old lapse times the inverse Jacobian. -/
theorem characteristicCoordinate_of_quotient_identity {u VC V₀ ε q : ℝ}
    (hu : u < 0) (hVC : VC ≤ 0) (hV₀ : 0 < V₀)
    {Ω Ωε r : ℝ → ℝ} (hΩ : ContDiffOn ℝ 3 Ω (Icc VC V₀))
    (hr : ContDiffOn ℝ 4 r (Icc VC V₀))
    (hΩpos : ∀ x ∈ Icc VC V₀, 0 < Ω x) (hΩεpos : ∀ x ∈ Icc VC V₀, 0 < Ωε x)
    (hrpos : ∀ x ∈ Icc VC V₀, 0 < derivWithin r (Icc VC V₀) x)
    (hGamma : ∀ x ∈ Icc VC V₀,
      Real.log (Ωε x/derivWithin r (Icc VC V₀) x) =
        (1-ε)^2*Real.log (Ω x/derivWithin r (Icc VC V₀) x)+ε*(2-ε)*Real.log 2) :
    let S := Icc VC V₀
    let γ := fun v => Ω v/derivWithin r S v
    let F := fun v => ∫ t in (0 : ℝ)..v, (2*|u|^q/γ t)^(ε*(2-ε))
    let T := Icc (F VC) (F V₀)
    let V := Function.invFunOn F S
    let Ωnew := fun w => Ωε (V w)*derivWithin V T w
    F 0 = 0 ∧ F VC < F V₀ ∧ F '' S = T ∧
    ContDiffOn ℝ 4 F S ∧ ContDiffOn ℝ 4 V T ∧
    MapsTo V T S ∧ LeftInvOn V F S ∧ RightInvOn V F T ∧
    (∀ v ∈ S, derivWithin (fun v => Real.log (Ωε v)) S v =
      derivWithin (fun v => Real.log (Ω v)) S v-
        ε*(2-ε)*derivWithin (fun v => Real.log (γ v)) S v) ∧
    (∀ w ∈ T, Ωnew w = |u|^(-ε*q*(2-ε))*Ω (V w)) ∧
    (∀ w ∈ T, derivWithin (fun w => Real.log (Ωnew w)) T w =
      derivWithin V T w*derivWithin (fun v => Real.log (Ω v)) S (V w)) ∧
    ContDiffOn ℝ 3 (fun w => Real.log (Ωnew w)) T ∧
    (∀ j : ℕ, ∀ w ∈ T, iteratedDerivWithin j (fun w => Real.log (Ωnew w)) T w =
      iteratedDerivWithin j
        (fun w => -ε*q*(2-ε)*Real.log |u|+Real.log (Ω (V w))) T w) := by
  dsimp only
  let S := Icc VC V₀
  let γ := fun v => Ω v/derivWithin r S v
  let F := fun v => ∫ t in (0 : ℝ)..v, (2*|u|^q/γ t)^(ε*(2-ε))
  let T := Icc (F VC) (F V₀)
  let V := Function.invFunOn F S
  let Ωnew := fun w => Ωε (V w)*derivWithin V T w
  have hends : VC < V₀ := hVC.trans_lt hV₀
  have hγ : ContDiffOn ℝ 3 γ S := hΩ.div
    (hr.derivWithin (uniqueDiffOn_Icc hends) (by norm_num)) (fun v hv => (hrpos v hv).ne')
  have hγpos : ∀ v ∈ S, 0 < γ v := fun v hv => div_pos (hΩpos v hv) (hrpos v hv)
  have hΩlog : ContDiffOn ℝ 3 (fun v => Real.log (Ω v)) S :=
    hΩ.log (fun v hv => (hΩpos v hv).ne')
  have hγlog : ContDiffOn ℝ 3 (fun v => Real.log (γ v)) S :=
    hγ.log (fun v hv => (hγpos v hv).ne')
  have hlogOld : ∀ v ∈ S, Real.log (Ωε v) =
      Real.log (Ω v)-ε*(2-ε)*Real.log (γ v)+ε*(2-ε)*Real.log 2 := by
    intro v hv
    have hh := hGamma v hv
    dsimp [γ]
    rw [Real.log_div (hΩεpos v hv).ne' (hrpos v hv).ne',
      Real.log_div (hΩpos v hv).ne' (hrpos v hv).ne'] at hh
    rw [Real.log_div (hΩpos v hv).ne' (hrpos v hv).ne']
    nlinarith [hh]
  have hbase : 0 < 2*|u|^q := mul_pos (by norm_num) (Real.rpow_pos_of_pos (abs_pos.mpr hu.ne) _)
  obtain ⟨hz,hend,himage,hF,hmap,hleft,hright,hV,_,hdV⟩ :=
    P66ExtB.integralCoordinate_chart hVC hV₀
      ((contDiffOn_const.div hγ (fun v hv => (hγpos v hv).ne')).rpow_const_of_ne
        (fun v hv => (div_pos hbase (hγpos v hv)).ne'))
      (fun v hv => Real.rpow_pos_of_pos (div_pos hbase (hγpos v hv)) (ε*(2-ε)))
  change F 0 = 0 at hz
  change F VC < F V₀ at hend
  change F '' S = T at himage
  change ContDiffOn ℝ 4 F S at hF
  change MapsTo V T S at hmap
  change LeftInvOn V F S at hleft
  change RightInvOn V F T at hright
  change ContDiffOn ℝ 4 V T at hV
  change ∀ w ∈ T, derivWithin V T w = ((2*|u|^q/γ (V w))^(ε*(2-ε)))⁻¹ at hdV
  have hnorm : ∀ w ∈ T, Ωnew w = |u|^(-ε*q*(2-ε))*Ω (V w) := by
    intro w hw
    have hv := hmap hw
    have harg : 0 < 2*|u|^q/γ (V w) := div_pos hbase (hγpos _ hv)
    have hpow := Real.rpow_pos_of_pos harg (ε*(2-ε))
    dsimp [Ωnew]
    rw [hdV w hw,← div_eq_mul_inv]
    apply Real.log_injOn_pos (div_pos (hΩεpos _ hv) hpow)
      (mul_pos (Real.rpow_pos_of_pos (abs_pos.mpr hu.ne) _) (hΩpos _ hv))
    rw [Real.log_div (hΩεpos _ hv).ne' hpow.ne',Real.log_rpow harg,
      Real.log_div hbase.ne' (hγpos _ hv).ne',
      Real.log_mul (by norm_num) (Real.rpow_pos_of_pos (abs_pos.mpr hu.ne) q).ne',
      Real.log_rpow (abs_pos.mpr hu.ne),
      Real.log_mul (Real.rpow_pos_of_pos (abs_pos.mpr hu.ne) _).ne' (hΩpos _ hv).ne',
      Real.log_rpow (abs_pos.mpr hu.ne),hlogOld _ hv]
    ring
  have hlog : EqOn (fun w => Real.log (Ωnew w))
      (fun w => -ε*q*(2-ε)*Real.log |u|+Real.log (Ω (V w))) T := by
    intro w hw
    change Real.log (Ωnew w) = _
    rw [hnorm w hw,Real.log_mul (Real.rpow_pos_of_pos (abs_pos.mpr hu.ne) _).ne'
      (hΩpos _ (hmap hw)).ne',Real.log_rpow (abs_pos.mpr hu.ne)]
  refine ⟨hz,hend,himage,hF,hV,hmap,hleft,hright,?_,hnorm,?_,?_,?_⟩
  · intro v hv
    have hd := (((hΩlog.differentiableOn (by norm_num) v hv).hasDerivWithinAt.sub
      ((hγlog.differentiableOn (by norm_num) v hv).hasDerivWithinAt.const_mul
        (ε*(2-ε)))).add_const (ε*(2-ε)*Real.log 2)).congr_of_mem hlogOld hv
    exact hd.derivWithin (uniqueDiffOn_Icc hends v hv)
  · intro w hw
    have hd := ((hΩlog.differentiableOn (by norm_num) _ (hmap hw)).hasDerivWithinAt.comp w
      ((hV.differentiableOn (by norm_num) w hw).hasDerivWithinAt) hmap).const_add
        (-ε*q*(2-ε)*Real.log |u|)
    exact ((hd.congr_of_mem hlog hw).derivWithin
      (uniqueDiffOn_Icc hend w hw)).trans (mul_comm _ _)
  · exact (contDiffOn_const.add (hΩlog.comp (hV.of_le (by norm_num)) hmap)).congr
      (fun w hw => hlog hw)
  · intro j w hw
    exact iteratedDerivWithin_congr hlog hw

/-- Source L.2311-2328, L.2681-2695 and L.2779: all four source
coordinate clauses, with the literal image domain, follow from the two
characteristic-data ODEs and their geometric overlap normalization.
The actual transformed lapse is computed before its normalization is proved.
This eliminates the perturbed-spacetime carrier from the coordinate bridge. -/
theorem characteristicCoordinate_of_twoChart_data {u VC V₀ vC ε J q : ℝ}
    (hu : u < 0) (hVC : VC ≤ 0) (hV₀ : 0 < V₀)
    (hvC : vC ∈ Ico u 0) (hJ : 0 < J)
    {rI φI ΩI ΩIε r φ Ω Ωε : ℝ → ℝ}
    (hrI : ContDiffOn ℝ 2 rI (Ico u 0))
    (hr : ContDiffOn ℝ 4 r (Icc VC V₀)) (hΩreg : ContDiffOn ℝ 3 Ω (Icc VC V₀))
    (hΩI : ∀ x ∈ Ico u 0, 0 < ΩI x) (hΩIε : ∀ x ∈ Ico u 0, 0 < ΩIε x)
    (hΩ : ∀ x ∈ Icc VC V₀, 0 < Ω x) (hΩε : ∀ x ∈ Icc VC V₀, 0 < Ωε x)
    (hrvI : ∀ x ∈ Ico u 0, 0 < derivWithin rI (Ico u 0) x)
    (hrv : ∀ x ∈ Icc VC V₀, 0 < derivWithin r (Icc VC V₀) x)
    (hODEI : ∀ x ∈ Ico u 0, HasDerivWithinAt (fun t => Real.log (ΩI t))
      (Eps290.interiorLapseCoefficient u 0 rI φI x) (Ico u 0) x)
    (hODEIε : ∀ x ∈ Ico u 0, HasDerivWithinAt (fun t => Real.log (ΩIε t))
      (Eps290.interiorLapseCoefficient u ε rI φI x) (Ico u 0) x)
    (hODE : ∀ x ∈ Icc VC V₀, HasDerivWithinAt (fun t => Real.log (Ω t))
      (Eps290.exteriorLapseCoefficient VC V₀ 0 r φ x) (Icc VC V₀) x)
    (hODEε : ∀ x ∈ Icc VC V₀, HasDerivWithinAt (fun t => Real.log (Ωε t))
      (Eps290.exteriorLapseCoefficient VC V₀ ε r φ x) (Icc VC V₀) x)
    (hbase : ΩI u = 1) (hbaseε : ΩIε u = 1)
    (hrbase : derivWithin rI (Ico u 0) u = 1/2)
    (hmatch : Ω VC = J*ΩI vC) (hmatchε : Ωε VC = J*ΩIε vC)
    (hrmatch : derivWithin r (Icc VC V₀) VC = J*derivWithin rI (Ico u 0) vC) :
    let S := Icc VC V₀
    let γ := fun v => Ω v/derivWithin r S v
    let F := fun v => ∫ t in (0 : ℝ)..v, (2*|u|^q/γ t)^(ε*(2-ε))
    let T := F '' S
    let V := Function.invFunOn F S
    let Ωnew := fun w => Ωε (V w)*derivWithin V T w
    (∀ v ∈ S, derivWithin (fun v => Real.log (Ωε v)) S v =
      derivWithin (fun v => Real.log (Ω v)) S v-
        ε*(2-ε)*derivWithin (fun v => Real.log (γ v)) S v) ∧
    (∀ v ∈ S, F v = ∫ t in (0 : ℝ)..v, (2*|u|^q/γ t)^(ε*(2-ε))) ∧
    (∀ w ∈ T, Ωnew w = |u|^(-ε*q*(2-ε))*Ω (V w)) ∧
    (∀ w ∈ T, derivWithin (fun w => Real.log (Ωnew w)) T w =
      derivWithin V T w*derivWithin (fun v => Real.log (Ω v)) S (V w)) ∧
    ContDiffOn ℝ 4 F S ∧ ContDiffOn ℝ 4 V T ∧
    ContDiffOn ℝ 3 (fun w => Real.log (Ωnew w)) T ∧
    (∀ j : ℕ, ∀ w ∈ T, iteratedDerivWithin j (fun w => Real.log (Ωnew w)) T w =
      iteratedDerivWithin j
        (fun w => -ε*q*(2-ε)*Real.log |u|+Real.log (Ω (V w))) T w) := by
  dsimp only
  have hGamma := twoChart_characteristic_lapse hu (hVC.trans_lt hV₀) hvC hJ hrI
    (hr.of_le (by norm_num)) hΩI hΩIε hΩ hΩε hrvI hrv
    hODEI hODEIε hODE hODEε hbase hbaseε hrbase hmatch hmatchε hrmatch
  obtain ⟨_,_,himage,hF,hV,_,_,_,hbad,hnorm,hlog,hreg,hjets⟩ :=
    characteristicCoordinate_of_quotient_identity (q := q) hu hVC hV₀
      hΩreg hr hΩ hΩε hrv (fun x hx => (hGamma x hx).1)
  rw [himage]
  exact ⟨hbad,fun _ _ => rfl,hnorm,hlog,hF,hV,hreg,hjets⟩

end CriticalCollapse.Prio11
