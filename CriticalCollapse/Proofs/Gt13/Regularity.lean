module

public import CriticalCollapse.Proofs.DoubleNull.GT02

/-!
# Minimal flat-wave carrier for GT-13(c)

: r=(v-u)/2, C1 up to the centre and C2 off
it. We retain precisely the interior C2 regularity needed by the energy proof.
All null derivatives are the within-domain partials.
-/

@[expose] public section

namespace CriticalCollapse.Gt13

open Set Filter Topology
open CriticalCollapse.DoubleNull

/--: the open interior of the finite flat
characteristic triangle, excluding its cone, centre, and outer edge. -/
def flatInterior (ℓ : ℝ) : Set (ℝ × ℝ) :=
  {p | 0 < p.1 ∧ p.1 < p.2 ∧ p.2 < ℓ}

/--: the prescribed flat radius. -/
noncomputable def flatRadius (p : ℝ × ℝ) : ℝ := (p.2 - p.1) / 2

/--: a minimal regular flat scalar on the
model triangle. C1 is classical within the closed triangle. C2 and the wave
equation are retained on its open interior; the source's C2 off-centre
assumption also supplies these restrictions. No centre parity is assumed. -/
structure RegularFlatSolution (ℓ : ℝ) (φ : ℝ × ℝ → ℝ) : Prop where
  regular : ContDiffOn ℝ 1 φ (domainOfDependence (ℓ / 2))
  interiorRegular : ContDiffOn ℝ 2 φ (flatInterior ℓ)
  wave : ∀ p ∈ flatInterior ℓ, degWaveOp (flatInterior ℓ) flatRadius φ p = 0

/-- GT-13(c): the strict flat triangle
is open and lies in the closed model triangle. -/
theorem gt13_interior_geometry (ℓ : ℝ) : IsOpen (flatInterior ℓ) ∧
    flatInterior ℓ ⊆ domainOfDependence (ℓ / 2) := by
  refine ⟨(isOpen_lt continuous_const continuous_fst).inter
    ((isOpen_lt continuous_fst continuous_snd).inter
      (isOpen_lt continuous_snd continuous_const)), ?_⟩
  intro p hp
  exact ⟨hp.1.le, hp.2.1.le, by linarith [hp.2.2]⟩

/-- GT-13(c): the closed
model triangle has unique within-domain derivatives for positive length. -/
theorem gt13_uniqueDiff {ℓ : ℝ} (hℓ : 0 < ℓ) :
    UniqueDiffOn ℝ (domainOfDependence (ℓ / 2)) := by
  have hc : Convex ℝ (domainOfDependence (ℓ / 2)) := by
    intro x hx y hy a b ha hb hab
    simp only [domainOfDependence, mem_ofPred_eq, Prod.fst_add, Prod.snd_add,
      Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at hx hy ⊢
    exact ⟨by nlinarith, by nlinarith, by nlinarith⟩
  apply uniqueDiffOn_convex hc
  refine ⟨(ℓ / 3, 2 * ℓ / 3), interior_maximal
    (gt13_interior_geometry ℓ).2 (gt13_interior_geometry ℓ).1 ?_⟩
  exact ⟨by dsimp; linarith, by dsimp; linarith, by dsimp; linarith⟩

/-- GT-13(c): on the strict triangle,
the partials within the closed triangle and within its interior coincide. -/
theorem gt13_partials_interior {ℓ : ℝ} (φ : ℝ × ℝ → ℝ) {p : ℝ × ℝ}
    (hp : p ∈ flatInterior ℓ) :
    partialU (domainOfDependence (ℓ / 2)) φ p = partialU (flatInterior ℓ) φ p ∧
    partialV (domainOfDependence (ℓ / 2)) φ p = partialV (flatInterior ℓ) φ p := by
  have ho := (gt13_interior_geometry ℓ).1.mem_nhds hp
  have hd := mem_of_superset ho (gt13_interior_geometry ℓ).2
  simp only [partialU, partialV, fderivWithin_of_mem_nhds ho, fderivWithin_of_mem_nhds hd,
    and_self]

/-- GT-13(c): the prescribed
flat radius has constant null derivatives -1/2 and 1/2. -/
theorem gt13_radius_partials {D : Set (ℝ × ℝ)} {p : ℝ × ℝ}
    (hp : UniqueDiffWithinAt ℝ D p) :
    partialU D flatRadius p = -(1 / 2 : ℝ) ∧
    partialV D flatRadius p = (1 / 2 : ℝ) := by
  have hd : HasFDerivAt flatRadius
      ((2 : ℝ)⁻¹ • (ContinuousLinearMap.snd ℝ ℝ ℝ - ContinuousLinearMap.fst ℝ ℝ ℝ)) p := by
    have hfst : HasFDerivAt (fun q : ℝ × ℝ => q.1)
        (ContinuousLinearMap.fst ℝ ℝ ℝ) p := hasFDerivAt_fst
    have hsnd : HasFDerivAt (fun q : ℝ × ℝ => q.2)
        (ContinuousLinearMap.snd ℝ ℝ ℝ) p := hasFDerivAt_snd
    convert (hsnd.sub hfst).const_smul ((2 : ℝ)⁻¹) using 1
    ext q
    simp [flatRadius, smul_eq_mul, div_eq_mul_inv, mul_comm]
  constructor
  · rw [partialU_eq_of_hasFDerivWithinAt hd.hasFDerivWithinAt hp]
    norm_num
  · rw [partialV_eq_of_hasFDerivWithinAt hd.hasFDerivWithinAt hp]
    norm_num

/-- and GT-02(b): the u-direction flux r(phi_v)^2,
with boundary derivatives taken within the closed triangle. -/
noncomputable def fluxU (ℓ : ℝ) (φ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  flatRadius p * partialV (domainOfDependence (ℓ / 2)) φ p ^ 2

/-- and GT-02(b): the v-direction flux r(phi_u)^2,
with boundary derivatives taken within the closed triangle. -/
noncomputable def fluxV (ℓ : ℝ) (φ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  flatRadius p * partialU (domainOfDependence (ℓ / 2)) φ p ^ 2

/-- GT-13(c): the two weighted
energy fluxes extend continuously to every edge, using only C1 there. -/
theorem gt13_flux_continuous {ℓ : ℝ} (hℓ : 0 < ℓ) {φ : ℝ × ℝ → ℝ}
    (hφ : RegularFlatSolution ℓ φ) :
    ContinuousOn (fluxU ℓ φ) (domainOfDependence (ℓ / 2)) ∧
    ContinuousOn (fluxV ℓ φ) (domainOfDependence (ℓ / 2)) := by
  have hu := (contDiffOn_partialU (n := 0) hφ.regular (gt13_uniqueDiff hℓ)).continuousOn
  have hv := (contDiffOn_partialV (n := 0) hφ.regular (gt13_uniqueDiff hℓ)).continuousOn
  have hr : Continuous flatRadius := by unfold flatRadius; fun_prop
  exact ⟨hr.continuousOn.mul (hv.pow 2), hr.continuousOn.mul (hu.pow 2)⟩

/-- GT-13(c): off the triangle's
edges the fluxes are C1, and their divergence vanishes by GT-02(b). -/
theorem gt13_flux_divergence {ℓ : ℝ} {φ : ℝ × ℝ → ℝ}
    (hφ : RegularFlatSolution ℓ φ) {p : ℝ × ℝ} (hp : p ∈ flatInterior ℓ) :
    DifferentiableAt ℝ (fluxU ℓ φ) p ∧ DifferentiableAt ℝ (fluxV ℓ φ) p ∧
    fderiv ℝ (fluxU ℓ φ) p (1, 0) + fderiv ℝ (fluxV ℓ φ) p (0, 1) = 0 := by
  let O := flatInterior ℓ
  have hopen := (gt13_interior_geometry ℓ).1
  have hO : UniqueDiffOn ℝ O := hopen.uniqueDiffOn
  have hr : ContDiff ℝ 2 flatRadius := by unfold flatRadius; fun_prop
  have hu := contDiffOn_partialU (n := 1) hφ.interiorRegular hO
  have hv := contDiffOn_partialV (n := 1) hφ.interiorRegular hO
  have heU : EqOn (fluxU ℓ φ) (fun q => flatRadius q * partialV O φ q ^ 2) O := by
    intro q hq
    unfold fluxU
    rw [(gt13_partials_interior φ hq).2]
  have heV : EqOn (fluxV ℓ φ) (fun q => flatRadius q * partialU O φ q ^ 2) O := by
    intro q hq
    unfold fluxV
    rw [(gt13_partials_interior φ hq).1]
  have hPU : ContDiffOn ℝ 1 (fluxU ℓ φ) O :=
    (hr.contDiffOn.of_le (by norm_num) |>.mul (hv.pow 2)).congr (fun q hq => heU hq)
  have hPV : ContDiffOn ℝ 1 (fluxV ℓ φ) O :=
    (hr.contDiffOn.of_le (by norm_num) |>.mul (hu.pow 2)).congr (fun q hq => heV hq)
  have hn : O ∈ 𝓝 p := hopen.mem_nhds hp
  refine ⟨(hPU.differentiableOn (by norm_num) p hp).differentiableAt hn,
    (hPV.differentiableOn (by norm_num) p hp).differentiableAt hn, ?_⟩
  simp only [← fderivWithin_univ]
  change partialU Set.univ (fluxU ℓ φ) p + partialV Set.univ (fluxV ℓ φ) p = 0
  have hUp : partialU Set.univ (fluxU ℓ φ) p = partialU O (fluxU ℓ φ) p := by
    simp only [partialU, fderivWithin_univ, fderivWithin_of_mem_nhds hn]
  have hVp : partialV Set.univ (fluxV ℓ φ) p = partialV O (fluxV ℓ φ) p := by
    simp only [partialV, fderivWithin_univ, fderivWithin_of_mem_nhds hn]
  rw [hUp, hVp, partialU_congr heU hp, partialV_congr heV hp,
    nullEnergy_u hO hp hr.contDiffOn hφ.interiorRegular,
    nullEnergy_v hO hp (by simpa [O, hopen.interior_eq] using subset_closure hp)
      hr.contDiffOn hφ.interiorRegular, hφ.wave p hp,
    (gt13_radius_partials (hO p hp)).1, (gt13_radius_partials (hO p hp)).2]
  ring

/-- GT-13(c): differentiation of
an ingoing trace uses the within-triangle u derivative, also at edges. -/
theorem gt13_ingoingTrace_derivative {ℓ V : ℝ} (hV : V ∈ Icc 0 ℓ)
    {φ : ℝ × ℝ → ℝ} (hφ : ContDiffOn ℝ 1 φ (domainOfDependence (ℓ / 2)))
    {u : ℝ} (hu : u ∈ Icc 0 V) :
    HasDerivWithinAt (fun x => φ (x, V))
      (partialU (domainOfDependence (ℓ / 2)) φ (u, V)) (Icc 0 V) u := by
  have hm : MapsTo (fun x : ℝ => (x, V)) (Icc 0 V) (domainOfDependence (ℓ / 2)) := by
    intro x hx
    exact ⟨hx.1, hx.2, by linarith [hV.2]⟩
  have hd := (hφ.differentiableOn (by norm_num) _ (hm hu)).hasFDerivWithinAt
  have hline : HasDerivWithinAt (fun x : ℝ => (x, V)) (1, 0) (Icc 0 V) u :=
    (hasDerivWithinAt_id u (Icc 0 V)).prodMk (hasDerivWithinAt_const u (Icc 0 V) V)
  exact hd.comp_hasDerivWithinAt u hline hm

/-- GT-13(c): zero cone values
force the tangential null derivative to vanish on the cone, including endpoints. -/
theorem gt13_zeroCone_derivative {ℓ : ℝ} (hℓ : 0 < ℓ) {φ : ℝ × ℝ → ℝ}
    (hφ : ContDiffOn ℝ 1 φ (domainOfDependence (ℓ / 2)))
    (hc : ∀ v ∈ Icc 0 ℓ, φ (0, v) = 0) {v : ℝ} (hv : v ∈ Icc 0 ℓ) :
    partialV (domainOfDependence (ℓ / 2)) φ (0, v) = 0 := by
  have hm : MapsTo (fun x : ℝ => ((0 : ℝ), x)) (Icc 0 ℓ) (domainOfDependence (ℓ / 2)) := by
    intro x hx
    exact ⟨le_rfl, hx.1, by linarith [hx.2]⟩
  have hd := (hφ.differentiableOn (by norm_num) _ (hm hv)).hasFDerivWithinAt
  have hline : HasDerivWithinAt (fun x : ℝ => ((0 : ℝ), x)) (0, 1) (Icc 0 ℓ) v :=
    (hasDerivWithinAt_const v (Icc 0 ℓ) (0 : ℝ)).prodMk (hasDerivWithinAt_id v (Icc 0 ℓ))
  have ht : HasDerivWithinAt (fun x => φ (0, x))
      (partialV (domainOfDependence (ℓ / 2)) φ (0, v)) (Icc 0 ℓ) v :=
    hd.comp_hasDerivWithinAt v hline hm
  have hz : HasDerivWithinAt (fun _ : ℝ => (0 : ℝ))
      (partialV (domainOfDependence (ℓ / 2)) φ (0, v)) (Icc 0 ℓ) v :=
    ht.congr_of_mem (fun x hx => (hc x hx).symm) hv
  simpa using (hz.derivWithin (uniqueDiffOn_Icc hℓ v hv)).symm

/-- GT-13(c): subtracting
regular flat solutions gives a regular flat solution. -/
theorem gt13_regular_sub {ℓ : ℝ} {φ ψ : ℝ × ℝ → ℝ}
    (hφ : RegularFlatSolution ℓ φ) (hψ : RegularFlatSolution ℓ ψ) :
    RegularFlatSolution ℓ (fun p => φ p - ψ p) := by
  refine ⟨hφ.regular.sub hψ.regular, hφ.interiorRegular.sub hψ.interiorRegular, ?_⟩
  intro p hp
  let O := flatInterior ℓ
  have hO : UniqueDiffOn ℝ O := (gt13_interior_geometry ℓ).1.uniqueDiffOn
  have hφd := hφ.interiorRegular.differentiableOn (by norm_num) p hp
  have hψd := hψ.interiorRegular.differentiableOn (by norm_num) p hp
  have hφv := differentiableWithinAt_partialV hφ.interiorRegular hO hp
  have hψv := differentiableWithinAt_partialV hψ.interiorRegular hO hp
  have hv : EqOn (partialV O (fun p => φ p - ψ p))
      (fun p => partialV O φ p - partialV O ψ p) O := by
    intro q hq
    exact partialV_sub (hO q hq)
      (hφ.interiorRegular.differentiableOn (by norm_num) q hq)
      (hψ.interiorRegular.differentiableOn (by norm_num) q hq)
  change degWaveOp O flatRadius (fun p => φ p - ψ p) p = 0
  unfold degWaveOp
  rw [partialU_congr hv hp, partialU_sub (hO p hp) hφv hψv,
    partialV_sub (hO p hp) hφd hψd, partialU_sub (hO p hp) hφd hψd]
  have heφ := hφ.wave p hp
  have heψ := hψ.wave p hp
  unfold degWaveOp at heφ heψ
  linear_combination heφ - heψ

end CriticalCollapse.Gt13
