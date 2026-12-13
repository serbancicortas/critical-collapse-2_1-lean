module

public import CriticalCollapse.Proofs.Ria279.ClippedGammaIntegralSeven
public import CriticalCollapse.Proofs.Riabc272.GammaFlux

@[expose] public section
namespace CriticalCollapse.Ria279
open Set MeasureTheory DoubleNull GarfExact Ri211 Riabc272

/-- R63B-3-SRC-CLIPPED, RR-63B-STEPS L150: source substitution and
outgoing Schwarz bound for the absolute log-gamma derivative integral,
retaining the actual outgoing scalar flux and uniform numerical constant 32. -/
theorem r63b3srcClipped_gammaFlux7 {D : Set (ℝ × ℝ)} {Λ c u v d C : ℝ}
    (huv : u ≤ v) (hv : v < 0) (hd : 0 < d) (hC : 0 ≤ C) (hc : |c| ≤ 1)
    {Ω r φ : ℝ × ℝ → ℝ} (hs : IsDoubleNullSolution 2 Λ D Ω r φ)
    (hdata : HasCenterData D (phiCenterLog c) Ω r φ) (hD0 : D ⊆ D0)
    (hpv : ∀ p ∈ D, 1/4 ≤ partialV D r p)
    (hseg : ∀ t ∈ Icc u v, (u,t) ∈ D)
    (hru : ∀ t ∈ Icc u v, r (u,t) ≤ (3/4)*|u|)
    (hp : ∀ t ∈ Icc u v,
      |partialV D r (u,t)-1/2| ≤ C*r (u,t)^2*(|u|/|t|)^d)
    (hrr : ∀ t ∈ Icc u v,
      |r (u,t)-radius (u,t)| ≤ C*r (u,t)^3*(|u|/|t|)^d) :
    let E := ∫ t in u..v, (partialV D φ (u,t)-partialV D0 (phi c) (u,t))^2
    (∫ t in u..v, |partialV D (fun q => Real.log (Model2.renormLapse D Ω r q)-Real.log (gamma c q)) (u,t)|) ≤
      32*((C/d)*|u|^2*(|u|/|v|)^d+|u| *E+
        |u| *Real.sqrt ((Real.log (|u|/|v|)/|u|)*E)) := by
  intro E
  let b := fun t => partialV D φ (u,t)-partialV D0 (phi c) (u,t)
  let g := fun t => partialV D0 (phi c) (u,t)
  let A := fun t => radius (u,t)*(g t)^2*|partialV D r (u,t)-1/2|+
    (g t)^2*|r (u,t)-radius (u,t)|
  have hmap : ContinuousOn (fun t : ℝ => (u,t)) (Icc u v) := by fun_prop
  have hm : MapsTo (fun t : ℝ => (u,t)) (Icc u v) D := hseg
  have hrc : ContinuousOn (fun t => r (u,t)) (Icc u v) :=
    hs.2.2.2.1.continuousOn.comp hmap hm
  have hpc : ContinuousOn (fun t => partialV D r (u,t)) (Icc u v) :=
    (contDiffOn_partialV (n := 1) (hs.2.2.2.1.of_le (by norm_num)) hs.2.1).continuousOn.comp hmap hm
  have hfc : ContinuousOn (fun t => partialV D φ (u,t)) (Icc u v) :=
    (contDiffOn_partialV (n := 1) hs.2.2.2.2.1 hs.2.1).continuousOn.comp hmap hm
  have hgc : ContinuousOn g (Icc u v) :=
    (contDiffOn_partialV (n := 1) ((garfExact_smooth c).2.of_le (by norm_num))
      (garfExact_solution c 2 (by norm_num)).2.1).continuousOn.comp hmap
      (fun t ht => hD0 (hseg t ht))
  have hRc : ContinuousOn (fun t : ℝ => radius (u,t)) (Icc u v) := by unfold radius; fun_prop
  have hAc : ContinuousOn A (Icc u v) :=
    ((hRc.mul (hgc.pow 2)).mul (hpc.sub continuousOn_const).abs).add
      ((hgc.pow 2).mul (hrc.sub hRc).abs)
  have hbc : ContinuousOn b (Icc u v) := hfc.sub hgc
  have hgb : ∀ t ∈ Icc u v, (g t)^2 ≤ (|u| * |t|)⁻¹ :=
    fun t ht => improveA2_garfinkle_sq hc (hD0 (hseg t ht))
  have hAb : ∀ t ∈ Icc u v, A t ≤ 80*(C/80)*|u|^2*((|u|/|t|)^d/|t|) := by
    intro t ht
    have ht0 := ht.2.trans_lt hv
    have hu := huv.trans_lt hv
    have hRU : radius (u,t) ≤ |u|/2 := by
      dsimp [radius]
      rw [abs_of_neg hu]
      linarith only [ht0,hu]
    have hh := riaBc_gamma_radius_terms (garfExact_radius_sign (hD0 (hseg t ht))).1 hRU
      (hdata.1 _ (hseg t ht)).1 (hru t ht) (abs_pos.mpr ht0.ne) (abs_pos.mpr hu.ne)
      hC (Real.rpow_nonneg (by positivity) d) (hp t ht) (hrr t ht) (hgb t ht)
    dsimp [A]
    convert hh using 1; ring
  have hh := improveA2_null_integral huv hv hd (show 0 ≤ C/80 by positivity) hAc hbc hgc hAb hgb
  have heC : 80*(C/80)/d = C/d := by ring
  rw [heC] at hh
  have hbase := r63b3srcClipped_gammaIntegral7 huv hs hdata hD0 hpv hseg (fun t ht => by linarith [hru t ht,abs_nonneg u])
  exact hbase.trans (mul_le_mul_of_nonneg_left hh (by norm_num))


end CriticalCollapse.Ria279
