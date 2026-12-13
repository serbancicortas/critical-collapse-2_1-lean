module

public import CriticalCollapse.Proofs.Rii153.XiConstruction
public import CriticalCollapse.Proofs.Rii153.Estimate
public import CriticalCollapse.Proofs.Rii153.WeakSystem
public import CriticalCollapse.Proofs.Rii153.RiiGa

@[expose] public section

namespace CriticalCollapse.RiiGa164

open Set Rii153 RiiX2
open scoped ContDiff

/-- Graph node RII-GA (RII-MAIN-GAPS §3(i)–(iv), L.100–109;
arXiv v1 L.1395–1448), scope-corrected per: the closed gamma formula
is positive and smooth on the whole Region II chart for every initial
coordinate `a`; its normalized xi and logarithmic v derivative solve the
approximate system and C-data; every source solution in the source class is
this one; and the logarithmic derivative identity holds, all with no cutoff on
`a`. Only the leading-order estimate carries the pointwise cutoff `-U ≤ p.1`.
The cutoff and estimate constant are fixed by n,|Lambda| before either sign of
c, the initial u coordinate, or any point is chosen. -/
theorem riiGa (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0) :
    ∃ U > 0, ∃ C > 0, ∀ c : ℝ, c ^ 2 = (2 * (n : ℝ) - 1) / (2 * (n : ℝ)) →
    ∀ a : ℝ,
    let D := XiOde.regionII a (XiOde.paperCurve Λ c)
    (((∀ p ∈ D,
      (gammaA |Λ| (c ^ 2) p)⁻¹ = |p.1| ^ (-(c ^ 2)) *
        Real.exp (-(|p.1| ^ (2 - regionAlpha (c ^ 2)) / (2 - regionAlpha (c ^ 2)))) *
          sourceG |Λ| (c ^ 2) (fun _ => 0) p.2 p.1 ∧
      0 < gammaA |Λ| (c ^ 2) p) ∧
      ContDiffOn ℝ ∞ (gammaA |Λ| (c ^ 2)) D) ∧
    (∀ p ∈ D, -U ≤ p.1 →
      ∃ e : ℝ, |e| ≤ C * |p.1| ^ (2 - regionAlpha (c ^ 2)) ∧
        gammaA |Λ| (c ^ 2) p =
          ((4 : ℝ) ^ (2 * c ^ 2 - 1 / 2) * |p.2| ^ (c ^ 2) * |p.1| ^ (-(c ^ 2)) +
            |Λ| / (4 * (c ^ 2 + 2)) * |p.1| ^ 2)⁻¹ * (1 + e))) ∧
    (ContDiffOn ℝ ∞ (xiA |Λ| (c ^ 2)) D ∧ ContDiffOn ℝ 1 (thetaA a Λ c) D ∧
      (∀ t ∈ Ico a 0,
        xiA |Λ| (c ^ 2) (t,XiOde.paperCurve Λ c t) = 1 ∧
        thetaA a Λ c (t,XiOde.paperCurve Λ c t) = (c ^ 2 + regionAlpha (c ^ 2)) /
          (|t| * derivWithin (XiOde.paperCurve Λ c) (Iio 0) t)) ∧
      (∀ p ∈ D,
        partialV D (fun p => Real.log (xiA |Λ| (c ^ 2) p)) p = thetaA a Λ c p ∧
        partialU D (thetaA a Λ c) p = -(Λ / 2) * (-p.1 / 2) * gammaA |Λ| (c ^ 2) p * thetaA a Λ c p ∧
        partialU D (thetaA a Λ c) p = Λ / 4 * p.1 * curveGamma |Λ| (regionAlpha (c ^ 2)) p.1 *
          partialV D (xiA |Λ| (c ^ 2)) p ∧
        partialU D (xiA |Λ| (c ^ 2)) p = |p.1|⁻¹ * xiA |Λ| (c ^ 2) p *
          ((xiA |Λ| (c ^ 2) p - 1) * |p.1| ^ (2 - regionAlpha (c ^ 2)) -
            c ^ 2 - regionAlpha (c ^ 2)))) ∧
    (∀ S : WeakApproximateSystem a Λ c,
      ∀ p ∈ D, S.xi p * curveGamma |Λ| (regionAlpha (c ^ 2)) p.1 = gammaA |Λ| (c ^ 2) p ∧
        S.T p = thetaA a Λ c p) ∧
    (∀ p ∈ D, HasDerivAt (fun t => Real.log (sourceG |Λ| (c ^ 2) (fun _ => 0) p.2 t))
      (Λ / 4 * gammaA |Λ| (c ^ 2) p * |p.1|) p.1) := by
  obtain ⟨U,hU,C,hC,hest⟩ := approxGammaAEstimate n hn |Λ| (abs_pos.mpr hΛ.ne)
  refine ⟨U,hU,C,hC,fun c hcn a => ?_⟩
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hc : 0 < c ^ 2 := by rw [hcn]; exact div_pos (by linarith) (by linarith)
  have hc1 : c ^ 2 < 1 := by rw [hcn]; exact (div_lt_one (by linarith)).2 (by linarith)
  let D := XiOde.regionII a (XiOde.paperCurve Λ c)
  have hL : 0 < |Λ| := abs_pos.mpr hΛ.ne
  have hsub : D ⊆ {p : ℝ × ℝ | p.1 < 0 ∧ p.2 < 0 ∧ p.1 ≤ curveU |Λ| (c ^ 2) p.2} :=
    fun p hp => ⟨hp.1.2,hp.2.2,(paperCurve_le_iff hΛ hp.1.2 hp.2.2).1 hp.2.1⟩
  refine ⟨⟨⟨?_,(riiGa_smooth hL hc hc1).mono hsub⟩,?_⟩,
    ⟨(xiA_regular hΛ hc hc1).1,thetaA_regular hΛ hc hc1,?_,?_⟩,?_,?_⟩
  · intro p hp
    exact ⟨riiGa_factor |Λ| (c ^ 2) p.1 p.2,riiGa_pos hL hc hp.2.2 (hsub hp).2.2⟩
  · intro p hp hU'
    exact hest c hcn p.1 p.2 hU' hp.2.2 (hsub hp).2.2
  · intro t ht
    exact ⟨xiA_onPaperCurve hΛ hc ht.2,thetaA_onCurve hΛ hc hc1 ht⟩
  · intro p hp
    obtain ⟨h1,h2⟩ := thetaA_transport_forms hΛ hc hc1 p hp
    exact ⟨rfl,h1,h2,xiA_sourceOde hΛ hc hc1 p hp⟩
  · intro S p hp
    refine ⟨riiGa_weakUniqueness hΛ hc hc1 S p hp,?_⟩
    exact riiGa_weakThetaUniqueness hΛ hc hc1 S p hp
  · intro p hp
    exact approxGammaA_logDerivative hΛ hc hc1 hp.2.2 (hsub hp).2.2

end CriticalCollapse.RiiGa164
