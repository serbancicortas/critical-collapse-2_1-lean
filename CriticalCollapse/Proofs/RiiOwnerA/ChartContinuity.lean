module

public import CriticalCollapse.Proofs.Riia291.SourceInputs
public import CriticalCollapse.Proofs.Rii283.DifferenceRegularity
public import CriticalCollapse.Proofs.RiiOwnerA.ChartWaveSource

@[expose] public section

namespace CriticalCollapse.RiiOwnerA

open Set DoubleNull

/-- Graph nodes P:main-proposition-region-ii#improve-A1-dV-energy and
#improve-A2-du-energy (arXiv v1 L.1543–1550): continuity of the five literal
source coefficients on an actual chart, with all derivatives within their
respective solution and approximate-field carriers. -/
theorem actual_chart_coefficients_continuous {n : ℕ} {c Λ uIn : ℝ}
    (hc : c ≠ 0) (hΛ : Λ < 0)
    {P S : Set (ℝ × ℝ)} {Ω2 r φ φa : ℝ × ℝ → ℝ}
    (hSol : IsDoubleNullSolution 2 Λ S Ω2 r φ)
    (hmapS : MapsTo (Eiib299.chartW n) P S)
    (hmapR : MapsTo (Eiib299.chartW n) P (regionII c Λ uIn))
    (hφa : ContDiffOn ℝ 2 φa (regionII c Λ uIn))
    (hr : ∀ q ∈ P, r (Eiib299.chartW n q) ≠ 0) :
    let R := regionII c Λ uIn
    let w := Eiib299.chartW n
    let weight : ℝ × ℝ → ℝ := fun q => |q.2| ^ (2 * n - 1)
    let Fa : ℝ × ℝ → ℝ := fun q =>
      2 * partialU R (partialV R φa) q + (-q.1 / 2)⁻¹ * (-(1 / 2)) * partialV R φa q +
        (-q.1 / 2)⁻¹ * dvRA c Λ q * partialU R φa q
    ContinuousOn (fun q => weight q * Fa (w q)) P ∧
    ContinuousOn (fun q => (r (w q))⁻¹ * partialU S r (w q) -
      (-(w q).1 / 2)⁻¹ * (-(1 / 2))) P ∧
    ContinuousOn (fun q => weight q * ((r (w q))⁻¹ * partialV S r (w q) -
      (-(w q).1 / 2)⁻¹ * dvRA c Λ (w q))) P ∧
    ContinuousOn (fun q => 2 * (n : ℝ) * weight q * partialV R φa (w q)) P ∧
    ContinuousOn (fun q => partialU R φa (w q)) P := by
  intro R w weight Fa
  have hR : UniqueDiffOn ℝ R := Phias301.regionII_uniqueDiffOn hc hΛ
  have hUa := (contDiffOn_partialU (n := 1) hφa hR).continuousOn
  have hVa := (contDiffOn_partialV (n := 1) hφa hR).continuousOn
  have hUVa := (contDiffOn_partialU (n := 0)
    (contDiffOn_partialV (n := 1) hφa hR) hR).continuousOn
  have hInv : ContinuousOn (fun q : ℝ × ℝ => (-q.1 / 2)⁻¹) R := by
    apply (continuousOn_fst.neg.div_const 2).inv₀
    intro q hq
    exact div_ne_zero (neg_ne_zero.mpr hq.2.1.ne) (by norm_num)
  have hDa : ContinuousOn (dvRA c Λ) R := Rii283.dvRA_contDiffOn.continuousOn
  have hFa : ContinuousOn Fa R :=
    ((continuousOn_const.mul hUVa).add ((hInv.mul continuousOn_const).mul hVa)).add
      ((hInv.mul hDa).mul hUa)
  have hw : Continuous w := by unfold w Eiib299.chartW; fun_prop
  have hW : Continuous weight := by unfold weight; fun_prop
  have hrc : ContinuousOn (fun q => r (w q)) P := hSol.2.2.2.1.continuousOn.comp hw.continuousOn hmapS
  have hrU := ((contDiffOn_partialU (n := 2) hSol.2.2.2.1 hSol.2.1).continuousOn).comp hw.continuousOn hmapS
  have hrV := ((contDiffOn_partialV (n := 2) hSol.2.2.2.1 hSol.2.1).continuousOn).comp hw.continuousOn hmapS
  have hI := hInv.comp hw.continuousOn hmapR
  have hD := hDa.comp hw.continuousOn hmapR
  exact ⟨hW.continuousOn.mul (hFa.comp hw.continuousOn hmapR),
    ((hrc.inv₀ hr).mul hrU).sub (hI.mul continuousOn_const),
    hW.continuousOn.mul (((hrc.inv₀ hr).mul hrV).sub (hI.mul hD)),
    (continuousOn_const.mul hW.continuousOn).mul (hVa.comp hw.continuousOn hmapR),
    hUa.comp hw.continuousOn hmapR⟩

end CriticalCollapse.RiiOwnerA
