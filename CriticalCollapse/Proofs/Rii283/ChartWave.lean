module

public import CriticalCollapse.Proofs.Eiib299.Main
public import CriticalCollapse.Proofs.Rii153.EnergyRegion
public import CriticalCollapse.Section4.KappaLN

@[expose] public section

namespace CriticalCollapse.Rii283

open Set DoubleNull

/-- Graph node P:main-proposition-region-ii#difference-equation-psi
(arXiv v1 L.1301, L.1488): the frozen full Region II chart has unique within-domain
derivatives, including its matching-curve and initial-cone boundaries. -/
lemma regionIIV_uniqueDiffOn {n : ℕ} (hn : 4 ≤ n) {c Λ uIn : ℝ}
    (hc : c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n)) (hΛ : Λ < 0) :
    UniqueDiffOn ℝ (regionIIV n c Λ uIn) := by
  have hn1 : 1 ≤ n := by omega
  have hc0 : 0 < c ^ 2 := by
    have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
    rw [hc]
    exact div_pos (by linarith) (by positivity)
  have hvc : Rii153.sourceVC n c Λ = fun u => coordV n (vCurve c Λ u) := by
    funext u
    simp only [Rii153.sourceVC, coordV, Riid288.vCurve_eq hc0,
      RiiX2.curveK, Riid288.curveK, zC, neg_mul]
  have he : regionIIV n c Λ uIn = Rii153.sourceRegionIIV n c Λ uIn := by
    ext q
    rw [SmallB151.regionIIV_iff hn1]
    simp only [Rii153.sourceRegionIIV, XiOde.regionII, mem_ofPred_eq, mem_Ico, hvc]
    tauto
  rw [he]
  exact (Rii153.sourceRegionIIV_calculus hn hc hΛ).1

/-- Graph node P:main-proposition-region-ii#difference-equation-psi
(arXiv v1 L.1547–1550): the source outgoing model coefficient transforms exactly to
`2n |u|⁻¹ |V|^(2n−1) + κ |u|^(c²+1)`. -/
lemma differenceEquationPsi_chart_coefficient {n : ℕ} (hn : 4 ≤ n) {c Λ u V : ℝ}
    (hc : c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n)) (hu : u < 0) (hV : V < 0) :
    (2 * (n : ℝ) * |V| ^ (2 * n - 1)) * (-u / 2)⁻¹ *
        dvRA c Λ (u, -|V| ^ (2 * n)) =
      2 * (n : ℝ) * |u|⁻¹ * |V| ^ (2 * n - 1) +
        kappaLN n c Λ * |u| ^ (c ^ 2 + 1) := by
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (n : ℝ) ≠ 0 := by linarith
  have hu0 : 0 < |u| := abs_pos.mpr hu.ne
  have hV0 : 0 < |V| := abs_pos.mpr hV.ne
  have hnc : 2 * (n : ℝ) * c ^ 2 = 2 * (n : ℝ) - 1 := by rw [hc]; field_simp
  have hk : ((2 * n - 1 : ℕ) : ℝ) = 2 * (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ 2 * n)]
    push_cast
    rfl
  have hpowV : |- |V| ^ (2 * n)| ^ (-c ^ 2) = (|V| ^ (2 * n - 1))⁻¹ := by
    rw [abs_neg, abs_of_pos (pow_pos hV0 _), ← Real.rpow_natCast,
      ← Real.rpow_mul hV0.le]
    have he : (2 * n : ℝ) * (-c ^ 2) = -((2 * n - 1 : ℕ) : ℝ) := by
      rw [hk]
      linarith only [hnc]
    push_cast
    rw [he, Real.rpow_neg hV0.le, Real.rpow_natCast]
  have hpU : |u| ^ (c ^ 2 + 2) = |u| ^ (c ^ 2 + 1) * |u| := by
    rw [show c ^ 2 + 2 = (c ^ 2 + 1) + 1 by ring, Real.rpow_add hu0, Real.rpow_one]
  have hfour : (4 : ℝ) ^ (-2 * c ^ 2 - 1 / 2) = (4 : ℝ) ^ (-2 * c ^ 2) / 2 := by
    rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 4), ← Real.sqrt_eq_rpow]
    norm_num
  have hru : (-u / 2)⁻¹ = 2 * |u|⁻¹ := by rw [abs_of_neg hu]; field_simp
  simp only [dvRA, hpowV, hfour, hru, hpU, kappaLN]
  field_simp [(pow_pos hV0 (2 * n - 1)).ne', hu0.ne']

/-- Graph node P:main-proposition-region-ii#difference-equation-psi
(arXiv v1 L.1547): the mixed derivative of a scalar under the source coordinate change.
The two source derivative regularity premises are sufficient; no global C² premise
is imposed on the approximate scalar. -/
lemma mixed_pullback_chart {n : ℕ} {D P : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ}
    (hP : UniqueDiffOn ℝ P) (hneg : ∀ q ∈ P, q.2 < 0)
    (hmap : MapsTo (Eiib299.chartW n) P D)
    (hf : DifferentiableOn ℝ f D) (hfv : DifferentiableOn ℝ (partialV D f) D)
    {q : ℝ × ℝ} (hq : q ∈ P) :
    partialU P (partialV P (fun x => f (Eiib299.chartW n x))) q =
      (2 * (n : ℝ) * |q.2| ^ (2 * n - 1)) *
        partialU D (partialV D f) (Eiib299.chartW n q) := by
  let J : ℝ → ℝ := fun V => 2 * (n : ℝ) * |V| ^ (2 * n - 1)
  have hfirst : EqOn (partialV P (fun x => f (Eiib299.chartW n x)))
      (fun x => J x.2 * partialV D f (Eiib299.chartW n x)) P := by
    intro x hx
    have h := (hf _ (hmap hx)).hasFDerivWithinAt.comp x
      (Eiib299.chartW_hasFDerivAt (hneg x hx)).hasFDerivWithinAt hmap
    have he := partialV_eq_of_hasFDerivWithinAt h (hP x hx)
    have hlin : (0, J x.2) = J x.2 • ((0, 1) : ℝ × ℝ) := by simp
    have he' : partialV P (fun x => f (Eiib299.chartW n x)) x =
        fderivWithin ℝ f D (Eiib299.chartW n x) (0, J x.2) := by
      simpa [Function.comp_def, J, ContinuousLinearMap.comp_apply, Eiib299.chartW,
        ContinuousLinearMap.prod_apply, smul_eq_mul, partialV] using he
    rw [hlin, map_smul, smul_eq_mul] at he'
    exact he'
  have hJ : DifferentiableAt ℝ J q.2 :=
    ((differentiableAt_abs (hneg q hq).ne).pow _).const_mul _
  have hJfd := hJ.hasDerivAt.comp_hasFDerivWithinAt q
    (show HasFDerivWithinAt (fun x : ℝ × ℝ => x.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) P q from
      hasFDerivAt_snd.hasFDerivWithinAt)
  have hJzero : partialU P (fun x : ℝ × ℝ => J x.2) q = 0 := by
    simpa [Function.comp_def] using partialU_eq_of_hasFDerivWithinAt hJfd (hP q hq)
  have hsecond := (hfv _ (hmap hq)).hasFDerivWithinAt.comp q
    (Eiib299.chartW_hasFDerivAt (hneg q hq)).hasFDerivWithinAt hmap
  have hdu : partialU P (fun x => partialV D f (Eiib299.chartW n x)) q =
      partialU D (partialV D f) (Eiib299.chartW n q) := by
    simpa [Function.comp_def, ContinuousLinearMap.comp_apply, Eiib299.chartW,
      ContinuousLinearMap.prod_apply, smul_eq_mul, partialU] using
      partialU_eq_of_hasFDerivWithinAt hsecond (hP q hq)
  have hJd : DifferentiableWithinAt ℝ (fun x : ℝ × ℝ => J x.2) P q := by
    simpa only [Function.comp_def] using hJfd.differentiableWithinAt
  have hsd : DifferentiableWithinAt ℝ (fun x => partialV D f (Eiib299.chartW n x)) P q := by
    simpa only [Function.comp_def] using hsecond.differentiableWithinAt
  rw [partialU_congr hfirst hq, partialU_mul (hP q hq) hJd hsd,
    hJzero, zero_mul, zero_add, hdu]

end CriticalCollapse.Rii283
