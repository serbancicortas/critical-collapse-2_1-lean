module

public import CriticalCollapse.Proofs.NonColl.RealCovariance
public import CriticalCollapse.Proofs.Rii283.DifferenceWeighted

@[expose] public section

namespace CriticalCollapse.NonColl

open Set Filter DoubleNull RiiX2

/-- Graph node L94-AUDIT (L1294-CLOSE §3.3, arXiv v1 L.1547–1550):
the outgoing model coefficient has the source cancellation at real m. -/
theorem l94Audit_realWaveCoefficient {c Λ u V : ℝ}
    (hc : 3 / 4 ≤ c ^ 2) (hc1 : c ^ 2 < 1) (hu : u < 0) (hV : V < 0) :
    let m := 1 / (2 * (1 - c ^ 2))
    (2 * m * |V| ^ (2 * m - 1)) * (-u / 2)⁻¹ * dvRA c Λ (u, inverseVChart m V) =
      2 * m * |u|⁻¹ * |V| ^ (2 * m - 1) +
        (m * (4 : ℝ) ^ (-2 * c ^ 2) * |Λ| / (c ^ 2 + 2)) * |u| ^ (c ^ 2 + 1) := by
  intro m
  obtain ⟨_, _, hm, _⟩ := l94Audit_sourceParameters hc hc1
  have hU : 0 < |u| := abs_pos.mpr hu.ne
  have hW : 0 < |V| := abs_pos.mpr hV.ne
  have hpow : |inverseVChart m V| ^ (-c ^ 2) = (|V| ^ (2 * m - 1))⁻¹ := by
    rw [inverseVChart, abs_neg, abs_of_pos (Real.rpow_pos_of_pos hW _),
      ← Real.rpow_mul hW.le, show (2 * m) * (-c ^ 2) = -(2 * m - 1) by linarith only [hm],
      Real.rpow_neg hW.le]
  have hpowerU : |u| ^ (c ^ 2 + 2) = |u| ^ (c ^ 2 + 1) * |u| := by
    rw [← Real.rpow_add_one hU.ne']
    congr 1
    ring
  have hfour : (4 : ℝ) ^ (-2 * c ^ 2 - 1 / 2) = (4 : ℝ) ^ (-2 * c ^ 2) / 2 := by
    rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 4), ← Real.sqrt_eq_rpow]
    norm_num
  have hinv : (-u / 2)⁻¹ = 2 * |u|⁻¹ := by
    rw [abs_of_neg hu]
    field_simp
  simp only [dvRA, hpow, hpowerU, hinv, hfour]
  field_simp [(Real.rpow_pos_of_pos hW (2 * m - 1)).ne', hU.ne']

/-- L1294-CLOSE §0: the derivative of the product outgoing chart on the
open negative axis. -/
private theorem realWaveChartDerivative {m : ℝ} (hm : 0 < m) {p : ℝ × ℝ} (hp : p.2 < 0) :
    HasFDerivAt (fun q : ℝ × ℝ => (q.1, inverseVChart m q.2))
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
        ((2 * m * |p.2| ^ (2 * m - 1)) • ContinuousLinearMap.snd ℝ ℝ ℝ)) p := by
  have hd := (l94Audit_inverseSmooth m).differentiableOn (by simp) p.2 hp
  have h := (hd.differentiableAt (isOpen_Iio.mem_nhds hp)).hasDerivAt
  rw [← derivWithin_of_isOpen isOpen_Iio hp, (l94Audit_inverseJacobian hm hp).1] at h
  exact hasFDerivAt_fst.prodMk (h.comp_hasFDerivAt p hasFDerivAt_snd)

/-- Graph node L94-AUDIT (L1294-CLOSE §3.3): the principal terms of the
weighted scalar equation transform by the real outgoing Jacobian, with
within-domain derivatives even on the boundary of the bootstrap region. -/
theorem l94Audit_realWavePartials {m : ℝ} (hm : 0 < m) {P D : Set (ℝ × ℝ)}
    {f : ℝ × ℝ → ℝ} (hP : UniqueDiffOn ℝ P) (hneg : ∀ q ∈ P, q.2 < 0)
    (hmap : MapsTo (fun q : ℝ × ℝ => (q.1, inverseVChart m q.2)) P D)
    (hf : DifferentiableOn ℝ f D) (hfv : DifferentiableOn ℝ (partialV D f) D) :
    let w := fun q : ℝ × ℝ => (q.1, inverseVChart m q.2)
    let j := fun V : ℝ => 2 * m * |V| ^ (2 * m - 1)
    ∀ q ∈ P,
      partialU P (fun x => f (w x)) q = partialU D f (w q) ∧
      partialV P (fun x => f (w x)) q = j q.2 * partialV D f (w q) ∧
      partialU P (partialV P (fun x => f (w x))) q =
        j q.2 * partialU D (partialV D f) (w q) := by
  intro w j q hq
  have first (x : ℝ × ℝ) (hx : x ∈ P) :
      partialU P (fun z => f (w z)) x = partialU D f (w x) ∧
      partialV P (fun z => f (w z)) x = j x.2 * partialV D f (w x) := by
    have hd := (hf _ (hmap hx)).hasFDerivWithinAt.comp x
      (realWaveChartDerivative hm (hneg x hx)).hasFDerivWithinAt hmap
    refine ⟨?_, ?_⟩
    · simpa [w, partialU, Function.comp_def, ContinuousLinearMap.prod_apply,
        ContinuousLinearMap.comp_apply, smul_eq_mul] using
        partialU_eq_of_hasFDerivWithinAt hd (hP x hx)
    · have hv := partialV_eq_of_hasFDerivWithinAt hd (hP x hx)
      have he : partialV P (fun z => f (w z)) x = fderivWithin ℝ f D (w x) (0, j x.2) := by
        simpa [w, j, partialV, Function.comp_def, ContinuousLinearMap.prod_apply,
          ContinuousLinearMap.comp_apply, smul_eq_mul] using hv
      rw [show (0, j x.2) = j x.2 • ((0, 1) : ℝ × ℝ) by simp, map_smul, smul_eq_mul] at he
      exact he
  have hj : DifferentiableAt ℝ j q.2 :=
    ((differentiableAt_abs (hneg q hq).ne).rpow_const (Or.inl (abs_pos.mpr (hneg q hq).ne).ne')).const_mul _
  have hJ := hj.hasDerivAt.comp_hasFDerivWithinAt q
    (show HasFDerivWithinAt (fun x : ℝ × ℝ => x.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) P q from
      hasFDerivAt_snd.hasFDerivWithinAt)
  have hju : partialU P (fun x : ℝ × ℝ => j x.2) q = 0 := by
    simpa [Function.comp_def] using partialU_eq_of_hasFDerivWithinAt hJ (hP q hq)
  have hfv' := (hfv _ (hmap hq)).hasFDerivWithinAt.comp q
    (realWaveChartDerivative hm (hneg q hq)).hasFDerivWithinAt hmap
  have hdu : partialU P (fun x => partialV D f (w x)) q = partialU D (partialV D f) (w q) := by
    simpa [w, partialU, Function.comp_def, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.comp_apply, smul_eq_mul] using
      partialU_eq_of_hasFDerivWithinAt hfv' (hP q hq)
  have hJd : DifferentiableWithinAt ℝ (fun x : ℝ × ℝ => j x.2) P q :=
    hJ.differentiableWithinAt
  have hfd : DifferentiableWithinAt ℝ (fun x => partialV D f (w x)) P q :=
    hfv'.differentiableWithinAt
  refine ⟨(first q hq).1, (first q hq).2, ?_⟩
  rw [partialU_congr (fun x hx => (first x hx).2) hq,
    partialU_mul (hP q hq) hJd hfd,
    hju, hdu, zero_mul, zero_add]

/-- Graph node L94-AUDIT (L1294-CLOSE §3.3, arXiv v1 L.1539–1550):
the radius-weighted scalar difference equation in the real outgoing chart.
The two scalar fields use the same source region; the normalization uses
the exact coefficient identity above. -/
theorem l94Audit_realWeightedWave {c Λ : ℝ}
    (hc : 3 / 4 ≤ c ^ 2) (hc1 : c ^ 2 < 1) {P D : Set (ℝ × ℝ)}
    {Ω2 r φ φa : ℝ × ℝ → ℝ} (hSol : IsDoubleNullSolution 2 Λ D Ω2 r φ)
    (hφa : ContDiffOn ℝ 1 φa D) (hφav : ContDiffOn ℝ 1 (partialV D φa) D)
    (hP : UniqueDiffOn ℝ P) (hu : ∀ q ∈ P, q.1 < 0) (hV : ∀ q ∈ P, q.2 < 0) :
    let m := 1 / (2 * (1 - c ^ 2))
    let w := fun q : ℝ × ℝ => (q.1, inverseVChart m q.2)
    MapsTo w P D →
    let ψ := fun q => φ q - φa q
    let ψV := fun q => ψ (w q)
    let Fa := fun q : ℝ × ℝ =>
      2 * partialU D (partialV D φa) q + (-q.1 / 2)⁻¹ * (-(1 / 2)) * partialV D φa q +
        (-q.1 / 2)⁻¹ * dvRA c Λ q * partialU D φa q
    let Err := fun q : ℝ × ℝ =>
      -Fa q - ((r q)⁻¹ * partialU D r q - (-q.1 / 2)⁻¹ * (-(1 / 2))) * partialV D φ q -
        ((r q)⁻¹ * partialV D r q - (-q.1 / 2)⁻¹ * dvRA c Λ q) * partialU D φ q
    ∀ q ∈ P,
      r (w q) * (2 * partialU P (partialV P ψV) q - |q.1|⁻¹ * partialV P ψV q +
        (2 * m * |q.1|⁻¹ * |q.2| ^ (2 * m - 1) +
          (m * (4 : ℝ) ^ (-2 * c ^ 2) * |Λ| / (c ^ 2 + 2)) * |q.1| ^ (c ^ 2 + 1)) *
          partialU P ψV q) = r (w q) * ((2 * m * |q.2| ^ (2 * m - 1)) * Err (w q)) := by
  intro m w hw ψ ψV Fa Err q hq
  have hm : 0 < m := (l94Audit_sourceParameters hc hc1).2.1
  have hφ := hSol.2.2.2.2.1
  have hφd := hφ.differentiableOn (by norm_num)
  have hφad := hφa.differentiableOn one_ne_zero
  have hψd : DifferentiableOn ℝ ψ D := hφd.sub hφad
  have hψv : ContDiffOn ℝ 1 (partialV D ψ) D := by
    apply ((contDiffOn_partialV (n := 1) hφ hSol.2.1).sub hφav).congr
    intro p hp
    exact partialV_sub (hSol.2.1 p hp) (hφd p hp) (hφad p hp)
  obtain ⟨h1, h2, h3⟩ :=
    l94Audit_realWavePartials hm hP hV hw hψd (hψv.differentiableOn one_ne_zero) q hq
  have hcoef := l94Audit_realWaveCoefficient (Λ := Λ) hc hc1 (hu q hq) (hV q hq)
  have hru : (-q.1 / 2)⁻¹ * (-(1 / 2)) = -|q.1|⁻¹ := by
    rw [abs_of_neg (hu q hq)]
    field_simp
  have hsource := Rii283.differenceEquationPsi_weighted_uv (c := c) hSol hφa hφav (hw hq)
  change r (w q) * (2 * partialU D (partialV D ψ) (w q) +
    (-q.1 / 2)⁻¹ * (-(1 / 2)) * partialV D ψ (w q) +
    (-q.1 / 2)⁻¹ * dvRA c Λ (w q) * partialU D ψ (w q)) = r (w q) * Err (w q) at hsource
  dsimp only [ψV]
  rw [h1, h2, h3, ← hcoef]
  rw [hru] at hsource
  linear_combination (2 * m * |q.2| ^ (2 * m - 1)) * hsource

end CriticalCollapse.NonColl
