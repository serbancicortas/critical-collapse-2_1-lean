module

public import CriticalCollapse.Proofs.Rii283.PreliminaryComparisons
public import CriticalCollapse.Proofs.Rii283.RadiusBounds
public import CriticalCollapse.Proofs.Rii283.UniformCurveData

@[expose] public section

namespace CriticalCollapse.Rii283

open Set MeasureTheory

/-- Graph node P:main-proposition-region-ii#preliminary-bounds-II
(arXiv v1 L.1604–1615): all three geometric comparisons, the radius remainder, and the
incoming-radius quadratic remainder with its intermediate wave-equation integral bound.
Every constant and the common cutoff precede the sign of `c`, the initial cone, the
bootstrap corner and the source fields; the only field assumptions are source curve data,
the source double-null equations and the two stated bootstrap inequalities. -/
theorem preliminaryBoundsII_of_curveData (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0) (A : ℝ) (hA : 0 < A) :
    ∃ U > 0, ∃ gl > 0, ∃ gh > 0, ∃ dl > 0, ∃ dh > 0, ∃ Cr > 0, ∃ Cu > 0,
      ∀ c : ℝ, c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n) →
      ∀ uIn ∈ Ico (-U) 0, ∀ u v : ℝ, (u, v) ∈ regionII c Λ uIn →
      ∀ D : Set (ℝ × ℝ), ∀ Ω2 r φ : ℝ × ℝ → ℝ,
      let B := regionIIUVRect c Λ uIn u v
      B ⊆ D →
      IsDoubleNullSolution 2 Λ D Ω2 r φ → HasCurveCData c Λ uIn D A Ω2 r φ →
      (∀ p ∈ B, |Ω2 p / partialV D r p - CriticalCollapse.gammaA c Λ p| ≤
        |p.1| ^ ((2 - alphaC c) / 2) *
          (|p.2| ^ (c ^ 2) * |p.1| ^ (-c ^ 2) + |p.1| ^ (2 : ℝ))⁻¹) →
      (∀ p ∈ B, |partialV D r p - CriticalCollapse.dvRA c Λ p| ≤
        |p.1| ^ ((2 - alphaC c) / 2) *
          (1 + |p.1| ^ (c ^ 2 + 2) * |p.2| ^ (-c ^ 2))) →
      ∀ p ∈ B,
        let W := (|p.2| ^ (c ^ 2) * |p.1| ^ (-c ^ 2) + |p.1| ^ (2 : ℝ))⁻¹
        let T := 1 + |p.1| ^ (c ^ 2 + 2) * |p.2| ^ (-c ^ 2)
        let P := |p.1| ^ (c ^ 2) * |p.2| ^ (-c ^ 2)
        let γ := Ω2 p / partialV D r p
        let I := ∫ t in vCurve c Λ p.1..p.2, Ω2 (p.1, t) * r (p.1, t)
        (gl * W ≤ γ ∧ γ ≤ gh * W) ∧
        (dl * T ≤ partialV D r p ∧ partialV D r p ≤ dh * T) ∧
        (Ω2 p = γ * partialV D r p ∧ gl * dl * P ≤ Ω2 p ∧ Ω2 p ≤ gh * dh * P) ∧
        |r p + p.1 / 2| ≤ Cr * |p.1| ^ (c ^ 2 + 2) ∧
        |partialU D r p + 1 / 2| ≤ A * |p.1| ^ (2 : ℕ) + |Λ| / 2 * I ∧
        A * |p.1| ^ (2 : ℕ) + |Λ| / 2 * I ≤ Cu * |p.1| ^ (2 : ℕ) := by
  obtain ⟨U0, hU0, gl, hgl, gh, hgh, dl, hdl, dh, hdh, H⟩ := preliminaryBoundsII_comparisons n hn Λ hΛ
  let q : ℝ := (2 * (n : ℝ) - 1) / (2 * n)
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hq : 0 < q := by dsimp [q]; exact div_pos (by linarith) (by linarith)
  have hq1 : q < 1 := by dsimp [q]; exact (div_lt_one (by linarith)).2 (by linarith)
  let K := (4 : ℝ) ^ (-2 - 1 / (2 * q)) * |Λ| ^ (1 / q)
  have hL : 0 < |Λ| := abs_pos.mpr hΛ.ne
  have hK : 0 < K := by dsimp [K]; positivity
  let Cr := A + K / 2 + dh * (K + K ^ (1 - q) / (1 - q))
  have hCr : 0 < Cr := by dsimp [Cr]; positivity
  let Cu := A + |Λ| / 2 * (gh * dh * (1 / 2 + Cr) * K ^ (1 - q) / (1 - q))
  have hCu : 0 < Cu := by dsimp [Cu]; positivity
  let Ur := (1 / (4 * Cr)) ^ (1 / (q + 1))
  have hUr : 0 < Ur := Real.rpow_pos_of_pos (by positivity) _
  let U := min U0 (min 1 Ur)
  refine ⟨U, lt_min hU0 (lt_min (by norm_num) hUr), gl, hgl, gh, hgh, dl, hdl, dh, hdh, Cr, hCr, Cu, hCu, ?_⟩
  intro c hc uIn huIn u v hcorner D Ω2 r φ B hsub hsol hdata hA3 hA4
  have hcq : c ^ 2 = q := hc
  have hc0 : 0 < c ^ 2 := hcq ▸ hq
  have hcne : c ≠ 0 := by intro hz; simp [hz] at hc0
  have hcone : c ^ 2 < 1 := hcq ▸ hq1
  have hcurveK : Riid288.curveK c Λ = K := by simp only [Riid288.curveK, zC, hcq]; rfl
  have hu0 : uIn ∈ Ico (-U0) 0 := ⟨by
    linarith [huIn.1, min_le_left U0 (min 1 Ur)], huIn.2⟩
  have hU1 : U ≤ 1 := (min_le_right U0 _).trans (min_le_left 1 Ur)
  have hUrle : U ≤ Ur := (min_le_right U0 _).trans (min_le_right 1 Ur)
  have hXU (p : ℝ × ℝ) (hp : p ∈ B) : |p.1| ≤ U := by
    rw [abs_of_neg hp.1.2.1]
    linarith only [hp.1.1, huIn.1]
  have hX1 (p : ℝ × ℝ) (hp : p ∈ B) : |p.1| ≤ 1 := (hXU p hp).trans hU1
  have hcomp (p : ℝ × ℝ) (hp : p ∈ B) := H c hc uIn hu0 D Ω2 r p hp.1 (hA3 p hp) (hA4 p hp)
  have hdpos (p : ℝ × ℝ) (hp : p ∈ B) : 0 < partialV D r p := by
    have hT : 0 < 1 + |p.1| ^ (c ^ 2 + 2) * |p.2| ^ (-c ^ 2) := by positivity
    exact (mul_pos hdl hT).trans_le (hcomp p hp).2.1.1
  have hVabs (p : ℝ × ℝ) (hp : p ∈ B) : |partialV D r p| ≤
      dh * (1 + |p.1| ^ (c ^ 2 + 2) * |p.2| ^ (-c ^ 2)) := by
    rw [abs_of_pos (hdpos p hp)]
    exact (hcomp p hp).2.1.2
  have hΩbound (p : ℝ × ℝ) (hp : p ∈ B) : Ω2 p ≤ gh * dh * |p.1| ^ (c ^ 2) * |p.2| ^ (-c ^ 2) := by
    simpa only [mul_assoc] using (hcomp p hp).2.2.2.2
  have hrbound (p : ℝ × ℝ) (hp : p ∈ B) : |r p + p.1 / 2| ≤ Cr * |p.1| ^ (c ^ 2 + 2) := by
    have hh := preliminaryBoundsII_radius_of_outgoing_bound hΛ hcne hcone hcorner hA.le hdh.le D hsub
      Ω2 r φ hsol hdata hVabs hp (hX1 p hp)
    simpa only [Cr, hcurveK, hcq] using hh
  have hrpos (p : ℝ × ℝ) (hp : p ∈ B) : 0 < r p := by
    have hX : 0 < |p.1| := abs_pos.mpr hp.1.2.1.ne
    have hs : Cr * |p.1| ^ (q + 1) ≤ 1 / 4 := by
      have he : Ur ^ (q + 1) = 1 / (4 * Cr) := by
        dsimp [Ur]
        simpa only [one_div] using Real.rpow_inv_rpow (by positivity : (0 : ℝ) ≤ 1 / (4 * Cr))
          (by positivity : q + 1 ≠ 0)
      have hh := mul_le_mul_of_nonneg_left
        ((Real.rpow_le_rpow hX.le ((hXU p hp).trans hUrle) (by positivity)).trans_eq he) hCr.le
      have hid : Cr * (1 / (4 * Cr)) = 1 / 4 := by field_simp
      linarith only [hh, hid]
    have hpw : Cr * |p.1| ^ (q + 2) ≤ |p.1| / 4 := by
      have hh := mul_le_mul_of_nonneg_right hs hX.le
      have he : |p.1| ^ (q + 2) = |p.1| ^ (q + 1) * |p.1| := by
        rw [← Real.rpow_add_one hX.ne']
        congr 1
        ring
      rw [he]
      nlinarith only [hh]
    have hh := (abs_le.mp (hrbound p hp)).1
    rw [hcq, show p.1 / 2 = -|p.1| / 2 by rw [abs_of_neg hp.1.2.1]; ring] at hh
    nlinarith only [hh, hpw, hX]
  intro p hp
  have hIntAndDu := preliminaryBoundsII_du_radius_of_bounds hΛ hcne hcone hcorner hA.le
    (mul_pos hgh hdh).le hCr.le D hsub Ω2 r φ hsol hdata hΩbound hrbound hp (hX1 p hp)
  have hInt := hIntAndDu.1
  have hIntNonneg : 0 ≤ ∫ t in vCurve c Λ p.1..p.2, Ω2 (p.1, t) * r (p.1, t) := by
    apply intervalIntegral.integral_nonneg hp.2.2.2.1
    intro t ht
    have hmem := vertical_mem_regionIIUVRect hp ht
    exact (mul_pos (hsol.2.2.2.2.2.1 _ (hsub hmem)) (hrpos _ hmem)).le
  have hId := (preliminaryBoundsII_slice_identities hcne hΛ hcorner D hsub Ω2 r φ hsol hp).2
  have htrace := (hdata (p.1, vCurve c Λ p.1)
    (Riid288.mem_curveC_iff_vCurve.mpr ⟨⟨hp.1.1, hp.1.2.1⟩, rfl⟩)).2.2.2.2.2.1
  have hdiff : |partialU D r p - partialU D r (p.1, vCurve c Λ p.1)| =
      |Λ| / 2 * (∫ t in vCurve c Λ p.1..p.2, Ω2 (p.1, t) * r (p.1, t)) := by
    rw [hId, abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_nonneg hIntNonneg]
  have htri := abs_add_le (partialU D r p - partialU D r (p.1, vCurve c Λ p.1))
    (partialU D r (p.1, vCurve c Λ p.1) + 1 / 2)
  have hmid : |partialU D r p + 1 / 2| ≤ A * |p.1| ^ (2 : ℕ) +
      |Λ| / 2 * (∫ t in vCurve c Λ p.1..p.2, Ω2 (p.1, t) * r (p.1, t)) := by
    have he : partialU D r p - partialU D r (p.1, vCurve c Λ p.1) +
        (partialU D r (p.1, vCurve c Λ p.1) + 1 / 2) = partialU D r p + 1 / 2 := by ring
    rw [he, hdiff] at htri
    nlinarith only [htri, htrace]
  have hlast : A * |p.1| ^ (2 : ℕ) + |Λ| / 2 *
      (∫ t in vCurve c Λ p.1..p.2, Ω2 (p.1, t) * r (p.1, t)) ≤ Cu * |p.1| ^ (2 : ℕ) := by
    rw [abs_of_nonneg hIntNonneg] at hInt
    have hh := mul_le_mul_of_nonneg_left hInt (show 0 ≤ |Λ| / 2 by positivity)
    simp only [hcurveK, hcq] at hh
    dsimp only [Cu]
    nlinarith only [hh]
  exact ⟨(hcomp p hp).1, (hcomp p hp).2.1, (hcomp p hp).2.2, hrbound p hp, hmid, hlast⟩

/-- Graph node P:main-proposition-region-ii#preliminary-bounds-II
(arXiv v1 L.1604–1615): the complete preliminary estimates with all constants fixed by
`n,Λ`, for every source solution domain containing the bootstrap region. -/
theorem preliminaryBoundsII (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0) :
    ∃ U > 0, ∃ A > 0, ∃ gl > 0, ∃ gh > 0, ∃ dl > 0, ∃ dh > 0, ∃ Cr > 0, ∃ Cu > 0,
      ∀ c : ℝ, c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n) →
      ∀ uIn ∈ Ico (-U) 0, ∀ u v : ℝ, (u, v) ∈ regionII c Λ uIn →
      ∀ D : Set (ℝ × ℝ), ∀ Ω2 r φ : ℝ × ℝ → ℝ,
      let B := regionIIUVRect c Λ uIn u v
      B ⊆ D →
      IsDoubleNullSolution 2 Λ D Ω2 r φ → HasCurveCData c Λ uIn D A Ω2 r φ →
      (∀ p ∈ B, |Ω2 p / partialV D r p - CriticalCollapse.gammaA c Λ p| ≤
        |p.1| ^ ((2 - alphaC c) / 2) *
          (|p.2| ^ (c ^ 2) * |p.1| ^ (-c ^ 2) + |p.1| ^ (2 : ℝ))⁻¹) →
      (∀ p ∈ B, |partialV D r p - CriticalCollapse.dvRA c Λ p| ≤
        |p.1| ^ ((2 - alphaC c) / 2) *
          (1 + |p.1| ^ (c ^ 2 + 2) * |p.2| ^ (-c ^ 2))) →
      ∀ p ∈ B,
        let W := (|p.2| ^ (c ^ 2) * |p.1| ^ (-c ^ 2) + |p.1| ^ (2 : ℝ))⁻¹
        let T := 1 + |p.1| ^ (c ^ 2 + 2) * |p.2| ^ (-c ^ 2)
        let P := |p.1| ^ (c ^ 2) * |p.2| ^ (-c ^ 2)
        let γ := Ω2 p / partialV D r p
        let I := ∫ t in vCurve c Λ p.1..p.2, Ω2 (p.1, t) * r (p.1, t)
        (gl * W ≤ γ ∧ γ ≤ gh * W) ∧
        (dl * T ≤ partialV D r p ∧ partialV D r p ≤ dh * T) ∧
        (Ω2 p = γ * partialV D r p ∧ gl * dl * P ≤ Ω2 p ∧ Ω2 p ≤ gh * dh * P) ∧
        |r p + p.1 / 2| ≤ Cr * |p.1| ^ (c ^ 2 + 2) ∧
        |partialU D r p + 1 / 2| ≤ A * |p.1| ^ (2 : ℕ) + |Λ| / 2 * I ∧
        A * |p.1| ^ (2 : ℕ) + |Λ| / 2 * I ≤ Cu * |p.1| ^ (2 : ℕ) := by
  obtain ⟨UD, hUD, A, hA, _⟩ := uniformCurveCData n hn Λ hΛ
  obtain ⟨U, hU, gl, hgl, gh, hgh, dl, hdl, dh, hdh, Cr, hCr, Cu, hCu, H⟩ :=
    preliminaryBoundsII_of_curveData n hn Λ hΛ A hA
  refine ⟨min UD U, lt_min hUD hU, A, hA, gl, hgl, gh, hgh, dl, hdl, dh, hdh,
    Cr, hCr, Cu, hCu, ?_⟩
  intro c hc uIn huIn
  exact H c hc uIn ⟨by linarith [huIn.1, min_le_right UD U], huIn.2⟩

end CriticalCollapse.Rii283
