module

public import CriticalCollapse.Proofs.O2Chain.RadiusPerturbation
public import CriticalCollapse.Proofs.O2Chain.RadiusCurve
public import CriticalCollapse.Proofs.O2Chain.CharacteristicExchange

@[expose] public section

namespace CriticalCollapse.O2Chain

open Set MeasureTheory

/-- Graph node O2-MJ (RR-O2 §4.0, K3--K4): the actual matched
logarithmic B4 clause and C0 outgoing-radius profile imply the whole-strip
radius perturbation and background error. Both are integrated from the
matching data. In particular K3 is a conclusion, not an extra input.
These are source clauses, not shortened named predecessor contracts. -/
theorem o2Mj_radiusSource
    (n : ℕ) (hn : 4 ≤ n) (c Λ A B : ℝ) (hΛ : Λ < 0)
    (hc : c ^ 2 = 1 - 1 / (2 * (n : ℝ))) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    ∃ U > 0, ∃ C > 0, ∀ ε ∈ Ioc 0 (1 / 2 : ℝ),
      ∀ u ∈ Ico (-U) 0, ∀ v : ℝ,
      u ≤ Elem.uEps ε → vCurve ((1 - ε) * c) Λ u ≤ v →
      v ≤ vCurve ((1 - ε) * c) Λ (Elem.uEps ε) →
      ∀ (D De : Set (ℝ × ℝ)) (Ω2 r φ Ω2e re φe : ℝ × ℝ → ℝ),
      IsDoubleNullSolution 2 Λ D Ω2 r φ → IsDoubleNullSolution 2 Λ De Ω2e re φe →
      (∀ t ∈ Icc (vCurve ((1 - ε) * c) Λ u) v, (u, t) ∈ D ∧ (u, t) ∈ De) →
      (∀ t ∈ Icc (vCurve ((1 - ε) * c) Λ u) v,
        0 < partialV D r (u, t) ∧ 0 < partialV De re (u, t) ∧
        partialV D r (u, t) ≤ B * (1 + |u| ^ (c ^ 2 + 2) * |t| ^ (-(c ^ 2))) ∧
        |Real.log (chartVPartial (1 / (2 * (1 - ((1 - ε) * c) ^ 2)))
            (((1 - ε) * c) ^ 2) De re (u, t)) -
          Real.log (chartVPartial n (c ^ 2) D r (u, t))| ≤
            A * ε * (1 + Real.log (1 / |u|))) →
      |re (u, vCurve ((1 - ε) * c) Λ u) - r (u, vCurve ((1 - ε) * c) Λ u)| ≤
        B * ε * |u| ^ (3 : ℕ) →
      |r (u, vCurve ((1 - ε) * c) Λ u) - |u| / 2| ≤
        B * (|u| ^ (3 : ℕ) + |u| ^ (c ^ 2 + 2)) →
      |re (u, v) - r (u, v)| ≤ C * ε * |u| ^ (c ^ 2 + 2) * (1 + Real.log (1 / |u|)) ∧
      |r (u, v) - |u| / 2| ≤ C * |u| ^ (c ^ 2 + 2) := by
  obtain ⟨U, hU, hgeometry⟩ := o2C2w_stripGeometry n hn c Λ hΛ hc
  obtain ⟨Cg, hCg, hcurve⟩ := o2Mj_matchingRadiusMoments n hn c Λ hΛ hc
  let q := c ^ 2
  let K := A + 4 * (n : ℝ) + 2
  let H := 1 + 5 * (Real.log 4 + |Real.log (|Λ|)|) + 3 * Real.log 2
  let E := Real.exp (K * H) * K * B
  let Cδ := B + E * (Cg + 2 / (1 - q) ^ 2)
  let Cr := B * (2 + Cg + 1 / (1 - q))
  let C := 1 + Cδ + Cr
  have hq := o2J2_positiveGap n hn c hc
  have hq0 : 0 ≤ q := sq_nonneg c
  have hq1 : q < 1 := hq.2.1
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hH : 0 ≤ H := by
    have : 0 ≤ Real.log (4 : ℝ) := Real.log_nonneg (by norm_num)
    have : 0 ≤ Real.log (2 : ℝ) := Real.log_nonneg (by norm_num)
    dsimp [H]; positivity
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hCδ : 0 ≤ Cδ := by dsimp [Cδ]; positivity
  have hCr : 0 ≤ Cr := by dsimp [Cr]; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  have hδC : Cδ ≤ C := by dsimp [C]; linarith
  have hrC : Cr ≤ C := by dsimp [C]; linarith
  refine ⟨U, hU, C, hC, ?_⟩
  intro ε hε u hu v huε hstart hterminal D De Ω2 r φ Ω2e re φe hSol hSole hseg hpoint hdata hbg
  have hε0 : 0 ≤ ε := hε.1.le
  let b := vCurve ((1 - ε) * c) Λ u
  let X := |u| ^ (q + 2)
  let ell := 1 + Real.log (1 / |u|)
  have hce : 0 < ((1 - ε) * c) ^ 2 := by
    rw [mul_pow]
    exact mul_pos (sq_pos_of_pos (by linarith [hε.2])) (by linarith [hq.1])
  have hcurveEnd : vCurve ((1 - ε) * c) Λ u ≤ vCurve ((1 - ε) * c) Λ (Elem.uEps ε) :=
    (o2Mj_curveMonotone hce hΛ).monotoneOn hu.2.le (Elem.uEps_neg hε.1).le huε
  have hbs : (u, b) ∈ firstStrip c Λ u ε := ⟨le_rfl, hu.2, le_rfl, hcurveEnd⟩
  have hgb := hgeometry u hu ε hε (u, b) hbs
  have hb : b < 0 := hgb.2.1
  have hb1 : |b| ≤ 1 := hgb.2.2.1.trans hgb.2.2.2
  have hu1 : |u| ≤ 1 := hgb.2.2.2
  have hx : 0 < |u| := abs_pos.mpr hu.2.ne
  have hX : 0 ≤ X := Real.rpow_nonneg (abs_nonneg _) _
  have hell : 1 ≤ ell := by
    have hh := Real.log_nonneg ((le_div_iff₀ hx).mpr (by simpa using hu1))
    dsimp [ell]; linarith only [hh]
  have h3 : |u| ^ (3 : ℕ) ≤ X := by
    have hh := Real.rpow_le_rpow_of_exponent_ge hx hu1 (show q + 2 ≤ 3 by linarith)
    simpa only [Real.rpow_ofNat] using hh
  have hcm := hcurve ε hε u hu.2 huε hu1
  have hcm1 : |b| ≤ Cg * X := hcm.1
  have hcm2 : |b| * (2 + Real.log (1 / |b|)) ≤ Cg * X * ell := hcm.2
  have hv : v < 0 := by
    have hcv : vCurve ((1 - ε) * c) Λ (Elem.uEps ε) < 0 := by
      rw [Riid288.vCurve_eq hce]
      exact neg_neg_of_pos (mul_pos (Riid288.curveK_pos _ hΛ)
        (Real.rpow_pos_of_pos (abs_pos.mpr (Elem.uEps_neg hε.1).ne) _))
    exact hterminal.trans_lt hcv
  have hr2 : ContDiffOn ℝ 2 r D := hSol.2.2.2.1.of_le (by norm_num)
  have hre2 : ContDiffOn ℝ 2 re De := hSole.2.2.2.1.of_le (by norm_num)
  have hδ := o2Mj_radiusPerturbation_integral hSol.2.1 hSole.2.1 hr2 hre2
    hstart hv hb1 hq0 hq1 hK hB hH hX hε.1.le
    (fun t ht => (hseg t ht).1) (fun t ht => (hseg t ht).2) (by
      intro t ht
      obtain ⟨hd, hde, hp, hm⟩ := hpoint t ht
      have hgs := hgeometry u hu ε hε (u, t) ⟨le_rfl, hu.2, ht.1, ht.2.trans hterminal⟩
      exact ⟨hd, hde, hp,
        o2C2w_stripLogCap n hn c Λ ε t hΛ hc hε.1 hε.2
          (ht.2.trans_lt hv) (ht.2.trans hterminal),
        o2Mj_radiusLog_from_charts n hn c ε A hc hε.1.le (by linarith [hε.2]) hA
          hu.2 (ht.2.trans_lt hv) hu1 hgs.2.2.1 hd hde hm⟩)
  have hmoment : |b| * (2 + Real.log (1 / |b|)) + 2 * X / (1 - q) ^ 2 ≤
      (Cg + 2 / (1 - q) ^ 2) * X * ell := by
    have hle := mul_le_mul_of_nonneg_left hell (show 0 ≤ 2 * X / (1 - q) ^ 2 by positivity)
    have hh := add_le_add hcm2 hle
    convert hh using 1 <;> ring
  have hδb : |re (u, v) - r (u, v)| ≤ Cδ * ε * X * ell := by
    have hdata' : |re (u, b) - r (u, b)| ≤ B * ε * X * ell :=
      hdata.trans ((mul_le_mul_of_nonneg_left h3 (mul_nonneg hB hε.1.le)).trans
        (by nlinarith only [mul_le_mul_of_nonneg_left hell (show 0 ≤ B * ε * X by positivity)]))
    have hh := hδ.trans (add_le_add hdata' (mul_le_mul_of_nonneg_left hmoment
      (show 0 ≤ E * ε by positivity)))
    convert hh using 1 <;> dsimp [Cδ, E] <;> ring
  have hrb := o2Mj_radiusProfile_integral hSol.2.1 hr2 hstart hv hq1 hB hX
    (fun t ht => (hseg t ht).1) (by
      intro t ht
      rw [abs_of_pos (hpoint t ht).1]
      exact (hpoint t ht).2.2.1)
  have hbpow : |b| ^ (1 - q) ≤ 1 :=
    Real.rpow_le_one (abs_nonneg _) hb1 (by linarith)
  have hbg' : |r (u, b) - |u| / 2| ≤ 2 * B * X := by
    have hh := hbg.trans (mul_le_mul_of_nonneg_left (add_le_add h3 le_rfl) hB)
    convert hh using 1 <;> ring
  have hrb' : |r (u, v) - |u| / 2| ≤ Cr * X := by
    have hterm := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hbpow hX)
      (show 0 ≤ 1 - q by linarith)
    have hh := hrb.trans (add_le_add hbg' (mul_le_mul_of_nonneg_left
      (add_le_add hcm1 hterm) hB))
    convert hh using 1 <;> dsimp [Cr] <;> ring
  exact ⟨hδb.trans (by gcongr), hrb'.trans (by gcongr)⟩

end CriticalCollapse.O2Chain
