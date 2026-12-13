module

public import CriticalCollapse.Proofs.O2Chain.BoundaryDomains
public import CriticalCollapse.Proofs.O2Chain.BoundaryCurve
public import CriticalCollapse.Proofs.O2Chain.CharacteristicExchange

@[expose] public section

namespace CriticalCollapse.O2Chain

open Set

/-- Graph node O2-RI-L1 (RR-O2 §3.4): the actual matching-boundary
log-lapse derivative difference has the reviewed summable bound. The cubic
radius error is derived from the centre and I-e, both split terms are
estimated, and the matching comparisons are proved from the explicit curve.
The constant and cone cutoff precede epsilon, the point, domains and fields.
Each solution keeps its fixed derivative domain. These local source
clauses still need projection from the complete RR-63-D/RR-63-C/RR-64-A
contracts; this is an analytic source theorem, not a full-node export. -/
theorem o2RiL1_boundary_source
    (n : ℕ) (hn : 4 ≤ n) (c Λ η B : ℝ) (hΛ : Λ < 0)
    (hc : c ^ 2 = 1 - 1 / (2 * (n : ℝ)))
    (hη : η ∈ Ioc 0 ((2 - c ^ 2 * (c ^ 2 + 1)) / 40)) (hB : 0 ≤ B) :
    ∃ U > 0, ∃ C > 0, ∀ ε ∈ Ioc 0 (1 / 2 : ℝ), ∀ u ∈ Ico (-U) 0,
      u ≤ Elem.uEps ε →
      ∀ (D De : Set (ℝ × ℝ)) (Ω2 r φ Ω2e re φe : ℝ × ℝ → ℝ),
      IsDoubleNullSolution 2 Λ D Ω2 r φ → IsDoubleNullSolution 2 Λ De Ω2e re φe →
      let v := vCurve ((1 - ε) * c) Λ u
      let p : ℝ × ℝ := (u, v)
      let θ := η / (40 * (n : ℝ))
      (∀ t ∈ Icc u v, (u, t) ∈ D ∧ (u, t) ∈ De) →
      re (u, u) = r (u, u) →
      (∀ t ∈ Icc u v, |r (u, t)| ≤ B * |u|) →
      (∀ t ∈ Icc u v, |partialV De re (u, t) - partialV D r (u, t)| ≤
        B * ε * r (u, t) ^ 2 * |u / t| ^ (c ^ 2 + 4 * θ)) →
      (1 / 4 : ℝ) ≤ partialV D r p → (1 / 4 : ℝ) ≤ partialV De re p →
      |partialV D φ p| ≤ B * |u| ^ (-(1 / 2 : ℝ)) * |v| ^ (-(1 / 2 : ℝ)) →
      |partialV De φe p| ≤ B * |u| ^ (-(1 / 2 : ℝ)) * |v| ^ (-(1 / 2 : ℝ)) →
      |partialV De φe p - (1 - ε) * partialV D φ p| ≤ B * ε *
        (|u| ^ (c ^ 2 + 1) * |v| ^ (-(c ^ 2)) +
          |u| ^ (1 + (c ^ 2 * (c ^ 2 + 1)) / (2 * c ^ 2) - c ^ 2 * (c ^ 2 + 1))) *
        |u / v| ^ (4 * θ) →
      |partialV De (fun q => Real.log (Model2.renormLapse De Ω2e re q)) p -
        (1 - ε) ^ 2 * partialV D (fun q => Real.log (Model2.renormLapse D Ω2 r q)) p| ≤
        C * ε * |u| ^ (2 - c ^ 2 * (c ^ 2 + 1) - 4 * (c ^ 2 + 1) * θ) / |v| := by
  let q := c ^ 2
  let θ := η / (40 * (n : ℝ))
  let s := q + 4 * θ
  have hq := o2J2_positiveGap n hn c hc
  have hq0 : 0 < q := by dsimp [q]; linarith [hq.1]
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 4) hn)
  have hθ : 0 ≤ θ := div_nonneg hη.1.le (by positivity)
  have hs : s < 1 := o2RiL1_radiusKernelMargin n hn c η hc hη
  have hden : 0 < 1 - s := by linarith
  let T := 1 + B + B ^ 3 + B ^ 3 / (1 - s)
  have hT : 0 ≤ T := by dsimp [T]; positivity
  have hcube : 0 ≤ B ^ 3 := by positivity
  have hquot : 0 ≤ B ^ 3 / (1 - s) := by positivity
  have hBT : B ≤ T := by dsimp [T]; linarith
  have hB3T : B ^ 3 ≤ T := by dsimp [T]; linarith
  have hBRT : B ^ 3 / (1 - s) ≤ T := by dsimp [T]; linarith
  obtain ⟨lo, hlo, hi, hhi, hcomparison⟩ := o2RiL1_matchingComparability n hn c Λ hΛ hc
  obtain ⟨C, hC, hbound⟩ := o2RiL1_splitBound (hi := hi) hq0 hθ hlo hT
  obtain ⟨U, hU, hgeometry⟩ := o2C2w_stripGeometry n hn c Λ hΛ hc
  refine ⟨U, hU, C, hC, ?_⟩
  intro ε hε u hu huε D De Ω2 r φ Ω2e re φe hSol hSole v p θ' hseg hcenter hrad hIe hd hde hf hfe hδf
  have hε0 : 0 ≤ ε := hε.1.le
  have hce : 0 < ((1 - ε) * c) ^ 2 := by
    rw [mul_pow]
    exact mul_pos (sq_pos_of_pos (by linarith [hε.2])) hq0
  have hcurveEnd : v ≤ vCurve ((1 - ε) * c) Λ (Elem.uEps ε) :=
    (o2Mj_curveMonotone hce hΛ).monotoneOn hu.2.le (Elem.uEps_neg hε.1).le huε
  have hgeo := hgeometry u hu ε hε p ⟨le_rfl, hu.2, le_rfl, hcurveEnd⟩
  have hv : v < 0 := hgeo.2.1
  have hu1 : |u| ≤ 1 := hgeo.2.2.2
  have huv : u ≤ v := by
    have hvu := hgeo.2.2.1
    rw [abs_of_neg hu.2, abs_of_neg hv] at hvu
    linarith only [hvu]
  have hx : 0 < |u| := abs_pos.mpr hu.2.ne
  have hy : 0 < |v| := abs_pos.mpr hv.ne
  have hp : p ∈ D := (hseg v ⟨huv, le_rfl⟩).1
  have hpe : p ∈ De := (hseg v ⟨huv, le_rfl⟩).2
  have hradp : |r p| ≤ B * |u| := hrad v ⟨huv, le_rfl⟩
  have hr2 : r p ^ 2 ≤ B ^ 2 * |u| ^ (2 : ℕ) := by
    have hh := pow_le_pow_left₀ (abs_nonneg (r p)) hradp 2
    simpa only [sq_abs, mul_pow] using hh
  have hδr := o2RiL1_integratedRadius_domains hSol.2.1 hSole.2.1
    (hSol.2.2.2.1.of_le (by norm_num)) (hSole.2.2.2.1.of_le (by norm_num))
    huv hv hs hB hε.1.le (fun t ht => (hseg t ht).1) (fun t ht => (hseg t ht).2)
    hcenter hrad hIe
  have hδr' : |re p - r p| ≤ T * ε * |u| ^ (3 : ℕ) := by
    calc
      _ ≤ (B ^ 3 / (1 - s)) * ε * |u| ^ (3 : ℕ) := by
        convert hδr using 1 <;> ring
      _ ≤ _ := by gcongr
  have hδd : |partialV De re p - partialV D r p| ≤
      T * ε * |u| ^ (2 : ℕ) * (|u| / |v|) ^ (q + 4 * θ) := by
    calc
      _ ≤ B * ε * r p ^ 2 * |u / v| ^ s := hIe v ⟨huv, le_rfl⟩
      _ ≤ B * ε * (B ^ 2 * |u| ^ (2 : ℕ)) * |u / v| ^ s := by gcongr
      _ = B ^ 3 * ε * |u| ^ (2 : ℕ) * (|u| / |v|) ^ (q + 4 * θ) := by
        rw [abs_div]
        ring
      _ ≤ _ := by gcongr
  have hdiv : (q * (q + 1)) / (2 * q) = (q + 1) / 2 := by field_simp
  have hδf' : |partialV De φe p - (1 - ε) * partialV D φ p| ≤ T * ε *
      (|u| ^ (q + 1) * |v| ^ (-q) + |u| ^ (1 + (q + 1) / 2 - q * (q + 1))) *
      (|u| / |v|) ^ (4 * θ) := by
    have hh : |partialV De φe p - (1 - ε) * partialV D φ p| ≤ B * ε *
        (|u| ^ (q + 1) * |v| ^ (-q) + |u| ^ (1 + (q + 1) / 2 - q * (q + 1))) *
        (|u| / |v|) ^ (4 * θ) := by
      simpa only [q, θ, θ', hdiv, abs_div] using hδf
    exact hh.trans (by gcongr)
  have hcomp := hcomparison ε hε u hu.2 huε hu1
  rw [o2RiL1_split_domains hSol hSole hp hpe
    (ne_of_gt (lt_of_lt_of_le (by norm_num) hd))
    (ne_of_gt (lt_of_lt_of_le (by norm_num) hde)) ε]
  exact hbound |u| |v| ε (r p) (re p) (partialV D r p) (partialV De re p)
    (partialV D φ p) (partialV De φe p) hx hu1 hy hε.1.le (by linarith [hε.2])
    hcomp.1 hcomp.2 hd hde (hradp.trans (by gcongr)) hδr' hδd
    (hf.trans (by gcongr)) (hfe.trans (by gcongr)) hδf'

end CriticalCollapse.O2Chain
