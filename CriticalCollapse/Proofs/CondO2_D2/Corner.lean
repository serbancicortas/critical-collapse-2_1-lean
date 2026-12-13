module

public import CriticalCollapse.Proofs.CondO2_D2.InitialEdge

@[expose] public section

namespace CriticalCollapse.Cond.O2D2

open Set Filter B0 Elem NCData O2Chain
open scoped Topology

set_option autoImplicit false

/-- Matching the radius, lapse ratio, and rescaled scalar jets at one point
leaves the cubic scalar source in the second Bondi transport difference. -/
theorem matchedCorner_rhs
    {Λ s : ℝ} {A D : Set (ℝ × ℝ)} {Ω r φ Ωe re φe : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hr : re p = r p) (hru : partialU D re p = partialU A r p)
    (hγ : Model2.renormLapse D Ωe re p = Model2.renormLapse A Ω r p)
    (hφu : partialU D φe p = s * partialU A φ p)
    (hφr : bondiRadial D re φe p = s * bondiRadial A r φ p)
    (hφrr : bondiRadial D re (bondiRadial D re φe) p =
      s * bondiRadial A r (bondiRadial A r φ) p) :
    let Θ := bondiRadial A r (bondiRadial A r φ)
    let Ψ := fun z => bondiRadial D re (bondiRadial D re φe) z - s * Θ z
    let Pe := bondiSecondCoefficient Λ D Ωe re
    let Pb := bondiSecondCoefficient Λ A Ω r
    let F := fun z => bondiSecondSource Λ D Ωe re φe z - s * bondiSecondSource Λ A Ω r φ z
    let rhs := -Pe p * Ψ p + F p - s * (Pe p - Pb p) * Θ p
    rhs =
      (Λ / 2) * Model2.renormLapse A Ω r p * r p ^ 2 *
        s * (1 - s ^ 2) * (bondiRadial A r φ p) ^ 3 := by
  dsimp only
  simp only [bondiSecondCoefficient, bondiSecondSource, hr, hru, hγ, hφu, hφr, hφrr]
  ring

/-- An initial-ray point in the interior of the perturbation domain is
approached by perturbation points strictly before the background domain. -/
theorem initialEdge_interior_mem_closure_exterior
    {uIn v : ℝ} {D : Set (ℝ × ℝ)} (hp : (uIn, v) ∈ interior D) :
    (uIn, v) ∈ closure (D \ closure (b0D uIn)) := by
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hp)
  rw [Metric.mem_closure_iff]
  intro ε hε
  let t := min (δ / 2) (ε / 2)
  have ht : 0 < t := lt_min (by linarith) (by linarith)
  have hdist : dist (uIn - t, v) (uIn, v) = t := by
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_self, abs_zero,
      show uIn - t - uIn = -t by ring, abs_neg, abs_of_pos ht, max_eq_left ht.le]
  refine ⟨(uIn - t, v), ⟨hball ?_, ?_⟩, ?_⟩
  · rw [Metric.mem_ball, hdist]
    exact (min_le_left _ _).trans_lt (by linarith)
  · intro hc
    have hclosed : IsClosed {q : ℝ × ℝ | uIn ≤ q.1} :=
      isClosed_le continuous_const continuous_fst
    have hle : uIn ≤ uIn - t := closure_minimal (fun _ hq => hq.1) hclosed hc
    linarith
  · rw [dist_comm, hdist]
    exact (min_le_right _ _).trans_lt (by linarith)

/-- As the starting time approaches the terminal time from below, the strip
fits into any rectangle extending below the terminal matching corner. Its
initial matching point lies in the interior of that rectangle. -/
theorem firstStrip_eventually_in_corner_rectangle {c Λ ε a₀ v₀ : ℝ}
    (hΛ : Λ < 0) (hε : 0 < ε) (hd : 0 < (cEps c ε) ^ 2)
    (ha₀ : a₀ < uEps ε) (hv₀ : v₀ < vCurve (cEps c ε) Λ (uEps ε)) :
    let t := uEps ε
    let vc := vCurve (cEps c ε) Λ
    let D := Icc a₀ t ×ˢ Icc v₀ (vc t)
    ∀ᶠ a in 𝓝[<] t,
      RrChainC.firstStrip c Λ a ε ⊆ D ∧ (a, vc a) ∈ interior D := by
  intro t vc D
  have ht : t < 0 := uEps_neg hε
  have hc : Continuous vc := by
    have hformula : vc = fun x => -(Riid288.curveK (cEps c ε) Λ * |x| ^ ((cEps c ε) ^ 2 + 2)) :=
      funext (Riid288.vCurve_eq hd)
    rw [hformula]
    exact (continuous_const.mul ((Real.continuous_rpow_const (by positivity)).comp continuous_abs)).neg
  filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds ha₀), self_mem_nhdsWithin (s := Iio t),
    nhdsWithin_le_nhds (hc.continuousAt.eventually (Ioi_mem_nhds hv₀))] with a ha hₐ hv
  have haT : a < t := hₐ
  refine ⟨?_, ?_⟩
  · intro p hp
    have hpu : a ≤ p.1 ∧ p.1 ≤ t := ⟨hp.1.1, hp.1.2.1⟩
    have hpv : vc p.1 ≤ p.2 ∧ p.2 ≤ vc t := by
      simpa only [vc, t, Rrx294.epsilonSeam, Eps290.vCurveEps_eq_vCurve, cEps] using
        (show vCurveEps c Λ ε p.1 ≤ p.2 ∧ p.2 ≤ Rrx294.epsilonSeam c Λ ε from
          ⟨hp.1.2.2.1, hp.2⟩)
    have hv' := (o2Mj_curveMonotone hd hΛ).monotoneOn (haT.trans ht).le
      (hpu.2.trans ht.le) hpu.1
    exact ⟨⟨ha.le.trans hpu.1, hpu.2⟩, ⟨hv.le.trans (hv'.trans hpv.1), hpv.2⟩⟩
  · have hvT := o2Mj_curveMonotone hd hΛ (haT.trans ht).le ht.le haT
    change (a, vc a) ∈ interior (Icc a₀ t ×ˢ Icc v₀ (vc t))
    rw [interior_prod_eq, interior_Icc, interior_Icc]
    exact ⟨⟨ha, haT⟩, ⟨hv, hvT⟩⟩

/-- The whole first strip approaches the terminal corner uniformly as the
starting time approaches the terminal time for fixed epsilon. -/
theorem firstStrip_eventually_subset_nhds {c Λ ε : ℝ}
    (hΛ : Λ < 0) (hε : 0 < ε) (hd : 0 < (cEps c ε) ^ 2)
    {N : Set (ℝ × ℝ)}
    (hN : N ∈ 𝓝 (uEps ε, vCurve (cEps c ε) Λ (uEps ε))) :
    ∀ᶠ a in 𝓝[<] (uEps ε), RrChainC.firstStrip c Λ a ε ⊆ N := by
  let t := uEps ε
  let v := vCurve (cEps c ε) Λ t
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hN
  have hleft : t - δ / 2 < t := sub_lt_self _ (half_pos hδ)
  have hbot : v - δ / 2 < v := sub_lt_self _ (half_pos hδ)
  have hrect : Icc (t - δ / 2) t ×ˢ Icc (v - δ / 2) v ⊆ N := by
    intro p hp
    apply hball
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    constructor
    · rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩
    · rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩
  exact (firstStrip_eventually_in_corner_rectangle hΛ hε hd hleft hbot).mono
    (fun _ ha => ha.1.trans hrect)

end CriticalCollapse.Cond.O2D2
