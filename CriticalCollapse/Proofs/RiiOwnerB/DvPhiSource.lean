module

public import CriticalCollapse.Proofs.RiiOwnerB.C0Source
public import CriticalCollapse.Proofs.RiiOwnerB.SourceChartSolution
public import CriticalCollapse.Proofs.RiiOwnerB.SourceTransport
public import CriticalCollapse.Proofs.RiiOwnerB.ScalarPointwise
public import CriticalCollapse.Proofs.RiiOwnerB.CurvePowers
public import CriticalCollapse.Proofs.RiiOwnerB.ScalarCurveTrace

@[expose] public section

namespace CriticalCollapse.RiiOwnerB

open Set MeasureTheory

/-- Graph node RII-DVPHI-B (RII-MAIN-GAPS §5.4): the actual two-term scalar
bound follows from the full C0B and DUPHI predecessor conclusions and the full
curve datum. All source chart, trace, integrand and curve-comparison inputs
are discharged. The coefficient precedes signs, fields and points. -/
theorem riiDvphiB_of_inputs (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0)
    (A : ℝ) (hA : 0 < A) (C₀ P₀ : ℝ) (hC₀ : 0 < C₀) (hP₀ : 0 < P₀) :
    ∃ C > 0, ∀ c : ℝ, c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n) →
      ∀ uIn ∈ Ico (-1 : ℝ) 0, ∀ Ω2 r φ : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 2 Λ (regionII c Λ uIn) Ω2 r φ →
      HasCurveCData c Λ uIn (regionII c Λ uIn) A Ω2 r φ →
      let P := regionIIV n c Λ uIn
      let w := Eiib299.chartW n
      let R : ℝ × ℝ → ℝ := fun p => r (w p)
      let O : ℝ × ℝ → ℝ := fun p =>
        (2 * (n : ℝ) * |p.2| ^ (2 * (n : ℝ) - 1)) * Ω2 (w p)
      let Φ : ℝ × ℝ → ℝ := fun p => φ (w p)
      (hRiiC0B : (∀ p ∈ P,
        (|p.1| / 4 ≤ R p ∧ R p ≤ |p.1| ∧ 0 < R p) ∧
        (C₀⁻¹ * (|p.1| ^ (2 : ℕ) + |p.2| ^ (2 * (n : ℝ) - 1) * |p.1| ^ (-c ^ 2))⁻¹ ≤
            O p / partialV P R p ∧
          O p / partialV P R p ≤ C₀ *
            (|p.1| ^ (2 : ℕ) + |p.2| ^ (2 * (n : ℝ) - 1) * |p.1| ^ (-c ^ 2))⁻¹) ∧
        (C₀⁻¹ * (|p.1| ^ (c ^ 2 + 2) + |p.2| ^ (2 * (n : ℝ) - 1)) ≤ partialV P R p ∧
          partialV P R p ≤ C₀ * (|p.1| ^ (c ^ 2 + 2) + |p.2| ^ (2 * (n : ℝ) - 1))) ∧
        (C₀⁻¹ * |p.1| ^ (c ^ 2) ≤ O p ∧ O p ≤ C₀ * |p.1| ^ (c ^ 2)) ∧
        |partialU P R p + 1 / 2| ≤ C₀ * |p.1| ^ (2 : ℕ) ∧
        |partialU P (partialV P R) p| ≤ C₀ * |p.1| ^ (c ^ 2 + 1)) ∧
      ∃ R₀ U₀ : ℝ × ℝ → ℝ,
        ContinuousOn R₀ (P ∪ coneC0Minus uIn) ∧ EqOn R₀ R P ∧
        ContinuousOn U₀ (P ∪ coneC0Minus uIn) ∧ EqOn U₀ (partialU P R) P ∧
        ∀ p ∈ P ∪ coneC0Minus uIn,
          |p.1| / 4 ≤ R₀ p ∧ R₀ p ≤ |p.1| ∧ 0 < R₀ p ∧
          |U₀ p + 1 / 2| ≤ C₀ * |p.1| ^ (2 : ℕ)) →
      (hRiiDuphi :
        0 < P₀ ∧
        (∀ p ∈ P, |partialU P Φ p - c / (|p.1|)| ≤ P₀ * |p.1| ^ (1 - alphaC c)) ∧
        ∃ F : ℝ × ℝ → ℝ,
          ContinuousOn F (P ∪ coneC0Minus uIn) ∧ EqOn F (partialU P Φ) P ∧
          ∀ p ∈ coneC0Minus uIn, |F p - c / (|p.1|)| ≤ P₀ * |p.1| ^ (1 - alphaC c)) →
      ∀ p ∈ P, |partialV P Φ p| ≤
        C * (|p.2| ^ ((n : ℝ) - 1) * |p.1| ^ (-(1 / 2) : ℝ) + |p.1| ^ (c ^ 2 + 1)) := by
  let q := (2 * (n : ℝ) - 1) / (2 * n)
  let K := (4 : ℝ) ^ (-2 - 1 / (2 * q)) * |Λ| ^ (1 / q)
  let L := Real.sqrt K
  let G := C₀ * (1 + P₀)
  let T := 2 * (n : ℝ) * (1 + A * L)
  let B := T + G / (q + 3 / 2) + 2 * G * L
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hq : 0 < q := div_pos (by linarith) (by positivity)
  have hK : 0 < K := by dsimp [K]; exact mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (Real.rpow_pos_of_pos (abs_pos.mpr hΛ.ne) _)
  have hL : 0 < L := Real.sqrt_pos.mpr hK
  have hG : 0 < G := by dsimp [G]; positivity
  have hT : 0 < T := by dsimp [T]; positivity
  have hB : 0 < B := by dsimp [B]; positivity
  refine ⟨2 * B, by positivity, ?_⟩
  intro c hc uIn huIn Ω2 r φ hsol hdata P w R O Φ hRiiC0B hRiiDuphi
  have hn1 : 1 ≤ n := by omega
  have hcq : c ^ 2 = q := hc
  have hα := SmallB151.two_sub_alphaC_mem n hn c hc
  have hcn : |c| ≤ 1 := by
    have hcs : c ^ 2 < 1 := by rw [hc]; exact (div_lt_one (by positivity)).2 (by linarith)
    exact (abs_le.mpr ⟨by nlinarith, by nlinarith⟩)
  have hgeom : Riid288.curveK c Λ = K := by
    simp only [Riid288.curveK, zC, hcq, K]
  have hneg : ∀ p ∈ P, p.2 < 0 := fun p hp =>
    ((SmallB151.regionIIV_iff hn1 c Λ uIn p).1 hp).2.2.2
  have hmap : MapsTo w P (regionII c Λ uIn) := by
    intro p hp
    rcases hp with ⟨z, hz, rfl⟩
    simpa only [w, Eiib299.chartW, SmallB151.negPow_coordV hn1 hz.2.2.2.le] using hz
  have hchart := regionII_source_chart_solution hn1 2 hsol
  have hrad := fun p hp => (hRiiC0B.1 p hp).1
  have hX (p : ℝ × ℝ) (hp : p ∈ P) : 0 < |p.1| ∧ |p.1| ≤ 1 := by
    have H := (SmallB151.regionIIV_iff hn1 c Λ uIn p).1 hp
    refine ⟨abs_pos.mpr H.2.1.ne, ?_⟩
    rw [abs_of_neg H.2.1]
    linarith [H.1, huIn.1]
  have hdu (p : ℝ × ℝ) (hp : p ∈ P) : |partialU P Φ p| ≤ (1 + P₀) * |p.1| ^ (-1 : ℝ) :=
    duPhi_bound_of_asymptotic (hX p hp).1 (hX p hp).2 hcn (by linarith [hα.1]) hP₀.le
      (hRiiDuphi.2.1 p hp)
  have heN : ((2 * n : ℕ) : ℝ) = 2 * (n : ℝ) := by push_cast; rfl
  have heJ : ((2 * n - 1 : ℕ) : ℝ) = 2 * (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ 2 * n)]; push_cast; rfl
  intro p hp
  let a := uCurve c Λ (-|p.2| ^ (2 * n))
  have hhor := regionIIV_horizontal hn hc hΛ (u := p.1) (V := p.2) hp
  have haP : (a, p.2) ∈ P := hhor.2 _ ⟨hhor.1, le_rfl⟩
  have ha : a < 0 := ((SmallB151.regionIIV_iff hn1 c Λ uIn (a, p.2)).1 haP).2.1
  have hY : 0 < |p.2| := abs_pos.mpr (hneg p hp).ne
  have hm : 0 < |a| := abs_pos.mpr ha.ne
  have hm1 : |a| ≤ 1 := (hX _ haP).2
  have hcurve : |p.2| ^ (n : ℝ) * |a| ^ (-(1 / 2) : ℝ) ≤ L := by
    apply (curve_sqrt_power_control hY hm hm1 hK hq.le _).2
    simpa only [hcq, hgeom, a] using matching_curve_power hn hc hΛ hp
  have hrawneg : -|p.2| ^ (2 * n) < 0 := neg_neg_of_pos (pow_pos hY _)
  have hcpos : 0 < c ^ 2 := hcq ▸ hq
  have hva : vCurve c Λ a = -|p.2| ^ (2 * n) := Riid288.vCurve_uCurve hcpos hΛ hrawneg
  have hacurve : w (a, p.2) ∈ curveC c Λ uIn := by
    apply Riid288.mem_curveC_iff_vCurve.2
    exact ⟨⟨(hmap haP).1, ha⟩, hva.symm⟩
  have htrace : |Real.sqrt (R (a, p.2)) * partialV P Φ (a, p.2)| ≤ T * |p.2| ^ ((n : ℝ) - 1) := by
    have hd := (chart_partials (regionIIV_calculus hn hc hΛ).1 hneg hmap
      (hsol.2.2.2.2.1.differentiableOn (by norm_num)) haP).2
    rw [show partialV P Φ (a, p.2) =
      2 * (n : ℝ) * |p.2| ^ (2 * (n : ℝ) - 1) * partialV (regionII c Λ uIn) φ (w (a, p.2)) by
        simpa only [← heJ, Real.rpow_natCast] using hd]
    apply weighted_scalar_curve_trace (c := c) (A := A) (α := alphaC c) (N := (n : ℝ)) (K := L)
      hY hm hm1 (hrad _ haP).2.1 hcn
      (by linarith [hα.1]) hA.le (by positivity) _ hcurve
    have HD := (hdata _ hacurve).2.2.1
    have hvabs : |- |p.2| ^ (2 * n)| = |p.2| ^ (2 * (n : ℝ)) := by
      rw [abs_neg, abs_of_nonneg (pow_nonneg (abs_nonneg _) _), ← heN, Real.rpow_natCast]
    have huv : a * (-|p.2| ^ (2 * n)) = |a| * |p.2| ^ (2 * (n : ℝ)) := by
      rw [abs_of_neg ha, ← heN, Real.rpow_natCast]
      ring
    change |partialV (regionII c Λ uIn) φ (w (a, p.2)) -
      c / (|- |p.2| ^ (2 * n)| + Real.sqrt (a * (-|p.2| ^ (2 * n))))| ≤ A * |a| ^ (1 - alphaC c) at HD
    rw [hvabs, huv] at HD
    exact HD
  have htransport := (regionII_transport_formulas hn hc hΛ _ _ _ hchart
    (fun p hp => (hrad p hp).2.2) hp).1
  have hweighted := dvPhi_weighted_firstBound hhor.1 ha hY (sq_nonneg c) hT.le hG.le hL.le
    htransport htrace (fun t ht => by
      have htP := hhor.2 t ht
      have H := hRiiC0B.1 (t, p.2) htP
      have hrv : |partialV P R (t, p.2)| ≤ C₀ *
          (|t| ^ (c ^ 2 + 2) + |p.2| ^ (2 * (n : ℝ) - 1)) := by
        have hx := (hX _ htP).1
        have hrvpos : 0 < partialV P R (t, p.2) :=
          (by positivity : 0 < C₀⁻¹ * (|t| ^ (c ^ 2 + 2) + |p.2| ^ (2 * (n : ℝ) - 1))).trans_le H.2.2.1.1
        rw [abs_of_pos hrvpos]
        exact H.2.2.1.2
      have Hbound := dvPhi_integrand_bound (hX _ htP).1 hY H.1.1 hC₀.le hrv (hdu _ htP)
      have htneg : t < 0 := ((SmallB151.regionIIV_iff hn1 c Λ uIn (t, p.2)).1 htP).2.1
      simpa only [abs_of_neg htneg] using Hbound) hcurve
  have hweighted' : |Real.sqrt (R p) * partialV P Φ p| ≤
      B * (|p.2| ^ ((n : ℝ) - 1) + |p.1| ^ (c ^ 2 + 3 / 2)) := by
    simpa only [B, G, T, L, hcq] using hweighted
  exact dvPhi_unweight (hX p hp).1 hY (hrad p hp).1 hB.le hweighted'

end CriticalCollapse.RiiOwnerB
