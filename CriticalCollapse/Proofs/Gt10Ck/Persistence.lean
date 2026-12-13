module

public import CriticalCollapse.Proofs.Gt10Ck.FixedPoint

@[expose] public section

namespace CriticalCollapse.Gt10Ck

open Set Goursat GGGou2

/-- The full conclusion of GT-10(iv), GENERAL-THEORY L.352-365 and
GTCONT-GAPS L.84-89, L.182-185. Regularity is classical `ContDiffOn` on
the same closed rectangle, with frozen within-domain partials. The identities
include every mixed word and both pure Volterra equations, through order `k`
for all components and through order `k+1` for the radius. -/
def HasCkPersistence (Λ u₀ u₁ v₀ v₁ : ℝ) (k : ℕ)
    (X : ℝ × ℝ → ℝ × ℝ × ℝ) : Prop :=
  let Q := uIcc u₀ u₁ ×ˢ uIcc v₀ v₁
  let F := fun p => waveF Λ (X p) (vectorU Q X p) (vectorV Q X p)
  ContDiffOn ℝ k X Q ∧
    ContDiffOn ℝ (k + 1 : ℕ) (fun p => (X p).1) Q ∧
    ContDiffOn ℝ k (fun p => Real.exp (X p).2.1) Q ∧
    (∀ p ∈ Q, 0 < Real.exp (X p).2.1) ∧
    (∀ L : (ℝ × ℝ × ℝ) →L[ℝ] ℝ,
      GoursatIdentities u₀ u₁ v₀ v₁ k (fun p => L (X p)) (fun p => L (F p))) ∧
    GoursatIdentities u₀ u₁ v₀ v₁ (k + 1) (fun p => (X p).1)
      (fun p => Λ / 2 * Real.exp (X p).2.1 * (X p).1)

/-- Graph node GT-10#ck-persistence (GENERAL-THEORY L.352-365;
GTCONT-GAPS L.182-185): the C¹ fixed point delivered by GT-10(i)-(iii),
with the source edge orders and positive radius bound, has the full C^k
conclusion and the extra radius order on the original rectangle. The
hypotheses `hC1`, `hder`, `hfix` are conclusions of the landed contraction
step; its integral-system hypotheses are derived here, not added. -/
theorem gt10_ckPersistence {Λ r₀ u₀ u₁ v₀ v₁ : ℝ}
    {XB XB' XL XL' : ℝ → ℝ × ℝ × ℝ}
    {Y : ℝ × ℝ → (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)}
    (hu : u₀ ≠ u₁) (hv : v₀ ≠ v₁) (hr₀ : 0 < r₀)
    (hcorner : XB u₀ = XL v₀)
    (hC1 : ContDiffOn ℝ 1 (fun p => (Y p).1) (uIcc u₀ u₁ ×ˢ uIcc v₀ v₁))
    (hder : ∀ p ∈ uIcc u₀ u₁ ×ˢ uIcc v₀ v₁,
      HasFDerivWithinAt (fun q => (Y q).1) (dUV (Y p).2.1 (Y p).2.2)
        (uIcc u₀ u₁ ×ˢ uIcc v₀ v₁) p)
    (hfix : ∀ p ∈ uIcc u₀ u₁ ×ˢ uIcc v₀ v₁,
      goursatMap u₀ v₀ XB XB' XL XL' (waveG Λ) Y p = Y p)
    (hr : ∀ p ∈ uIcc u₀ u₁ ×ˢ uIcc v₀ v₁, r₀ ≤ (Y p).1.1)
    (k : ℕ) (hk : 2 ≤ k)
    (hXB : ContDiffOn ℝ k XB (uIcc u₀ u₁))
    (hXL : ContDiffOn ℝ k XL (uIcc v₀ v₁))
    (hrB : ContDiffOn ℝ (k + 1 : ℕ) (fun u => (XB u).1) (uIcc u₀ u₁))
    (hrL : ContDiffOn ℝ (k + 1 : ℕ) (fun v => (XL v).1) (uIcc v₀ v₁)) :
    HasCkPersistence Λ u₀ u₁ v₀ v₁ k (fun p => (Y p).1) := by
  have hsol := integralWaveSolution_of_fixedPoint hu hv hC1 hder hfix
  have hB : EqOn (fun u => (Y (u, v₀)).1) XB (uIcc u₀ u₁) := by
    intro u hu'
    have h := congrArg (fun z => z.1) (hfix (u, v₀) ⟨hu', left_mem_uIcc⟩)
    simpa only [goursatMap, intervalIntegral.integral_same, intervalIntegral.integral_zero,
      add_zero, add_sub_cancel_right] using h.symm
  have hL : EqOn (fun v => (Y (u₀, v)).1) XL (uIcc v₀ v₁) := by
    intro v hv'
    have h := congrArg (fun z => z.1) (hfix (u₀, v) ⟨left_mem_uIcc, hv'⟩)
    simpa only [goursatMap, intervalIntegral.integral_same, add_zero,
      hcorner, add_sub_cancel_left] using h.symm
  exact ggGou_full hu hv hsol (fun p hp => hr₀.trans_le (hr p hp)) k hk
    (hXB.congr hB) (hXL.congr hL)
    (hrB.congr (fun u hu' => congrArg Prod.fst (hB hu')))
    (hrL.congr (fun v hv' => congrArg Prod.fst (hL hv')))

/-- Graph node GT-10#ck-persistence (GENERAL-THEORY L.307, L.350-365;
GTCONT-GAPS L.182-185): compose the landed contraction theorem with the
persistence theorem. The fixed point, its data, its radius bound and every
regularity/identity conclusion hold at exactly the landed `aStarGT10`, whose
arguments contain no `k`. Higher data norms do not enter the width. -/
theorem gt10_ckPersistence_exists {Λ Λbar r₀ b D u₀ u₁ v₀ v₁ : ℝ}
    {XB XB' XL XL' : ℝ → ℝ × ℝ × ℝ}
    (hu : u₀ ≠ u₁) (hv : v₀ ≠ v₁)
    (hΛ : |Λ| ≤ Λbar) (hr₀ : 0 < r₀) (hD : 0 ≤ D)
    (hdat : GoursatData u₀ u₁ v₀ v₁ XB XB' XL XL' D)
    (hXLbound : ∀ v ∈ uIcc v₀ v₁, ‖XL v‖ ≤ D)
    (hXL'bound : ∀ v ∈ uIcc v₀ v₁, ‖XL' v‖ ≤ D)
    (hrdata : ∀ v ∈ uIcc v₀ v₁, 2 * r₀ ≤ (XL v).1)
    (hb : |v₁ - v₀| ≤ b)
    (ha : |u₁ - u₀| ≤ aStarGT10 Λbar r₀ b D)
    (k : ℕ) (hk : 2 ≤ k)
    (hXB : ContDiffOn ℝ k XB (uIcc u₀ u₁))
    (hXL : ContDiffOn ℝ k XL (uIcc v₀ v₁))
    (hrB : ContDiffOn ℝ (k + 1 : ℕ) (fun u => (XB u).1) (uIcc u₀ u₁))
    (hrL : ContDiffOn ℝ (k + 1 : ℕ) (fun v => (XL v).1) (uIcc v₀ v₁)) :
    ∃ Y : ℝ × ℝ → (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ),
      Continuous Y ∧
      InGoursatBall u₀ u₁ v₀ v₁ XL XL' (min 1 r₀) (gL (gt10K Λbar r₀ D))
        (gM (gt10K Λbar r₀ D) D b) Y ∧
      (∀ p ∈ uIcc u₀ u₁ ×ˢ uIcc v₀ v₁,
        goursatMap u₀ v₀ XB XB' XL XL' (waveG Λ) Y p = Y p) ∧
      (∀ v ∈ uIcc v₀ v₁, (Y (u₀, v)).1 = XL v ∧ (Y (u₀, v)).2.2 = XL' v) ∧
      (∀ u ∈ uIcc u₀ u₁, (Y (u, v₀)).1 = XB u ∧ (Y (u, v₀)).2.1 = XB' u) ∧
      (∀ p ∈ uIcc u₀ u₁ ×ˢ uIcc v₀ v₁, r₀ ≤ (Y p).1.1) ∧
      HasCkPersistence Λ u₀ u₁ v₀ v₁ k (fun p => (Y p).1) := by
  obtain ⟨Y, hYc, hball, hfix, _, hC1, hder, _, _, hL, hB, hr⟩ :=
    (gt10_bieleckiContraction hΛ hr₀ hD hdat hXLbound hXL'bound hrdata hb ha).2.2
  exact ⟨Y, hYc, hball, hfix, hL, hB, hr,
    gt10_ckPersistence hu hv hr₀ hdat.corner hC1 hder hfix hr k hk hXB hXL hrB hrL⟩

/-- Graph node GT-10#ck-persistence (GENERAL-THEORY L.307, L.350-365;
GTCONT-GAPS L.182-185): one C¹ fixed point, chosen before `k`, satisfies
persistence at every order supplied by its data. The admissible width is the
landed `aStarGT10 Λbar r₀ b D`, fixed before `k` and all higher data norms. -/
theorem gt10_ckPersistence_uniform {Λ Λbar r₀ b D u₀ u₁ v₀ v₁ : ℝ}
    {XB XB' XL XL' : ℝ → ℝ × ℝ × ℝ}
    (hu : u₀ ≠ u₁) (hv : v₀ ≠ v₁)
    (hΛ : |Λ| ≤ Λbar) (hr₀ : 0 < r₀) (hD : 0 ≤ D)
    (hdat : GoursatData u₀ u₁ v₀ v₁ XB XB' XL XL' D)
    (hXLbound : ∀ v ∈ uIcc v₀ v₁, ‖XL v‖ ≤ D)
    (hXL'bound : ∀ v ∈ uIcc v₀ v₁, ‖XL' v‖ ≤ D)
    (hrdata : ∀ v ∈ uIcc v₀ v₁, 2 * r₀ ≤ (XL v).1)
    (hb : |v₁ - v₀| ≤ b)
    (ha : |u₁ - u₀| ≤ aStarGT10 Λbar r₀ b D) :
    ∃ Y : ℝ × ℝ → (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ),
      Continuous Y ∧
      (∀ p ∈ uIcc u₀ u₁ ×ˢ uIcc v₀ v₁,
        goursatMap u₀ v₀ XB XB' XL XL' (waveG Λ) Y p = Y p) ∧
      (∀ v ∈ uIcc v₀ v₁, (Y (u₀, v)).1 = XL v) ∧
      (∀ u ∈ uIcc u₀ u₁, (Y (u, v₀)).1 = XB u) ∧
      (∀ p ∈ uIcc u₀ u₁ ×ˢ uIcc v₀ v₁, r₀ ≤ (Y p).1.1) ∧
      ∀ k : ℕ, 2 ≤ k →
        ContDiffOn ℝ k XB (uIcc u₀ u₁) →
        ContDiffOn ℝ k XL (uIcc v₀ v₁) →
        ContDiffOn ℝ (k + 1 : ℕ) (fun u => (XB u).1) (uIcc u₀ u₁) →
        ContDiffOn ℝ (k + 1 : ℕ) (fun v => (XL v).1) (uIcc v₀ v₁) →
        HasCkPersistence Λ u₀ u₁ v₀ v₁ k (fun p => (Y p).1) := by
  obtain ⟨Y, hYc, _, hfix, _, hC1, hder, _, _, hL, hB, hr⟩ :=
    (gt10_bieleckiContraction hΛ hr₀ hD hdat hXLbound hXL'bound hrdata hb ha).2.2
  exact ⟨Y, hYc, hfix, fun v hv' => (hL v hv').1, fun u hu' => (hB u hu').1, hr,
    fun k hk hXB hXL hrB hrL =>
      gt10_ckPersistence hu hv hr₀ hdat.corner hC1 hder hfix hr k hk hXB hXL hrB hrL⟩

end CriticalCollapse.Gt10Ck
