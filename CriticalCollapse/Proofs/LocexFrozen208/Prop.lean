module

public import CriticalCollapse.Proofs.LocexFrozen208.Main

/-!
# LOCEX-PROP and the frozen Proposition 2.1, conditional on GG-SMR

`hSmr` is the GG-SMR finite-order conclusion stated verbatim (see `Main.lean`).
-/

@[expose] public section

namespace CriticalCollapse.LocexFrozen208

open Set Filter Topology Loc4 CentreExt SmallSet2.Unique CriticalCollapse.GtCt14
open scoped ContDiff

/-- Graph node LOCEX-PROP ( L.217-227, proof §2.8 L.439-462), conditional
on GG-SMR (premise `hSmr`, verbatim). Fix `Λ < 0` and `φΓ` smooth on an open set `U ∋ u_in`;
choose `ε₀ ∈ (0,1]` with `[u_in, u_in+ε₀] ⊆ U`; set `κ₂ = max(1, ‖φΓ‖_{C²([u_in,u_in+ε₀])})`,
`M̄ = 4(1+|Λ|+κ₂²)`, `δ_* = min(ε₀, δ₁₄(M̄), (2M̄)^{-1/2})`. Then `δ_* > 0` and for every
`v₀ ∈ (u_in, u_in+δ_*]` there is a smooth (every `C^k`, `k ≥ 2`) solution of
(wave φ)-(Ray v) on `D_{u_in,v₀}`, centre normalized with centre datum `φΓ` (Definition 2.4),
unique among the paper-class `C²` solutions with the same datum, with `r ≥ (v-u)/2` and
`m = 0` on `Γ`. -/
theorem locexProp_of_ggSmr
    (hSmr : ∀ (m : ℕ) (Λ t₀ δ κ₂ Mbar : ℝ) (F : ℝ → ℝ)
      (X : (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ)),
      2 ≤ m → Λ < 0 → 0 < δ → max 1 (fC2Norm t₀ δ F) ≤ κ₂ →
      4 * (1 + |Λ| + κ₂ ^ 2) ≤ Mbar →
      δ ≤ min 1 (min (delta14 Mbar) ((2 * Mbar) ^ (-(1 / 2 : ℝ)))) →
      ContDiffOn ℝ (m + 1 : ℕ) F (Icc t₀ (t₀ + δ)) → X ∈ classUJ Λ F t₀ δ →
      ContDiffOn ℝ (m + 1 : ℕ) X.1 (deltaJ t₀ δ) ∧ ContDiffOn ℝ m X.2.1 (deltaJ t₀ δ) ∧
        ContDiffOn ℝ m X.2.2 (deltaJ t₀ δ))
    {Λ uIn ε₀ κ₂ Mbar δstar : ℝ} {φΓ : ℝ → ℝ} {U : Set ℝ}
    (hΛ : Λ < 0) (hU : IsOpen U) (huU : uIn ∈ U) (hφ : ContDiffOn ℝ ∞ φΓ U)
    (hε₀ : 0 < ε₀) (hε₁ : ε₀ ≤ 1) (hεU : Icc uIn (uIn + ε₀) ⊆ U)
    (hκ : κ₂ = max 1 (fC2Norm uIn ε₀ φΓ)) (hM : Mbar = 4 * (1 + |Λ| + κ₂ ^ 2))
    (hδ : δstar = min ε₀ (min (delta14 Mbar) ((2 * Mbar) ^ (-(1 / 2 : ℝ))))) :
    0 < δstar ∧
    ∀ v₀ : ℝ, uIn < v₀ → v₀ ≤ uIn + δstar →
      ∃ Ω2 r φ : ℝ × ℝ → ℝ,
        (∀ k : ℕ, 2 ≤ k → IsDoubleNullSolution k Λ (centerTriangle uIn v₀) Ω2 r φ) ∧
        HasCenterData (centerTriangle uIn v₀) φΓ Ω2 r φ ∧
        (∀ Y : LocexU203.PaperCentreSolution Λ uIn v₀ φΓ,
          EqOn Y.lapse Ω2 (centerTriangle uIn v₀) ∧
          EqOn Y.radius r (centerTriangle uIn v₀) ∧
          EqOn Y.scalar φ (centerTriangle uIn v₀)) ∧
        (∀ p ∈ centerTriangle uIn v₀, (p.2 - p.1) / 2 ≤ r p) ∧
        (∀ t ∈ Icc uIn v₀, hawkingMass Λ (centerTriangle uIn v₀) Ω2 r (t, t) = 0) := by
  have _ := huU
  have hκ1 : 1 ≤ κ₂ := hκ ▸ le_max_left _ _
  have hM4 : 4 ≤ Mbar := by rw [hM]; nlinarith [abs_nonneg Λ]
  have h14 : 0 < delta14 Mbar := (delta14_properties hM4 le_rfl).1
  have hrp : 0 < (2 * Mbar) ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos (by linarith) _
  have hδpos : 0 < δstar := by rw [hδ]; exact lt_min hε₀ (lt_min h14 hrp)
  refine ⟨hδpos, fun v₀ hv₀ hv₁ => ?_⟩
  obtain ⟨δ', rfl⟩ : ∃ δ', v₀ = uIn + δ' := ⟨v₀ - uIn, by ring⟩
  have hδ' : 0 < δ' := by linarith
  have hδ'δ : δ' ≤ δstar := by linarith
  have hδε : δstar ≤ ε₀ := hδ ▸ min_le_left _ _
  have hinf : ∀ k : ℕ, ((k : ℕ) : WithTop ℕ∞) ≤ ∞ := fun k => by exact_mod_cast le_top
  have hF2ε : ContDiffOn ℝ 2 φΓ (Icc uIn (uIn + ε₀)) :=
    (hφ.mono hεU).of_le (by exact_mod_cast hinf 2)
  have hFat : ∀ t ∈ Icc uIn (uIn + δ'), ContDiffAt ℝ ∞ φΓ t := fun t ht =>
    hφ.contDiffAt (hU.mem_nhds (hεU ⟨ht.1, by linarith [ht.2]⟩))
  have hκ' : max 1 (fC2Norm uIn δ' φΓ) ≤ κ₂ := by
    rw [hκ]
    exact max_le_max le_rfl (fC2Norm_mono hδ' (hδ'δ.trans hδε) hF2ε)
  have hδM : δ' ≤ min 1 (min (delta14 Mbar) ((2 * Mbar) ^ (-(1 / 2 : ℝ)))) := by
    have h1 : δstar ≤ min (delta14 Mbar) ((2 * Mbar) ^ (-(1 / 2 : ℝ))) := hδ ▸ min_le_right _ _
    exact le_min (by linarith) (hδ'δ.trans h1)
  exact locexProp_core_of_ggSmr hSmr hΛ hδ' hFat hκ' hM.ge hδM

/-- Graph node P:local-existence-at-center-proposition (paper Proposition 2.1, L.826-829;
proof sketch L.830-857, assembled by LOCEX-PROP), conditional on GG-SMR (premise `hSmr`,
verbatim). The conclusion is the frozen statement of `CriticalCollapse.localExistenceAtCenter`
(`formalization/CriticalCollapse/Section2/LocalExistenceAtCenter.lean`), verbatim. -/
theorem localExistenceAtCenter_of_ggSmr
    (hSmr : ∀ (m : ℕ) (Λ t₀ δ κ₂ Mbar : ℝ) (F : ℝ → ℝ)
      (X : (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ)),
      2 ≤ m → Λ < 0 → 0 < δ → max 1 (fC2Norm t₀ δ F) ≤ κ₂ →
      4 * (1 + |Λ| + κ₂ ^ 2) ≤ Mbar →
      δ ≤ min 1 (min (delta14 Mbar) ((2 * Mbar) ^ (-(1 / 2 : ℝ)))) →
      ContDiffOn ℝ (m + 1 : ℕ) F (Icc t₀ (t₀ + δ)) → X ∈ classUJ Λ F t₀ δ →
      ContDiffOn ℝ (m + 1 : ℕ) X.1 (deltaJ t₀ δ) ∧ ContDiffOn ℝ m X.2.1 (deltaJ t₀ δ) ∧
        ContDiffOn ℝ m X.2.2 (deltaJ t₀ δ))
    (Λ : ℝ) (hΛ : Λ < 0) (uIn : ℝ) (φΓ : ℝ → ℝ)
    (hφΓ : ∃ U ∈ 𝓝 uIn, ContDiffOn ℝ ∞ φΓ U) :
    ∃ δ > 0, ∀ v₀ ∈ Set.Ioo uIn (uIn + δ),
      ∃ Ω2 r φ : ℝ × ℝ → ℝ,
        (∀ k : ℕ, 2 ≤ k → IsDoubleNullSolution k Λ (centerTriangle uIn v₀) Ω2 r φ) ∧
        HasCenterData (centerTriangle uIn v₀) φΓ Ω2 r φ ∧
        ∀ Ω2' r' φ' : ℝ × ℝ → ℝ,
          (∀ k : ℕ, 2 ≤ k → IsDoubleNullSolution k Λ (centerTriangle uIn v₀) Ω2' r' φ') →
          HasCenterData (centerTriangle uIn v₀) φΓ Ω2' r' φ' →
            Set.EqOn Ω2' Ω2 (centerTriangle uIn v₀) ∧ Set.EqOn r' r (centerTriangle uIn v₀) ∧
              Set.EqOn φ' φ (centerTriangle uIn v₀) := by
  obtain ⟨U, hU, hφ⟩ := hφΓ
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hU
  set ε₀ := min 1 (ε / 2) with hε₀def
  have hε₀ : 0 < ε₀ := lt_min one_pos (by linarith)
  have hε₀1 : ε₀ ≤ 1 := min_le_left _ _
  have hε₀ε : ε₀ ≤ ε / 2 := min_le_right _ _
  have hIcc : Icc uIn (uIn + ε₀) ⊆ Metric.ball uIn ε := by
    intro t ht
    rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (by linarith [ht.1])]
    linarith [ht.2]
  obtain ⟨hδpos, hmain⟩ := locexProp_of_ggSmr hSmr (U := Metric.ball uIn ε) hΛ Metric.isOpen_ball
    (Metric.mem_ball_self hε) (hφ.mono hball) hε₀ hε₀1 hIcc rfl rfl rfl
  refine ⟨_, hδpos, fun v₀ hv₀ => ?_⟩
  obtain ⟨Ω2, r, φ, hsol, hcd, huniq, -, -⟩ := hmain v₀ hv₀.1 hv₀.2.le
  refine ⟨Ω2, r, φ, hsol, hcd, fun Ω2' r' φ' hsol' hcd' => ?_⟩
  have hsm : ∀ u : ℝ, (u, u) ∈ centerTriangle uIn v₀ → ContDiffAt ℝ ∞ φΓ u := fun u hu =>
    (hφ.mono hball).contDiffAt (Metric.isOpen_ball.mem_nhds (hIcc ⟨hu.1, by
      have h1 := hu.2.2
      have h2 := hv₀.2
      have h3 : min ε₀ (min (delta14 (4 * (1 + |Λ| + max 1 (fC2Norm uIn ε₀ φΓ) ^ 2)))
          ((2 * (4 * (1 + |Λ| + max 1 (fC2Norm uIn ε₀ φΓ) ^ 2))) ^ (-(1 / 2 : ℝ)))) ≤ ε₀ :=
        min_le_left _ _
      linarith⟩))
  let Y : LocexU203.PaperCentreSolution Λ uIn v₀ φΓ :=
    { lapse := Ω2'
      radius := r'
      scalar := φ'
      wave := GT03.IsDoubleNullWaveSystem.of_isDoubleNullSolution (hsol' 2 le_rfl)
      normalized := isCenterNormalized_of_hasCenterData hcd'
      data := model2HasCenterData_of_hasCenterData hcd' hsm }
  exact huniq Y

end CriticalCollapse.LocexFrozen208
