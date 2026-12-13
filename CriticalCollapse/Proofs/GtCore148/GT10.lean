module

public import CriticalCollapse.Proofs.GtCore148.GoursatEdges

@[expose] public section
namespace CriticalCollapse.GtCore148
open Set Goursat GGGou2 Gt10Ck

/-- Graph node GT-10: the Goursat solution
is a full classical solution on the original rectangle, takes the prescribed
data, has r≥r₀, and is unique among all full solutions with those data and radius
bound. The explicit width is independent of k and all higher data norms. -/
theorem gt10 {Λ Λbar r₀ b D u₀ u₁ v₀ v₁ : ℝ}
    {XB XB' XL XL' : ℝ → ℝ × ℝ × ℝ}
    (hu : u₀ ≠ u₁) (hv : v₀ ≠ v₁)
    (hΛ : |Λ| ≤ Λbar) (hr₀ : 0 < r₀) (hD : 0 ≤ D)
    (hdat : GoursatData u₀ u₁ v₀ v₁ XB XB' XL XL' D)
    (hXLbound : ∀ v ∈ uIcc v₀ v₁, ‖XL v‖ ≤ D)
    (hXL'bound : ∀ v ∈ uIcc v₀ v₁, ‖XL' v‖ ≤ D)
    (hrdata : ∀ v ∈ uIcc v₀ v₁, 2*r₀ ≤ (XL v).1)
    (hb : |v₁-v₀| ≤ b) (ha : |u₁-u₀| ≤ aStarGT10 Λbar r₀ b D)
    (k : ℕ) (hk : 2 ≤ k)
    (hXB : ContDiffOn ℝ k XB (uIcc u₀ u₁))
    (hXL : ContDiffOn ℝ k XL (uIcc v₀ v₁))
    (hrB : ContDiffOn ℝ (k+1 : ℕ) (fun u => (XB u).1) (uIcc u₀ u₁))
    (hrL : ContDiffOn ℝ (k+1 : ℕ) (fun v => (XL v).1) (uIcc v₀ v₁))
    (hRayB : ∀ u ∈ uIcc u₀ u₁, edgeRay (uIcc u₀ u₁) XB u = 0)
    (hRayL : ∀ v ∈ uIcc v₀ v₁, edgeRay (uIcc v₀ v₁) XL v = 0) :
    ∃ X : ℝ × ℝ → ℝ × ℝ × ℝ,
      IsDoubleNullSolution k Λ (uIcc u₀ u₁ ×ˢ uIcc v₀ v₁)
        (fun p => Real.exp (X p).2.1) (fun p => (X p).1) (fun p => (X p).2.2) ∧
      (∀ p ∈ uIcc u₀ u₁ ×ˢ uIcc v₀ v₁, r₀ ≤ (X p).1) ∧
      (∀ v ∈ uIcc v₀ v₁, X (u₀,v) = XL v) ∧
      (∀ u ∈ uIcc u₀ u₁, X (u,v₀) = XB u) ∧
      ∀ Ω r φ : ℝ × ℝ → ℝ,
        IsDoubleNullSolution k Λ (uIcc u₀ u₁ ×ˢ uIcc v₀ v₁) Ω r φ →
        (∀ p ∈ uIcc u₀ u₁ ×ˢ uIcc v₀ v₁, r₀ ≤ r p) →
        (∀ v ∈ uIcc v₀ v₁, Ω (u₀,v) = Real.exp (XL v).2.1 ∧
          r (u₀,v) = (XL v).1 ∧ φ (u₀,v) = (XL v).2.2) →
        (∀ u ∈ uIcc u₀ u₁, Ω (u,v₀) = Real.exp (XB u).2.1 ∧
          r (u,v₀) = (XB u).1 ∧ φ (u,v₀) = (XB u).2.2) →
        ∀ p ∈ uIcc u₀ u₁ ×ˢ uIcc v₀ v₁,
          Ω p = Real.exp (X p).2.1 ∧ r p = (X p).1 ∧ φ p = (X p).2.2 := by
  obtain ⟨Y,-,-,hfix,-,hC1,hder,-,-,hL,hB,hr⟩ :=
    (gt10_bieleckiContraction hΛ hr₀ hD hdat hXLbound hXL'bound hrdata hb ha).2.2
  let X := fun p => (Y p).1
  have hc := gt10_ckPersistence hu hv hr₀ hdat.corner hC1 hder hfix hr k hk hXB hXL hrB hrL
  have hi := integralWaveSolution_of_fixedPoint hu hv hC1 hder hfix
  have hw := gt10_waveSystem hu hv hk hi (fun p hp => hr₀.trans_le (hr p hp)) hc
  have hk2 : (2 : WithTop ℕ∞) ≤ (k : WithTop ℕ∞) := by exact_mod_cast hk
  have hX2 : ContDiffOn ℝ 2 X (uIcc u₀ u₁ ×ˢ uIcc v₀ v₁) := hc.1.of_le hk2
  have hcon := gt10_constraints hu hv hw
    (fun u hu' => by
      rw [gt10_constraintU_trace hu hv hX2 hu',
        gt10_edgeRay_congr (fun s hs => (hB s hs).1) hu']
      exact hRayB u hu')
    (fun v hv' => by
      rw [gt10_constraintV_trace hu hv hX2 hv',
        gt10_edgeRay_congr (fun s hs => (hL s hs).1) hv']
      exact hRayL v hv')
  have hfull : IsDoubleNullSolution k Λ (uIcc u₀ u₁ ×ˢ uIcc v₀ v₁)
      (fun p => Real.exp (X p).2.1) (fun p => (X p).1) (fun p => (X p).2.2) := by
    refine ⟨hk,hw.uniqueDiffOn,hc.2.2.1,hc.2.1,hc.1.snd.snd,hc.2.2.2.1,?_⟩
    intro p hp
    obtain ⟨ef,er,ew⟩ := hw.wave p hp
    obtain ⟨eu,ev⟩ := LocexLean.locexConstraints_ray_of_zero hw.uniqueDiffOn
      (hw.contDiffOn_r.of_le (by norm_num)) (hw.contDiffOn_Ω2.of_le (by norm_num)) hp
      (hw.Ω2_pos p hp) (hcon p hp)
    exact ⟨ef,er,ew,eu,ev⟩
  refine ⟨X,hfull,hr,fun v hv' => (hL v hv').1,fun u hu' => (hB u hu').1,?_⟩
  intro Ω r φ hs hrs hsL hsB
  apply gt17_uniqueness_doubleNull hr₀ hs hfull hrs hr
  · intro v hv'
    simpa only [X,(hL v hv').1] using hsL v hv'
  · intro u hu'
    simpa only [X,(hB u hu').1] using hsB u hu'

/-- Graph node GT-10 (G10-1):
the positive admissible width is chosen before the regularity order. Its
monotonicity in every source parameter is the landed aStarGT10_mono theorem. -/
theorem gt10_width (Λbar r₀ b D : ℝ) (hΛ : 0 ≤ Λbar) (hr₀ : 0 < r₀)
    (hb : 0 ≤ b) (hD : 0 ≤ D) :
    ∃ a > 0, a = aStarGT10 Λbar r₀ b D ∧
      ∀ Λbar' r₀' b' D' : ℝ, 0 ≤ Λbar' → Λbar' ≤ Λbar →
        r₀ ≤ r₀' → 0 ≤ b' → b' ≤ b → 0 ≤ D' → D' ≤ D →
        a ≤ aStarGT10 Λbar' r₀' b' D' :=
  ⟨aStarGT10 Λbar r₀ b D,aStarGT10_pos hΛ hr₀ hb hD,rfl,
    fun _ _ _ _ hΛ' hΛle hr hb' hble hD' hDle =>
      aStarGT10_mono hΛle hΛ' hr hr₀ hble hb' hDle hD'⟩

end CriticalCollapse.GtCore148
