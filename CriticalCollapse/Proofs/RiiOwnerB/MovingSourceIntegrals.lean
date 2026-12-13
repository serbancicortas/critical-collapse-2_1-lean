module

public import CriticalCollapse.Proofs.RiiOwnerB.RegionGeometry
public import CriticalCollapse.Proofs.RiiAux.DominatedIntervals
public import CriticalCollapse.Section4.ConeC0Minus

@[expose] public section

namespace CriticalCollapse.RiiOwnerB

open Set MeasureTheory

/-- Graph nodes RII-C0X, RII-D2PHI and the scalar/lapse pointwise steps
(RII-MAIN-GAPS §5.1): the actual matching endpoint is continuous through
V=0 and equals zero there, for both canonical scalar signs. -/
theorem matching_endpoint_continuous {n : ℕ} (hn : 4 ≤ n) {c Λ : ℝ}
    (hc : c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n)) (hΛ : Λ < 0) :
    let a : ℝ → ℝ := fun V => uCurve c Λ (-|V| ^ (2 * n))
    Continuous a ∧ a 0 = 0 ∧ ∀ V, a V ≤ 0 := by
  intro a
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hc0 : 0 < c ^ 2 := by rw [hc]; exact div_pos (by linarith) (by positivity)
  have he : 0 < 1 / (c ^ 2 + 2) := by positivity
  have huc : Continuous (uCurve c Λ) := by
    have heq : uCurve c Λ = fun v =>
        -((Riid288.curveK c Λ) ^ (-(1 / (c ^ 2 + 2))) * |v| ^ (1 / (c ^ 2 + 2))) :=
      funext (Riid288.uCurve_eq hc0 hΛ)
    rw [heq]
    exact (((Real.continuous_rpow_const he.le).comp continuous_abs).const_mul _).neg
  refine ⟨huc.comp ((continuous_abs.pow (2 * n)).neg), ?_, ?_⟩
  · dsimp [a]
    rw [Riid288.uCurve_eq hc0 hΛ]
    simp only [abs_zero, zero_pow (by omega : 2 * n ≠ 0), neg_zero,
      Real.zero_rpow he.ne', mul_zero]
  · intro V
    dsimp [a]
    rw [Riid288.uCurve_eq hc0 hΛ]
    exact neg_nonpos.mpr (mul_nonneg (Real.rpow_nonneg (Riid288.curveK_pos c hΛ).le _)
      (Real.rpow_nonneg (abs_nonneg _) _))

/-- Graph nodes RII-C0X and the scalar/lapse pointwise steps
(arXiv v1 L.1755, L.1712, L.1737): every moving horizontal segment remains in
the actual closed source region, including the V=0 limiting segment. -/
theorem regionII_horizontal_closed {n : ℕ} (hn : 4 ≤ n) {c Λ uIn : ℝ}
    (hc : c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n)) (hΛ : Λ < 0)
    {p : ℝ × ℝ} (hp : p ∈ regionIIV n c Λ uIn ∪ coneC0Minus uIn) :
    p.1 ≤ uCurve c Λ (-|p.2| ^ (2 * n)) ∧
      ∀ t ∈ Ico p.1 (uCurve c Λ (-|p.2| ^ (2 * n))),
        (t, p.2) ∈ regionIIV n c Λ uIn ∪ coneC0Minus uIn := by
  rcases hp with hp | hp
  · have H := regionIIV_horizontal hn hc hΛ hp
    exact ⟨H.1, fun t ht => Or.inl (H.2 t ⟨ht.1, ht.2.le⟩)⟩
  · have hz : uCurve c Λ (-|p.2| ^ (2 * n)) = 0 := by
      rw [hp.2.2]
      exact (matching_endpoint_continuous hn hc hΛ).2.1
    rw [hz]
    refine ⟨hp.2.1.le, ?_⟩
    intro t ht
    exact Or.inr ⟨hp.1.trans ht.1, ht.2, hp.2.2⟩

/-- Graph nodes RII-C0X, RII-D2PHI and the scalar/lapse pointwise steps
(RII-MAIN-GAPS §5.1): dominated moving integrals on the frozen Region II
carrier are jointly continuous through C0-minus. Integration uses open
segments, so the excluded vertex adds no regularity requirement. -/
theorem regionII_moving_integral_continuous {n : ℕ} (hn : 4 ≤ n) {c Λ uIn : ℝ}
    (hc : c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n)) (hΛ : Λ < 0)
    {g : ℝ × ℝ → ℝ} {bound : ℝ → ℝ}
    (hg : ContinuousOn g (regionIIV n c Λ uIn ∪ coneC0Minus uIn))
    (hb : ∀ p ∈ regionIIV n c Λ uIn ∪ coneC0Minus uIn, ‖g p‖ ≤ bound p.1)
    (hbi : IntegrableOn bound (Ioo uIn 0)) :
    ContinuousOn (fun p => ∫ t in p.1..uCurve c Λ (-|p.2| ^ (2 * n)), g (t, p.2))
      (regionIIV n c Λ uIn ∪ coneC0Minus uIn) := by
  let Q := regionIIV n c Λ uIn ∪ coneC0Minus uIn
  let a : ℝ → ℝ := fun V => uCurve c Λ (-|V| ^ (2 * n))
  have ha := matching_endpoint_continuous hn hc hΛ
  have hmap : ∀ q ∈ RiiAux.intervalIncidence Q Prod.fst (fun p => a p.2),
      (q.1, q.2.2) ∈ Q := by
    intro q hq
    rcases hq.1 with hp | hp
    · exact Or.inl ((regionIIV_horizontal hn hc hΛ hp).2 q.1 ⟨hq.2.1.le, hq.2.2.le⟩)
    · exact Or.inr ⟨hp.1.trans hq.2.1.le,
        hq.2.2.trans_le (ha.2.2 q.2.2), hp.2.2⟩
  apply RiiAux.riiLdom_movingIntervals continuous_fst.continuousOn
    (ha.1.comp continuous_snd).continuousOn
    (hg.comp (continuous_fst.prodMk continuous_snd.snd).continuousOn hmap) ?_ ?_ hbi
  · intro p hp
    have hu : uIn ≤ p.1 := by
      rcases hp with hp | hp
      · exact ((SmallB151.regionIIV_iff (by omega : 1 ≤ n) c Λ uIn p).1 hp).1
      · exact hp.1
    have hua : p.1 ≤ a p.2 := by
      rcases hp with hp | hp
      · exact (regionIIV_horizontal hn hc hΛ hp).1
      · have he : a p.2 = 0 := hp.2.2 ▸ ha.2.1
        exact he ▸ hp.2.1.le
    exact ⟨hu, hua, ha.2.2 _⟩
  · intro p hp t ht
    exact hb (t, p.2) (hmap (t, p) ⟨hp, ht⟩)

end CriticalCollapse.RiiOwnerB
