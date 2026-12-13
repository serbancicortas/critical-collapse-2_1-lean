module

public import CriticalCollapse.Proofs.NonColl.RealBulkChart
public import CriticalCollapse.Proofs.Rii283.BootstrapAPI
public import CriticalCollapse.Proofs.SmallB151.CurviTriangle
public import CriticalCollapse.Proofs.SmallB151.RegionIICurves

@[expose] public section

namespace CriticalCollapse.NonColl

open Set DoubleNull Rii283 RiiX2 Riixi300

private theorem realTriangleGeometry {c Λ uIn u v : ℝ}
    (hc : 3 / 4 ≤ c ^ 2) (hc1 : c ^ 2 < 1) (hΛ : Λ < 0)
    (hp : (u,v) ∈ regionII c Λ uIn) :
    let m := 1 / (2 * (1 - c ^ 2))
    let a : ℝ → ℝ := fun t => l94VChart m (vCurve c Λ t)
    let b : ℝ → ℝ := fun W => uCurve c Λ (inverseVChart m W)
    let V := l94VChart m v
    let S := (fun p : ℝ × ℝ => (p.1,l94VChart m p.2)) '' regionIIUVRect c Λ uIn u v
    u ≤ b V ∧ a u ≤ V ∧
    (∀ p ∈ S, p.1 < 0 ∧ p.2 < 0) ∧
    (∀ t ∈ Icc u (b V), a u ≤ a t ∧ a t ≤ V ∧
      ∀ W ∈ Icc (a t) V, (t,W) ∈ S) ∧
    (∀ W ∈ Icc (a u) V, u ≤ b W ∧ b W ≤ b V ∧
      ∀ t ∈ Icc u (b W), (t,W) ∈ S) ∧
    (a u < V → UniqueDiffOn ℝ S ∧ S ⊆ closure (interior S)) := by
  intro m a b V S
  have hcn : c ≠ 0 := by intro h; norm_num [h] at hc
  have hq := sq_pos_of_ne_zero hcn
  have hm : 0 < m := by dsimp [m]; positivity
  let χ := l94Audit_realChartDiffeomorphism hm 1
  have hv : v < 0 := hp.2.2.2
  have hu : u < 0 := hp.2.1
  have hV : V < 0 := χ.mapsTo hv
  have hvc : vCurve c Λ u ≤ v := hp.2.2.1
  have hneg (t : ℝ) (ht : t < 0) : vCurve c Λ t < 0 := vCurve_neg_of_neg hcn hΛ ht
  have hbneg (W : ℝ) (hW : W < 0) : b W < 0 := uCurve_neg_of_neg hcn hΛ (χ.symm.mapsTo hW)
  have hbV : b V = uCurve c Λ v := congrArg (uCurve c Λ) (χ.leftInvOn hv)
  have hub : u ≤ b V := hbV ▸ (vCurve_le_iff_le_uCurve hcn hΛ hu hv).1 hvc
  have haV : a u ≤ V := χ.strictMonoOn.monotoneOn (hneg _ hu) hv hvc
  have hab (W : ℝ) (hW : W < 0) : a (b W) = W := by
    dsimp [a,b]
    rw [Riid288.vCurve_uCurve hq hΛ (χ.symm.mapsTo hW), χ.rightInvOn hW]
  let β := 2 - alphaC c
  let K := Riid288.curveK c Λ ^ (1 - c ^ 2)
  have hK : 0 < K := Real.rpow_pos_of_pos (Riid288.curveK_pos c hΛ) _
  have hβ : 0 < β := by dsimp [β, alphaC]; nlinarith [mul_pos (sub_pos.mpr hc1) (show 0 < c ^ 2 + 2 by positivity)]
  have hβ₁ : β ≤ 1 := by dsimp [β, alphaC]; nlinarith [sq_nonneg (c ^ 2 - 3 / 4)]
  let a₀ : ℝ → ℝ := fun t => -(K * |t| ^ β)
  have haeq (t : ℝ) (ht : t < 0) : a t = a₀ t := l94Audit_realChartCurve hcn hc1 hΛ ht
  have ha₀ := SmallB151.strictMonoOn_negPow hK hβ
  have ham (x y : ℝ) (hx : x < 0) (hy : y < 0) :
      a x ≤ a y ↔ x ≤ y := by
    rw [haeq x hx, haeq y hy]
    exact ha₀.le_iff_le hx.le hy.le
  have hsEq : S = SmallB151.curviTriangle a₀ u (b V) V := by
    ext p
    constructor
    · rintro ⟨q, hq, rfl⟩
      rw [regionIIUVRect_eq_sourceSet] at hq
      have hvq : vCurve c Λ q.1 ≤ q.2 := hq.1.2.2.1
      refine ⟨hq.2.1, hbV ▸ hq.2.2.1, ?_, ?_⟩
      · rw [← haeq q.1 hq.1.2.1]
        exact χ.strictMonoOn.monotoneOn (hneg _ hq.1.2.1) hq.1.2.2.2 hvq
      · exact χ.strictMonoOn.monotoneOn hq.1.2.2.2 hv hq.2.2.2
    · intro hx
      have ht := hx.2.1.trans_lt (hbneg V hV)
      have hW := hx.2.2.2.trans_lt hV
      have hw := χ.symm.mapsTo hW
      change u ≤ p.1 ∧ p.1 ≤ b V ∧ a₀ p.1 ≤ p.2 ∧ p.2 ≤ V at hx
      have hl : a p.1 ≤ p.2 := (haeq p.1 ht).trans_le hx.2.2.1
      have hv' : vCurve c Λ p.1 ≤ inverseVChart m p.2 := by
        apply (χ.strictMonoOn.le_iff_le (hneg _ ht) hw).1
        rw [χ.rightInvOn hW]
        exact hl
      have hu' : inverseVChart m p.2 ≤ v := by
        apply (χ.strictMonoOn.le_iff_le hw hv).1
        rw [χ.rightInvOn hW]
        exact hx.2.2.2
      refine ⟨(p.1,inverseVChart m p.2), ?_, Prod.ext rfl (χ.rightInvOn hW)⟩
      rw [regionIIUVRect_eq_sourceSet]
      exact ⟨⟨hp.1.trans hx.1, ht, hv', hw⟩, hx.1, hbV ▸ hx.2.1, hu'⟩
  refine ⟨hub,haV,?_,?_,?_,?_⟩
  · rw [hsEq]
    exact fun p hx => ⟨hx.2.1.trans_lt (hbneg V hV), hx.2.2.2.trans_lt hV⟩
  · intro t ht
    have ht0 := ht.2.trans_lt (hbneg V hV)
    refine ⟨(ham u t hu ht0).2 ht.1, ?_, ?_⟩
    · rw [← hab V hV]
      exact (ham t (b V) ht0 (hbneg V hV)).2 ht.2
    · intro W hW
      rw [hsEq]
      exact ⟨ht.1, ht.2, (haeq t ht0).symm.trans_le hW.1, hW.2⟩
  · intro W hW
    have hW0 := hW.2.trans_lt hV
    have hWn := hbneg W hW0
    have hl := (ham u (b W) hu hWn).1 ((hab W hW0).symm ▸ hW.1)
    have hh := (ham (b W) (b V) hWn (hbneg V hV)).1 (by rw [hab W hW0, hab V hV]; exact hW.2)
    refine ⟨hl,hh,?_⟩
    intro t ht
    have ht0 := ht.2.trans_lt hWn
    have haW := (ham t (b W) ht0 hWn).2 ht.2
    rw [hab W hW0] at haW
    rw [hsEq]
    exact ⟨ht.1, ht.2.trans hh, (haeq t ht0).symm.trans_le haW, hW.2⟩
  · intro hstrict
    rw [hsEq]
    have hEnd : a₀ (b V) = V := (haeq (b V) (hbneg V hV)).symm.trans (hab V hV)
    have hlt : a₀ u < a₀ (b V) := by
      rw [← haeq u hu, hEnd]
      exact hstrict
    have ht : u < b V := (ha₀.lt_iff_lt hu.le (hbneg V hV).le).mp hlt
    have hmemb : (u + b V) / 2 ≤ 0 := by linarith [hbneg V hV]
    have hmid : a₀ ((u + b V) / 2) < V :=
      (ha₀ hmemb (hbneg V hV).le (show (u + b V) / 2 < b V by linarith)).trans_eq hEnd
    have hk := (SmallB151.convexOn_negPow hK hβ hβ₁).subset
      (fun _ hx => hx.2.trans (hbneg V hV).le) (convex_Icc u (b V))
    have hcont : Continuous a₀ := SmallB151.continuous_negPow hβ.le
    exact ⟨SmallB151.uniqueDiffOn_curviTriangle hcont hk ht hmid,
      SmallB151.subset_closure_interior_curviTriangle hcont hk ht hmid⟩

/-- Graph node L94-AUDIT (L1294-CLOSE §3.2–3.4, source L.1494–1496):
the real Region II triangle contains both families of closed slices. A
nondegenerate triangle has unique within-domain differentials. -/
theorem l94Audit_realTriangle {c Λ uIn u v : ℝ}
    (hc : 3 / 4 ≤ c ^ 2) (hc1 : c ^ 2 < 1) (hΛ : Λ < 0)
    (hp : (u,v) ∈ regionII c Λ uIn) :
    let m := 1 / (2 * (1 - c ^ 2))
    let a : ℝ → ℝ := fun t => l94VChart m (vCurve c Λ t)
    let b : ℝ → ℝ := fun W => uCurve c Λ (inverseVChart m W)
    let V := l94VChart m v
    let S := (fun p : ℝ × ℝ => (p.1,l94VChart m p.2)) '' regionIIUVRect c Λ uIn u v
    u ≤ b V ∧ a u ≤ V ∧
    (∀ p ∈ S, p.1 < 0 ∧ p.2 < 0) ∧
    (∀ t ∈ Icc u (b V), a u ≤ a t ∧ a t ≤ V ∧
      ∀ W ∈ Icc (a t) V, (t,W) ∈ S) ∧
    (∀ W ∈ Icc (a u) V, u ≤ b W ∧ b W ≤ b V ∧
      ∀ t ∈ Icc u (b W), (t,W) ∈ S) ∧
    (a u < V → UniqueDiffOn ℝ S) := by
  obtain ⟨hu, hV, hn, hv, hh, hS⟩ := realTriangleGeometry hc hc1 hΛ hp
  exact ⟨hu, hV, hn, hv, hh, fun h => (hS h).1⟩

/-- Every point of a nondegenerate real triangle is in the closure of
its interior, allowing within-domain mixed partials to commute. -/
theorem l94Audit_realTriangleInterior {c Λ uIn u v : ℝ}
    (hc : 3 / 4 ≤ c ^ 2) (hc1 : c ^ 2 < 1) (hΛ : Λ < 0)
    (hp : (u,v) ∈ regionII c Λ uIn) (hwidth : vCurve c Λ u < v) :
    let m := 1 / (2 * (1 - c ^ 2))
    let S := (fun p : ℝ × ℝ => (p.1,l94VChart m p.2)) '' regionIIUVRect c Λ uIn u v
    S ⊆ closure (interior S) := by
  intro m S
  obtain ⟨_, hm, _, hcn⟩ := l94Audit_sourceParameters hc hc1
  have h := (l94Audit_realChartDiffeomorphism hm 1).strictMonoOn
    (vCurve_neg_of_neg hcn hΛ hp.2.1) hp.2.2.2 hwidth
  exact ((realTriangleGeometry hc hc1 hΛ hp).2.2.2.2.2 h).2

end CriticalCollapse.NonColl
