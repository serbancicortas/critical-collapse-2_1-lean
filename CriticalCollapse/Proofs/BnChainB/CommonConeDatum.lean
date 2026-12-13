module

public import CriticalCollapse.Proofs.BnChainB.EqualRadius
public import CriticalCollapse.Proofs.BnChainB.FixedCommonCentre

@[expose] public section
namespace CriticalCollapse.BnChainB

open Set Function B0 BnChainA Geom DoubleNull

/-- Graph nodes BN-05d/e and BN-10 (BRANCH-NEGATIVE L.168–174 and
L.323–325). Two parametrizations of the same closed incoming cone
induce the same scalar in area radius. The equality includes all
one-sided radial jets on the common image. -/
theorem bn05_coneDatum_reparametrize
    {u a b a' b' : ℝ} {r φ r' φ' : ℝ × ℝ → ℝ} {H : ℝ → ℝ}
    (hMono : StrictMonoOn (fun x => r (u,x)) (Icc a b))
    (hMono' : StrictMonoOn (fun x => r' (u,x)) (Icc a' b'))
    (hH : MapsTo H (Icc a b) (Icc a' b'))
    (hFields : ∀ x ∈ Icc a b, r' (u,H x) = r (u,x) ∧ φ' (u,H x) = φ (u,x))
    (hSurj : SurjOn (fun x => r (u,x)) (Icc a b) (Icc (r (u,a)) (r (u,b)))) :
    let J := Icc (r (u,a)) (r (u,b))
    EqOn (coneDatum u a' b' r' φ') (coneDatum u a b r φ) J ∧
    ∀ j : ℕ, EqOn (iteratedDerivWithin j (coneDatum u a' b' r' φ') J)
      (iteratedDerivWithin j (coneDatum u a b r φ) J) J := by
  intro J
  have hEq : EqOn (coneDatum u a' b' r' φ') (coneDatum u a b r φ) J := by
    intro ρ hρ
    obtain ⟨x,hx,rfl⟩ := hSurj hρ
    unfold coneDatum
    rw [hMono.injOn.leftInvOn_invFunOn hx]
    have hr : (fun y => r' (u,y)) (H x) = (fun y => r (u,y)) x := (hFields x hx).1
    rw [← hr,hMono'.injOn.leftInvOn_invFunOn (hH hx),(hFields x hx).2]
  exact ⟨hEq,fun j ρ hρ => iteratedDerivWithin_congr hEq hρ⟩

/-- Graph nodes BN-05e, BN-10 and BN-11 (BRANCH-NEGATIVE L.172–174,
L.323–325, L.344–355). Changing from an individual backward chart to
the fixed compact-parameter BNC chart preserves the full incoming
Bondi datum and all its within-interval derivatives. Both radius
endpoints are derived in the new chart. -/
theorem bn05_coneDatum_on_common_charts {n : ℕ} (hn : 1 ≤ n)
    {Λ uIn t v₁ v₂ B : ℝ} (hut : uIn < t)
    (ht₁ : t ≤ v₁) (ht₂ : t ≤ v₂) (hv₁ : v₁ < 0) (hv₂ : v₂ < 0)
    (hB : 0 ≤ B) (Ω r φ : ℝ × ℝ → ℝ) (a : ℝ → ℝ) :
    let H₁ := bnc01CommonCoordinate n v₁
    let H₂ := bnc01CommonCoordinate n v₂
    let J := Icc (b0VGamma n uIn) B
    let P₁ := kM uIn t (H₁ B)
    let χ := H₁ ∘ invFunOn H₂ J
    let r₂ := paperChartField χ r
    let φ₂ := paperChartField χ φ
    IsDoubleNullSolution 3 Λ P₁ Ω r φ →
    (∀ u ∈ Icc uIn t, r (u,u) = 0 ∧ Ω (u,u) = 1 ∧
      partialV P₁ r (u,u) = 1/2 ∧ hawkingMass Λ P₁ Ω r (u,u) = 0 ∧ φ (u,u) = a u) →
    (∀ x ∈ Icc uIn (H₁ B), 0 < partialV P₁ r (uIn,x)) →
    r₂ (uIn,uIn) = 0 ∧ r₂ (uIn,H₂ B) = r (uIn,H₁ B) ∧
    let R := Icc 0 (r (uIn,H₁ B))
    let f₁ := coneDatum uIn uIn (H₁ B) r φ
    let f₂ := coneDatum uIn uIn (H₂ B) r₂ φ₂
    EqOn f₂ f₁ R ∧
      ∀ j : ℕ, EqOn (iteratedDerivWithin j f₂ R) (iteratedDerivWithin j f₁ R) R := by
  intro H₁ H₂ J P₁ χ r₂ φ₂ hSol hC hPos₁
  obtain ⟨_,hC₂,hTrace⟩ := bn05_change_common_chart_at_centre hn hut ht₁ ht₂
    hv₁ hv₂ hB Ω r φ a hSol hC
  have hu : uIn < 0 := hut.trans (ht₁.trans_lt hv₁)
  have hJ : b0VGamma n uIn < B := (b0Vchart_neg hu).trans_le hB
  let F₁ := invFunOn H₁ J
  let F₂ := invFunOn H₂ J
  have hD₁ : IsIncrDiffeoOn 4 H₁ F₁ J (Icc uIn (H₁ B)) :=
    (bndO1_source_chart hn hut ht₁ hv₁ hB).2.hg
  have hD₂ : IsIncrDiffeoOn 4 H₂ F₂ J (Icc uIn (H₂ B)) :=
    (bndO1_source_chart hn hut ht₂ hv₂ hB).2.hg
  have hMap : MapsTo (H₂ ∘ F₁) (Icc uIn (H₁ B)) (Icc uIn (H₂ B)) :=
    hD₂.mapsTo.comp hD₁.mapsTo_inv
  have hTrace' (y : ℝ) (hy : y ∈ J) :
      r₂ (uIn,H₂ y) = r (uIn,H₁ y) ∧ φ₂ (uIn,H₂ y) = φ (uIn,H₁ y) :=
    hTrace y hy uIn
  have hFields : ∀ x ∈ Icc uIn (H₁ B),
      r₂ (uIn,(H₂ ∘ F₁) x) = r (uIn,x) ∧ φ₂ (uIn,(H₂ ∘ F₁) x) = φ (uIn,x) := by
    intro x hx
    have h := hTrace' (F₁ x) (hD₁.mapsTo_inv hx)
    rw [hD₁.rightInvOn hx] at h
    exact h
  have hWidth₁ : uIn < H₁ B := by
    rw [← (show H₁ (b0VGamma n uIn) = uIn from
      bnc01_common_centre hn hv₁ (hut.le.trans ht₁))]
    exact (bnc01_common_smooth hn hv₁).2.1 hJ
  have cone₁ : ∀ x ∈ Icc uIn (H₁ B), (uIn,x) ∈ P₁ :=
    fun x hx => ⟨le_rfl,hut.le,hx.1,hx.2⟩
  have hCont₁ : ContinuousOn (fun x => r (uIn,x)) (Icc uIn (H₁ B)) :=
    hSol.2.2.2.1.continuousOn.comp (continuousOn_const.prodMk continuousOn_id) cone₁
  have hMono₁ : StrictMonoOn (fun x => r (uIn,x)) (Icc uIn (H₁ B)) :=
    strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc _ _) hCont₁
      (fun x hx => (GammaCe.trace_hasDerivWithinAt cone₁
        (hSol.2.2.2.1.differentiableOn (by norm_num) _ (cone₁ x (interior_subset hx)))).mono
          interior_subset)
      (fun x hx => hPos₁ x (interior_subset hx))
  have hPull (x : ℝ) (hx : x ∈ Icc uIn (H₂ B)) :
      r₂ (uIn,x) = r (uIn,H₁ (F₂ x)) := by
    have h := (hTrace' (F₂ x) (hD₂.mapsTo_inv hx)).1
    rw [hD₂.rightInvOn hx] at h
    exact h
  have hMono₂ : StrictMonoOn (fun x => r₂ (uIn,x)) (Icc uIn (H₂ B)) := by
    intro x hx y hy hxy
    change r₂ (uIn,x) < r₂ (uIn,y)
    rw [hPull x hx,hPull y hy]
    exact hMono₁ (hD₁.mapsTo (hD₂.mapsTo_inv hx)) (hD₁.mapsTo (hD₂.mapsTo_inv hy))
      (hD₁.strictMonoOn (hD₂.mapsTo_inv hx) (hD₂.mapsTo_inv hy)
        (hD₂.symm.strictMonoOn hx hy hxy))
  have hFar := (hTrace B ⟨hJ.le,le_rfl⟩ uIn).1
  refine ⟨(hC₂ uIn ⟨le_rfl,hut.le⟩).1,hFar,?_⟩
  have hSurj : SurjOn (fun x => r (uIn,x)) (Icc uIn (H₁ B))
      (Icc (r (uIn,uIn)) (r (uIn,H₁ B))) := by
    intro ρ hρ
    rw [hCont₁.image_Icc_of_monotoneOn hWidth₁.le hMono₁.monotoneOn]
    exact hρ
  have h := bn05_coneDatum_reparametrize hMono₁ hMono₂ hMap hFields hSurj
  simpa only [(hC uIn ⟨le_rfl,hut.le⟩).1] using h

end CriticalCollapse.BnChainB
