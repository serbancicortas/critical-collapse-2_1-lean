module

public import CriticalCollapse.Proofs.BnChainA.CompactNativeLapse

@[expose] public section
namespace CriticalCollapse.BnChainA

open Set Geom LocRi191 BnChainB DoubleNull

/-- BNASM-B2. At fixed epsilon, coverage of
the closed nonpositive polygon gives a lapse upper bound there by
compactness. The exterior row is evaluated on attained points up to the
full natural width, so one coefficient suffices for the retained polygon
outside the collar and for the whole exterior. -/
theorem bnasmB2_of_covered_lower_polygon {Λ uIn a X Xzero Xsharp : ℝ}
    {A : ℝ → ℝ} {Ωd rd φd : ℝ × ℝ → ℝ}
    (d : BackwardDevelopment 3 Λ (kM uIn a X) (dataM uIn a X) centerLine A Ωd rd φd)
    (hcover : kM uIn a Xzero ⊆ d.domain)
    {Mext : ℝ} (hext : ∀ p ∈ d.domain ∩ (kM uIn a X ∩ {p | Xzero ≤ p.2}),
      d.lapse p ≤ Mext) (N : Set (ℝ × ℝ)) :
    ∃ M : ℝ, (∀ p ∈ (d.domain ∩ kM uIn a Xsharp) \ N, d.lapse p ≤ M) ∧
      (∀ p ∈ d.domain ∩ (kM uIn a X ∩ {p | Xzero ≤ p.2}), d.lapse p ≤ M) := by
  have hcont := d.solution.2.2.1.continuousOn.mono hcover
  obtain ⟨Mlo,hlo⟩ := (isCompact_kM uIn a Xzero).bddAbove_image hcont
  refine ⟨max Mlo Mext,?_,fun p hp => (hext p hp).trans (le_max_right _ _)⟩
  intro p hp
  have hK := d.sub hp.1.1
  by_cases hV : p.2 ≤ Xzero
  · have hpLo : p ∈ kM uIn a Xzero := ⟨hK.1,hK.2.1,hK.2.2.1,hV⟩
    exact (hlo ⟨p,hpLo,rfl⟩).trans (le_max_left _ _)
  · exact (hext p ⟨hp.1.1,hK,le_of_not_ge hV⟩).trans (le_max_right _ _)

/-- BNASM-B2. The attained old-V zero corner
and an exterior lapse estimate in the actual native chart supply the
two same-coefficient bounds. The exterior estimate is needed only at
attained points. The interval for that estimate extends to old V0
even if the retained polygon ends earlier. -/
theorem bnasmB2_native_exterior_of_covered_lower_polygon {n : ℕ} (hn : 1 ≤ n)
    {Λ uIn a V0 vStar Xsharp : ℝ} (hV0 : 0 < V0) (hStar : vStar < 0)
    {A : ℝ → ℝ} {Ωd rd φd : ℝ × ℝ → ℝ}
    {W : ℝ → ℝ}
    (hW : IsIncrDiffeoOn 4 W (Function.invFunOn W (Icc 0 V0))
      (Icc 0 V0) (Icc (W 0) (W V0))) :
    let H := bnc01CommonCoordinate n vStar
    let J := Icc (0 : ℝ) V0
    let Jw := Icc (W 0) (W V0)
    let F := Function.invFunOn W J
    ∀ (d : BackwardDevelopment 3 Λ (kM uIn a (H V0)) (dataM uIn a (H V0))
      centerLine A Ωd rd φd),
    (uIn,H 0) ∈ d.domain →
    ∀ Mext : ℝ,
    (∀ p ∈ Icc uIn a ×ˢ J, (p.1,H p.2) ∈ d.domain →
      paperChartLapse Jw (H ∘ F) d.lapse (p.1,W p.2) ≤ Mext) →
    ∀ N : Set (ℝ × ℝ),
    ∃ M : ℝ, (∀ p ∈ (d.domain ∩ kM uIn a Xsharp) \ N, d.lapse p ≤ M) ∧
      (∀ p ∈ d.domain ∩ (kM uIn a (H V0) ∩ {p | H 0 ≤ p.2}), d.lapse p ≤ M) := by
  intro H J Jw F d hcorner Mext hsize N
  have hcover : kM uIn a (H 0) ⊆ d.domain := by
    intro p hp
    have hpWide : p ∈ kM uIn a (H V0) :=
      ⟨hp.1,hp.2.1,hp.2.2.1,hp.2.2.2.trans (d.sub hcorner).2.2.2⟩
    exact d.past.2 (uIn,H 0) hcorner p hpWide ⟨hp.1,hp.2.2.2⟩
  let E := (Icc uIn a ×ˢ J) ∩ (fun p : ℝ × ℝ => (p.1,H p.2)) ⁻¹' d.domain
  obtain ⟨K,_,_,transfer⟩ := bnasmB2_compact_native_size_transfer hn hStar hV0 hW
  have hNative := transfer d.lapse E Mext (fun _ hp => hp.1.2)
    (fun p hp => hsize p hp.1 hp.2)
  have hd := (bnc01_common_compact_charts hn hStar hV0).1
  refine bnasmB2_of_covered_lower_polygon d hcover (Mext := K*max 0 Mext) ?_ N
  intro q hq
  have hξ : q.2 ∈ Icc (H 0) (H V0) := ⟨hq.2.2,hq.2.1.2.2.2⟩
  let Vi := Function.invFunOn H J
  have hVi : Vi q.2 ∈ J := hd.mapsTo_inv hξ
  have hId : H (Vi q.2) = q.2 := hd.rightInvOn hξ
  have hE : (q.1,Vi q.2) ∈ E := by
    refine ⟨⟨⟨hq.2.1.1,hq.2.1.2.1⟩,hVi⟩,?_⟩
    change (q.1,H (Vi q.2)) ∈ d.domain
    rw [hId]
    exact hq.1
  have hBound := hNative _ hE
  change d.lapse (q.1,H (Vi q.2)) ≤ K*max 0 Mext at hBound
  rw [hId] at hBound
  exact hBound

end CriticalCollapse.BnChainA
