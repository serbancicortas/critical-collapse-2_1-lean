module

public import CriticalCollapse.Proofs.RrChainD.StripSourceJets
public import CriticalCollapse.Proofs.RrChainD.Transport
public import CriticalCollapse.Proofs.CovRootA.Jets

@[expose] public section

namespace CriticalCollapse.Cond

open Set BondiConv2 Gt36 RrChainD Rrx294

set_option autoImplicit false

/-- The scalar wave equation makes the first radial derivative of the
incoming scalar derivative jointly C². This supplies the third iterated
radial derivative in the owner contract on the closed second strip. -/
theorem regionIIEpsilonPart2_radialNullThird
    {uIn t w Λ : ℝ} {Ω r φ : ℝ × ℝ → ℝ}
    (hu : uIn < t) (hw : w < 0)
    (hs : IsDoubleNullSolution 3 Λ (strip2 uIn t w) Ω r φ)
    (hr : ∀ p ∈ strip2 uIn t w, 0 < r p)
    (hv : ∀ p ∈ strip2 uIn t w, 0 < partialV (strip2 uIn t w) r p)
    {p : ℝ × ℝ} (hp : p ∈ strip2 uIn t w) :
    let D := strip2 uIn t w
    sourceRadialJet D r (partialU D φ) 3 p =
      (BdBondi.radial D r)^[3] (partialU D φ) p := by
  intro D
  let f := partialU D φ
  let dr := BdBondi.radial D r
  have hClosed := strip2_closureInterior hu hw
  have hMixed : ContDiffOn ℝ 2 (partialV D f) D :=
    (CovRootA.mixedJetRegularity hs (fun q hq => (hr q hq).ne')).1.congr
      (fun q hq => by
        change partialV D (partialU D φ) q = partialU D (partialV D φ) q
        exact Calc.partialV_partialU_comm hs.2.1 (fun q hq => hClosed.symm ▸ hq)
          (hs.2.2.2.2.1.of_le (by norm_num)) hq)
  have hSlope : ContDiffOn ℝ 2 (partialV D r) D :=
    (DoubleNull.contDiffOn_partialV (n := 3) hs.2.2.2.1 hs.2.1).of_le (by norm_num)
  have hRadial : ContDiffOn ℝ 2 (dr f) D :=
    hMixed.div hSlope (fun q hq => (hv q hq).ne')
  have hF : ContDiffOn ℝ 1 f D :=
    (Calc.contDiffOn_partialU (n := 2) hs.2.1 hs.2.2.2.2.1).of_le (by norm_num)
  have hCompact : IsCompact D := by
    change IsCompact (strip2 uIn t w)
    rw [strip2_eq_prod]
    exact isCompact_Icc.prod isCompact_Icc
  have hSlices (u : ℝ) : ({v : ℝ | (u, v) ∈ D}).OrdConnected := by
    by_cases h : u ∈ Icc uIn t
    · convert (ordConnected_Icc : (Icc w 0).OrdConnected) using 1
      ext v
      change (uIn ≤ u ∧ u ≤ t ∧ w ≤ v ∧ v ≤ 0) ↔ v ∈ Icc w 0
      simp only [h.1, h.2, true_and, mem_Icc]
    · convert (ordConnected_empty : (∅ : Set ℝ).OrdConnected) using 1
      ext v
      exact iff_of_false
        (fun hv => h ⟨hv.1, hv.2.1⟩) (notMem_empty v)
  have hInv := gt36_injOn hSlices (hs.2.2.2.1.differentiableOn (by norm_num)) hv
  have hDiff (q : ℝ × ℝ) (hq : q ∈ D) :
      UniqueDiffOn ℝ (fixedUSlice (bondiMap r '' D) q.1) := by
    have hEq : strip2 uIn t w = RiiEps.strip uIn t w := strip2_eq_prod uIn t w
    obtain ⟨hJ, hEnds⟩ := RiiEps.strip_bondi_slice hw ⟨hq.1, hq.2.1⟩ (hEq ▸ hs) (hEq ▸ hv)
    change UniqueDiffOn ℝ (fixedUSlice (bondiMap r '' strip2 uIn t w) q.1)
    rw [hEq, hJ]
    exact uniqueDiffOn_Icc hEnds
  let J := fixedUSlice (bondiMap r '' D) p.1
  let g := fun ρ => sourceBondiField D r f (p.1, ρ)
  let g' := fun ρ => sourceBondiField D r (dr f) (p.1, ρ)
  have hDeriv : EqOn (derivWithin g J) g' J := by
    rintro ρ ⟨q, hq, hqρ⟩
    change (q.1, r q) = (p.1, ρ) at hqρ
    have hq₁ := congrArg Prod.fst hqρ
    have hq₂ := congrArg Prod.snd hqρ
    have hFirst := sourceRadialJet_first hs.2.1 hCompact hSlices hs.2.2.2.1 hv hF hq (hDiff q hq)
    simp only [sourceRadialJet, iteratedDerivWithin_one] at hFirst
    dsimp only [g, g', J]
    change derivWithin (fun x => sourceBondiField D r f (q.1, x))
      (fixedUSlice (bondiMap r '' D) q.1) (r q) = dr f q at hFirst
    change q.1 = p.1 at hq₁
    change r q = ρ at hq₂
    rw [← hq₁, ← hq₂]
    change derivWithin (fun x => sourceBondiField D r f (q.1, x))
      (fixedUSlice (bondiMap r '' D) q.1) (r q) = sourceBondiField D r (dr f) (q.1, r q)
    rw [hFirst]
    exact (congrArg (dr f) (hInv.leftInvOn_invFunOn hq)).symm
  have hAt : r p ∈ J := mem_image_of_mem (bondiMap r) hp
  change iteratedDerivWithin (2 + 1) g J (r p) = (dr^[3]) f p
  rw [iteratedDerivWithin_succ', iteratedDerivWithin_congr hDeriv hAt]
  exact strip2_sourceRadialJet_iterate hw hs hv (by norm_num : 2 ≤ 2) (by norm_num)
    hRadial hp

end CriticalCollapse.Cond
