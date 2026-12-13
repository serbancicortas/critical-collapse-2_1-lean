module

public import CriticalCollapse.Proofs.RrChainD.StripSourceUniqueness
public import CriticalCollapse.Proofs.BdFam.Families
public import CriticalCollapse.Proofs.Rrx294.BondiJets

@[expose] public section
namespace CriticalCollapse.RrChainD

open Set Gt36 BdFam Rrx294 BondiConv2

/-- RR-65-6 and RR-65-7 (BDFAM-CLOSE §§2.4–2.5). Equality on the
closed strip transports every comparison family, including the two
undifferentiated fields, with the frozen within-domain operators. -/
theorem strip2_bondiFamilies_congr {D : Set (ℝ × ℝ)}
    {Ω r φ Ω' r' φ' : ℝ × ℝ → ℝ}
    (hΩ : EqOn Ω Ω' D) (hr : EqOn r r' D) (hφ : EqOn φ φ' D) :
    (∀ q : KFamily, EqOn (q.value D Ω r φ) (q.value D Ω' r' φ') D) ∧
    EqOn (bondiGammabar D r) (bondiGammabar D r') D ∧
    EqOn (partialU D φ) (partialU D φ') D := by
  have hg : EqOn (bondiGamma D Ω r) (bondiGamma D Ω' r') D := by
    intro p hp
    simp only [bondiGamma, hΩ hp, Calc.partialV_congr hr hp]
  have hb : EqOn (bondiGammabar D r) (bondiGammabar D r') D := by
    intro p hp
    simp only [bondiGammabar, Calc.partialU_congr hr hp]
  have hn : EqOn (partialU D φ) (partialU D φ') D :=
    fun _ hp => Calc.partialU_congr hφ hp
  have hRad {f g : ℝ × ℝ → ℝ} (h : EqOn f g D) :
      EqOn (BdBondi.radial D r f) (BdBondi.radial D r' g) D := by
    intro p hp
    simp only [BdBondi.radial, Calc.partialV_congr h hp, Calc.partialV_congr hr hp]
  have hIter {f g : ℝ × ℝ → ℝ} (h : EqOn f g D) (j : ℕ) :
      EqOn ((BdBondi.radial D r)^[j] f) ((BdBondi.radial D r')^[j] g) D := by
    induction j with
    | zero => exact h
    | succ j ih =>
        simpa only [Function.iterate_succ_apply'] using hRad ih
  refine ⟨?_, hb, hn⟩
  intro q
  cases q with
  | gamma i => exact hIter hg i.val
  | gammabar j => exact hIter hb (j.val + 1)
  | scalar j => exact hIter hφ (j.val + 1)
  | radialNull => exact hRad hn

/-- RR-65-5 and RIIE2-CIN (arXiv v1 L.2785–2789 and L.2762).
Identified fields have identical inverse Bondi representatives and all
their jets on the actual radial image. -/
theorem strip2_sourceRadialJet_congr {D : Set (ℝ × ℝ)}
    {r r' f f' : ℝ × ℝ → ℝ}
    (hr : EqOn r r' D) (hf : EqOn f f' D) (hi : InjOn (bondiMap r) D)
    (j : ℕ) {p : ℝ × ℝ} (hp : p ∈ D) :
    sourceRadialJet D r f j p = sourceRadialJet D r' f' j p := by
  have hmap : EqOn (bondiMap r) (bondiMap r') D :=
    fun _ hx => Prod.ext rfl (hr hx)
  have hi' : InjOn (bondiMap r') D := by
    intro x hx y hy he
    exact hi hx hy ((hmap hx).trans (he.trans (hmap hy).symm))
  have himage : bondiMap r '' D = bondiMap r' '' D := hmap.image_eq
  have hfield : EqOn (sourceBondiField D r f) (sourceBondiField D r' f') (bondiMap r '' D) := by
    rintro x ⟨y, hy, rfl⟩
    unfold sourceBondiField
    conv_rhs => rw [hmap hy]
    rw [hi.leftInvOn_invFunOn hy, hi'.leftInvOn_invFunOn hy, hf hy]
  have hslice : EqOn (fun rho => sourceBondiField D r f (p.1,rho))
      (fun rho => sourceBondiField D r' f' (p.1,rho)) (fixedUSlice (bondiMap r '' D) p.1) :=
    fun _ hx => hfield hx
  have hpoint : r p ∈ fixedUSlice (bondiMap r '' D) p.1 := mem_image_of_mem _ hp
  unfold sourceRadialJet
  have hj := iteratedDerivWithin_congr (n := j) hslice hpoint
  exact hj.trans (by rw [himage, hr hp])

/-- RR-65-6 and RR-65-7 (Definition 6.2 and BDFAM-CLOSE §§2.4–2.5).
Comparisons proved on a closed strip are valid for another solution of
the same normalized characteristic problem there. -/
theorem strip2_bondiFamilies_of_commonTraces {uIn t wEnd Λ : ℝ}
    {Ω r φ Ω' r' φ' : ℝ × ℝ → ℝ}
    (hu : uIn < t) (hw : wEnd < 0)
    (hSol : IsDoubleNullSolution 3 Λ (strip2 uIn t wEnd) Ω r φ)
    (hSol' : IsDoubleNullSolution 3 Λ (strip2 uIn t wEnd) Ω' r' φ')
    (hrPos : ∀ p ∈ strip2 uIn t wEnd, 0 < r p ∧ 0 < r' p)
    (hOut : ∀ w ∈ Icc wEnd 0, r (t,w) = r' (t,w) ∧ φ (t,w) = φ' (t,w))
    (hIn : ∀ u ∈ Icc uIn t, r (u,wEnd) = r' (u,wEnd) ∧ φ (u,wEnd) = φ' (u,wEnd))
    (hrV : ∀ w ∈ Icc wEnd 0, 0 < partialV (strip2 uIn t wEnd) r' (t,w))
    (hrU : ∀ u ∈ Icc uIn t, partialU (strip2 uIn t wEnd) r' (u,wEnd) < 0)
    (hΩ : Ω (t,wEnd) = Ω' (t,wEnd)) :
    let D := strip2 uIn t wEnd
    (∀ q : KFamily, EqOn (q.value D Ω r φ) (q.value D Ω' r' φ') D) ∧
    EqOn (bondiGammabar D r) (bondiGammabar D r') D ∧
    EqOn (partialU D φ) (partialU D φ') D := by
  have heq := strip2G_closedStrip_sourceUniqueness hu hw hSol hSol' hrPos hOut hIn hrV hrU hΩ
  exact strip2_bondiFamilies_congr (fun p hp => (heq p hp).1)
    (fun p hp => (heq p hp).2.1) (fun p hp => (heq p hp).2.2)

end CriticalCollapse.RrChainD
