module

public import CriticalCollapse.Proofs.RrChainD.SourceJets

@[expose] public section
namespace CriticalCollapse.RrChainD
open Set Gt36 BondiConv2 Rrx294

/-- Graph node RR-65-6, source-carrier identification on the actual
closed second strip (arXiv v1 L.2756, L.2732--2745). All inverse and slice
geometry is derived from the actual solution and positive radial
Jacobian. Orders zero through the available classical order are included. -/
theorem strip2_sourceRadialJet_iterate {uIn uEnd wEnd L : ℝ}
    {O r phi f : ℝ × ℝ → ℝ}
    (hw : wEnd < 0)
    (hsol : IsDoubleNullSolution 3 L (strip2 uIn uEnd wEnd) O r phi)
    (hv : ∀ p ∈ strip2 uIn uEnd wEnd, 0 < partialV (strip2 uIn uEnd wEnd) r p)
    {m k : ℕ} (hkm : k ≤ m) (hm : m ≤ 3)
    (hf : ContDiffOn ℝ m f (strip2 uIn uEnd wEnd))
    {p : ℝ × ℝ} (hp : p ∈ strip2 uIn uEnd wEnd) :
    sourceRadialJet (strip2 uIn uEnd wEnd) r f k p =
      (BdBondi.radial (strip2 uIn uEnd wEnd) r)^[k] f p := by
  have heq : strip2 uIn uEnd wEnd = RiiEps.strip uIn uEnd wEnd := by
    ext q
    simp only [strip2, RiiEps.strip, mem_ofPred_eq, mem_prod, mem_Icc, and_assoc]
  rw [heq] at hsol hv hf hp ⊢
  let D := RiiEps.strip uIn uEnd wEnd
  have hs : ∀ u : ℝ, ({v : ℝ | (u, v) ∈ D}).OrdConnected := by
    intro u
    by_cases hu : u ∈ Icc uIn uEnd
    · convert (ordConnected_Icc : (Icc wEnd 0).OrdConnected) using 1
      ext v
      simp only [D, RiiEps.strip, mem_ofPred_eq, mem_prod, hu, true_and]
    · convert (ordConnected_empty : (∅ : Set ℝ).OrdConnected) using 1
      ext v
      simp only [D, RiiEps.strip, mem_ofPred_eq, mem_prod, hu, false_and, mem_empty_iff_false]
  have hc : IsCompact D := isCompact_Icc.prod isCompact_Icc
  apply sourceRadialJet_iterate hsol.2.1 hc hs hsol.2.2.2.1 hv
    (fun q hq => ?_) hkm hm hf hp
  obtain ⟨hJeq, hEnds⟩ := RiiEps.strip_bondi_slice hw hq.1 hsol hv
  rw [hJeq]
  exact uniqueDiffOn_Icc hEnds

/-- Graph node RR-65-6, all six source families (arXiv v1 L.2799--2745):
the canonical radial-operator quantities used in the strip propagation
are exactly the actual-image sourceRadialJet quantities, at every point
and through all required orders. The null scalar needs only order two. -/
theorem strip2_bondiFamily_sourceJets {uIn uEnd wEnd L : ℝ}
    {O r phi : ℝ × ℝ → ℝ}
    (hw : wEnd < 0)
    (hsol : IsDoubleNullSolution 3 L (strip2 uIn uEnd wEnd) O r phi)
    (hv : ∀ p ∈ strip2 uIn uEnd wEnd, 0 < partialV (strip2 uIn uEnd wEnd) r p) :
    ∀ p ∈ strip2 uIn uEnd wEnd,
      (∀ k : ℕ, k ≤ 3 → sourceRadialJet (strip2 uIn uEnd wEnd) r
        (bondiGamma (strip2 uIn uEnd wEnd) O r) k p =
        (BdBondi.radial (strip2 uIn uEnd wEnd) r)^[k]
          (bondiGamma (strip2 uIn uEnd wEnd) O r) p) ∧
      (∀ k : ℕ, k ≤ 3 → sourceRadialJet (strip2 uIn uEnd wEnd) r
        (bondiGammabar (strip2 uIn uEnd wEnd) r) k p =
        (BdBondi.radial (strip2 uIn uEnd wEnd) r)^[k]
          (bondiGammabar (strip2 uIn uEnd wEnd) r) p) ∧
      (∀ k : ℕ, k ≤ 3 → sourceRadialJet (strip2 uIn uEnd wEnd) r phi k p =
        (BdBondi.radial (strip2 uIn uEnd wEnd) r)^[k] phi p) ∧
      (∀ k : ℕ, k ≤ 2 → sourceRadialJet (strip2 uIn uEnd wEnd) r
        (partialU (strip2 uIn uEnd wEnd) phi) k p =
        (BdBondi.radial (strip2 uIn uEnd wEnd) r)^[k]
          (partialU (strip2 uIn uEnd wEnd) phi) p) := by
  have hfields := gt36_forward_regularity hsol hv
  have hnull : ContDiffOn ℝ 2 (partialU (strip2 uIn uEnd wEnd) phi)
      (strip2 uIn uEnd wEnd) := Calc.contDiffOn_partialU hsol.2.1 hsol.2.2.2.2.1
  intro p hp
  exact ⟨fun k hk => strip2_sourceRadialJet_iterate hw hsol hv hk (by norm_num) hfields.2.1 hp,
    fun k hk => strip2_sourceRadialJet_iterate hw hsol hv hk (by norm_num) hfields.2.2.1 hp,
    fun k hk => strip2_sourceRadialJet_iterate hw hsol hv hk (by norm_num) hfields.2.2.2 hp,
    fun k hk => strip2_sourceRadialJet_iterate hw hsol hv hk (by norm_num) hnull hp⟩

end CriticalCollapse.RrChainD
