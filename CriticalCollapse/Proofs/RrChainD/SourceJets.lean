module

public import CriticalCollapse.Proofs.Rrx294.BondiJets
public import CriticalCollapse.Proofs.RiiEps.StripCharts
public import CriticalCollapse.Proofs.BdFam.C2Regularity

@[expose] public section
namespace CriticalCollapse.RrChainD
open Set Gt36 BondiConv2 Rrx294

/-- Graph node RR-65-6, source-carrier identification (arXiv v1 L.955):
the derivative in the actual Bondi radial image equals the frozen radial
operator. The inverse is constructed on the source domain, and the
one-sided derivative is taken in its actual fixed-u image. -/
theorem sourceRadialJet_first {D : Set (ℝ × ℝ)} {r f : ℝ × ℝ → ℝ}
    (hD : UniqueDiffOn ℝ D) (hc : IsCompact D)
    (hs : ∀ u : ℝ, ({v : ℝ | (u, v) ∈ D}).OrdConnected)
    (hr : ContDiffOn ℝ 4 r D) (hv : ∀ p ∈ D, 0 < partialV D r p)
    (hf : ContDiffOn ℝ 1 f D) {p : ℝ × ℝ} (hp : p ∈ D)
    (hJ : UniqueDiffOn ℝ (fixedUSlice (bondiMap r '' D) p.1)) :
    sourceRadialJet D r f 1 p = BdBondi.radial D r f p := by
  obtain ⟨_, hleft, _, _, hinv⟩ := gt36_compact_chart (k := 3) hD hc hs hr hv
  let F := sourceBondiField D r f
  have hF : ContDiffOn ℝ 1 F (bondiMap r '' D) :=
    hf.comp (hinv.of_le (by norm_num)) (surjOn_image (bondiMap r) D).mapsTo_invFunOn
  have heq : EqOn (fun q => F (bondiMap r q)) f D := by
    intro q hq
    exact congrArg f (hleft hq)
  have hdiff := hF.differentiableOn one_ne_zero _ (mem_image_of_mem _ hp)
  have hconv := (gt36_conversion_identities hD hp
    (hr.differentiableOn (by norm_num) p hp) hdiff (hv p hp).ne').1
  rw [Calc.partialV_congr heq hp] at hconv
  have hslice := derivWithin_fixedUSlice_eq_partialV
    (hJ (r p) (show (p.1, r p) ∈ bondiMap r '' D from mem_image_of_mem _ hp)) hdiff
  simp only [sourceRadialJet, iteratedDerivWithin_one]
  change derivWithin (fun rho => F (p.1, rho))
    (fixedUSlice (bondiMap r '' D) p.1) (r p) = _
  exact hslice.trans hconv

/-- Graph node RR-65-6, all source radial orders (arXiv v1 L.955--898):
iterated one-sided derivatives in the actual Bondi image coincide with
iteration of the frozen radial operator through every available order
up to three. No independently prescribed radial jet is introduced. -/
theorem sourceRadialJet_iterate {D : Set (ℝ × ℝ)} {r f : ℝ × ℝ → ℝ}
    (hD : UniqueDiffOn ℝ D) (hc : IsCompact D)
    (hs : ∀ u : ℝ, ({v : ℝ | (u, v) ∈ D}).OrdConnected)
    (hr : ContDiffOn ℝ 4 r D) (hv : ∀ p ∈ D, 0 < partialV D r p)
    (hJ : ∀ p ∈ D, UniqueDiffOn ℝ (fixedUSlice (bondiMap r '' D) p.1))
    {m k : ℕ} (hkm : k ≤ m) (hm : m ≤ 3) (hf : ContDiffOn ℝ m f D)
    {p : ℝ × ℝ} (hp : p ∈ D) :
    sourceRadialJet D r f k p = (BdBondi.radial D r)^[k] f p := by
  induction k generalizing m f with
  | zero =>
    have hinj := gt36_injOn hs (hr.differentiableOn (by norm_num)) hv
    exact congrArg f (hinj.leftInvOn_invFunOn hp)
  | succ k ih =>
    cases m with
    | zero => omega
    | succ m =>
      have hf1 : ContDiffOn ℝ 1 f D := hf.of_le (by exact_mod_cast Nat.succ_pos m)
      have hrad : ContDiffOn ℝ m (BdBondi.radial D r f) D :=
        BdFam.C2.radial_regular hD (hr.of_le (by exact_mod_cast (by omega : m + 1 ≤ 4)))
          hf (fun q hq => (hv q hq).ne')
      have hderiv : EqOn
          (derivWithin (fun rho => sourceBondiField D r f (p.1, rho))
            (fixedUSlice (bondiMap r '' D) p.1))
          (fun rho => sourceBondiField D r (BdBondi.radial D r f) (p.1, rho))
          (fixedUSlice (bondiMap r '' D) p.1) := by
        rintro rho ⟨q, hq, heq⟩
        have hq1 : q.1 = p.1 := by
          simpa only [bondiMap] using congrArg (fun z : ℝ × ℝ => z.1) heq
        have hq2 : r q = rho := congrArg Prod.snd heq
        have hfirst := sourceRadialJet_first hD hc hs hr hv hf1 hq (hJ q hq)
        have hinj := gt36_injOn hs (hr.differentiableOn (by norm_num)) hv
        have hleft := hinj.leftInvOn_invFunOn hq
        simp only [sourceRadialJet, iteratedDerivWithin_one] at hfirst
        change derivWithin (fun rho => sourceBondiField D r f (q.1, rho))
          (fixedUSlice (bondiMap r '' D) q.1) (r q) = BdBondi.radial D r f q at hfirst
        rw [← hq1, ← hq2]
        simpa only [sourceBondiField, show (q.1, r q) = bondiMap r q from rfl, hleft] using hfirst
      have he := iteratedDerivWithin_congr (n := k) hderiv
        (show r p ∈ fixedUSlice (bondiMap r '' D) p.1 from mem_image_of_mem _ hp)
      change iteratedDerivWithin (k + 1) (fun rho => sourceBondiField D r f (p.1, rho))
        (fixedUSlice (bondiMap r '' D) p.1) (r p) = _
      rw [iteratedDerivWithin_succ', he]
      change sourceRadialJet D r (BdBondi.radial D r f) k p = _
      rw [ih (by omega) (by omega) hrad]
      rfl

end CriticalCollapse.RrChainD
