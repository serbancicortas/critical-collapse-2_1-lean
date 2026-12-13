module

public import CriticalCollapse.Proofs.RrChainD.SourceJets

@[expose] public section
namespace CriticalCollapse.RrChainD
open Set Gt36 BondiConv2 Rrx294

/-- Graph node RR-65-6, seam-carrier restriction (arXiv v1 L.2791).
Restricting a classical source field to a smaller chart domain
preserves its actual-image radial jets, including one-sided seam jets.
Both inverse functions and both actual radial domains remain explicit. -/
theorem sourceRadialJet_restrict {D E : Set (ℝ × ℝ)} {r f : ℝ × ℝ → ℝ}
    (hsub : D ⊆ E) (hE : UniqueDiffOn ℝ E) (hc : IsCompact E)
    (hs : ∀ u : ℝ, ({v : ℝ | (u, v) ∈ E}).OrdConnected)
    (hr : ContDiffOn ℝ 4 r E) (hv : ∀ p ∈ E, 0 < partialV E r p)
    {m k : ℕ} (hkm : k ≤ m) (hm : m ≤ 3) (hf : ContDiffOn ℝ m f E)
    {p : ℝ × ℝ} (hp : p ∈ D)
    (hJD : UniqueDiffOn ℝ (fixedUSlice (bondiMap r '' D) p.1))
    (hJE : UniqueDiffOn ℝ (fixedUSlice (bondiMap r '' E) p.1)) :
    sourceRadialJet D r f k p = sourceRadialJet E r f k p := by
  obtain ⟨hbij, hleft, _, _, hinv⟩ := gt36_compact_chart (k := 3) hE hc hs hr hv
  have hleftD := (hbij.injOn.mono hsub).leftInvOn_invFunOn
  have hfield : EqOn (sourceBondiField D r f) (sourceBondiField E r f)
      (bondiMap r '' D) := by
    rintro q ⟨z, hz, rfl⟩
    simp only [sourceBondiField, hleftD hz, hleft (hsub hz)]
  have hJsub : fixedUSlice (bondiMap r '' D) p.1 ⊆
      fixedUSlice (bondiMap r '' E) p.1 := fun rho hrho => (image_mono hsub) hrho
  have hpJ : r p ∈ fixedUSlice (bondiMap r '' D) p.1 := mem_image_of_mem _ hp
  have hreg : ContDiffOn ℝ m (sourceBondiField E r f) (bondiMap r '' E) :=
    hf.comp (hinv.of_le (by exact_mod_cast (by omega : m ≤ 4)))
      (surjOn_image (bondiMap r) E).mapsTo_invFunOn
  have hslice : ContDiffOn ℝ m (fun rho => sourceBondiField E r f (p.1, rho))
      (fixedUSlice (bondiMap r '' E) p.1) :=
    hreg.comp (contDiffOn_const.prodMk contDiffOn_id) (fun _ hx => hx)
  unfold sourceRadialJet
  calc
    _ = iteratedDerivWithin k (fun rho => sourceBondiField E r f (p.1, rho))
        (fixedUSlice (bondiMap r '' D) p.1) (r p) :=
      iteratedDerivWithin_congr (fun (rho : ℝ) (hrho : rho ∈ fixedUSlice (bondiMap r '' D) p.1) => hfield hrho) hpJ
    _ = _ := by
      unfold iteratedDerivWithin
      rw [iteratedFDerivWithin_subset hJsub hJD hJE
        (hslice.of_le (by exact_mod_cast hkm)) hpJ]

/-- Graph node RR-65-6, matching of the two one-sided source jets
(arXiv v1 L.2791). If the first and second strips restrict the same smooth
physical field, their radial jets at a common point agree. This is proved
from the actual inverses and source-domain restrictions, rather than
assumed as a seam identification. -/
theorem sourceRadialJet_seam {D1 D2 E : Set (ℝ × ℝ)} {r f : ℝ × ℝ → ℝ}
    (h1 : D1 ⊆ E) (h2 : D2 ⊆ E) (hE : UniqueDiffOn ℝ E) (hc : IsCompact E)
    (hs : ∀ u : ℝ, ({v : ℝ | (u, v) ∈ E}).OrdConnected)
    (hr : ContDiffOn ℝ 4 r E) (hv : ∀ p ∈ E, 0 < partialV E r p)
    {m k : ℕ} (hkm : k ≤ m) (hm : m ≤ 3) (hf : ContDiffOn ℝ m f E)
    {p : ℝ × ℝ} (hp1 : p ∈ D1) (hp2 : p ∈ D2)
    (hJ1 : UniqueDiffOn ℝ (fixedUSlice (bondiMap r '' D1) p.1))
    (hJ2 : UniqueDiffOn ℝ (fixedUSlice (bondiMap r '' D2) p.1))
    (hJE : UniqueDiffOn ℝ (fixedUSlice (bondiMap r '' E) p.1)) :
    sourceRadialJet D1 r f k p = sourceRadialJet D2 r f k p := by
  exact (sourceRadialJet_restrict h1 hE hc hs hr hv hkm hm hf hp1 hJ1 hJE).trans
    (sourceRadialJet_restrict h2 hE hc hs hr hv hkm hm hf hp2 hJ2 hJE).symm

end CriticalCollapse.RrChainD
