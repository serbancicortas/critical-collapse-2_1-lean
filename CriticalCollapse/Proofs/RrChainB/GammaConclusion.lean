module

public import CriticalCollapse.Proofs.NCData.Regions
public import CriticalCollapse.Proofs.Elem.BN01
public import CriticalCollapse.Proofs.Rrx294.GammaDifference

@[expose] public section
namespace CriticalCollapse.RrChainB
open Set

/-- Graph node RR-63-E (P63-65-RERUNS §3.5, as corrected by RIEPS-CLOSE
§4.2–4.4): the complete RIE-G01 predecessor supplies both gamma estimates.
Its constant is chosen before the cone and epsilon; absorbing theta inverse
therefore preserves the source constant scope. The predecessor is retained
with both clauses, including the first derivative. -/
theorem rr63E_of_inputs
    (c Λ theta uD epsRR : ℝ)
    (O r : ℝ → ℝ × ℝ → ℝ) (OE rE : ℝ → ℝ → ℝ × ℝ → ℝ)
    (ht : 0 < theta)
    (hRieG01 : ∃ C > 0,
      ∀ uIn ∈ Ico (-uD) (0 : ℝ),
      ∀ eps ∈ Ioo (0 : ℝ) (min epsRR (Elem.eps1 uIn)),
      let D := NCData.regionIEps uIn (Elem.uEps eps) c Λ eps
      let g := fun q => O uIn q / partialV D (r uIn) q
      let ge := fun q => OE uIn eps q / partialV D (rE uIn eps) q
      ∀ p ∈ D,
        |ge p-g p| ≤
          C*theta⁻¹*eps*|p.1/p.2|^(c^2+4*theta) ∧
        |partialV D (fun q => ge q-g q) p| ≤
          C*theta⁻¹*eps*|p.2|⁻¹*|p.1/p.2|^(c^2+4*theta)) :
    ∃ C > 0,
      ∀ uIn ∈ Ico (-uD) (0 : ℝ),
      ∀ eps ∈ Ioo (0 : ℝ) (min epsRR (Elem.eps1 uIn)),
      let D := NCData.regionIEps uIn (Elem.uEps eps) c Λ eps
      let g := fun q => O uIn q / partialV D (r uIn) q
      let ge := fun q => OE uIn eps q / partialV D (rE uIn eps) q
      ∀ p ∈ D,
        |ge p-g p| ≤
          C*eps*|p.1/p.2|^(c^2+4*theta) ∧
        |partialV D (fun q => ge q-g q) p| ≤
          C*eps*|p.2|⁻¹*|p.1/p.2|^(c^2+4*theta) := by
  obtain ⟨C,hC,H⟩ := hRieG01
  exact ⟨C*theta⁻¹, mul_pos hC (inv_pos.mpr ht), H⟩

end CriticalCollapse.RrChainB
