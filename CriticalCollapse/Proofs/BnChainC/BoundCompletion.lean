module

public import CriticalCollapse.Proofs.BnChainC.FullJets
public import CriticalCollapse.Proofs.BnChainC.CompactBounds

@[expose] public section
set_option autoImplicit false
namespace CriticalCollapse.BnChainC
open Set Bnc181 CentreExt GGGou2

/-- Graph node BN-05f: all-word bounds
supply every canonical derivative in the displayed ten-term sum. -/
theorem bn05f_canonical_of_words {D : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ} {B : ℝ}
    (hD : UniqueDiffOn ℝ D) (hcl : D ⊆ closure (interior D)) (hf : ContDiffOn ℝ 3 f D)
    (hw : ∀ w : List Bool, w.length ≤ 3 → ∀ p ∈ D, |wordPartial D w f p| ≤ B)
    (i j : ℕ) (hij : i+j ≤ 3) {p : ℝ × ℝ} (hp : p ∈ D) :
    |((partialU D)^[i] ((partialV D)^[j] f)) p| ≤ B := by
  let w := List.replicate i true ++ List.replicate j false
  have hl : w.length ≤ 3 := by simpa [w,List.count_replicate] using hij
  have h := hw w hl p hp
  rw [wordPartial_eq_canonical hD hcl w hf hl hp] at h
  simpa [w,List.count_replicate] using h

/-- Graph node BN-05f: the complete sum, both reciprocal
lower bounds and the full chart/inverse norm sum follow with one
compact-family constant. All pure-u and mixed third rows are derived
from the original xi-heavy and near-centre rows by FullJets. These
analytic inputs are explicitly not complete predecessor hypotheses. -/
theorem bn05f_on_polygon
    {Λ a δ m C A L μ K H : ℝ} {Htilde : ℝ → ℝ}
    {chart inverse : ℝ → ℝ → ℝ} {J : Set ℝ} {c X : ℝ → ℝ}
    {Ω r φ : ℝ → ℝ × ℝ → ℝ}
    (hδ : 0 < δ) (hm : 0 < m) (hC : 0 ≤ C) (hA : 0 ≤ A) (hL : 0 ≤ L)
    (hleft : ∀ ε ∈ J, a < c ε) (hright : ∀ ε ∈ J, c ε < X ε)
    (hspan : ∀ ε ∈ J, X ε-a ≤ L)
    (hs : ∀ ε ∈ J, IsDoubleNullSolution 3 Λ (bnc04Domain a (c ε) (X ε)) (Ω ε) (r ε) (φ ε))
    (hnorm : ∀ ε ∈ J, Model2.IsCenterNormalized (centreTriangle a (c ε)) (r ε))
    (hΩ : ∀ ε ∈ J, ∀ t ∈ Icc a (c ε), Ω ε (t,t)=1)
    (hrad : ∀ ε ∈ J, ∀ p ∈ bnc04Domain a (c ε) (X ε), m*(p.2-p.1) ≤ r ε p)
    (hXi : ∀ ε ∈ J, ∀ p ∈ bnc04Domain a (c ε) (X ε),
      ∀ f ∈ [r ε,φ ε,(fun q => Real.log (Ω ε q)),Ω ε],
      ∀ i ≤ 1, ∀ j, i+j ≤ 3 →
        |((partialU (bnc04Domain a (c ε) (X ε)))^[i]
          ((partialV (bnc04Domain a (c ε) (X ε)))^[j] f)) p| ≤ C)
    (hnear : ∀ ε ∈ J, ∀ p ∈ bnc04Domain a (c ε) (X ε), p.2-p.1 ≤ δ →
      |wordPartial (bnc04Domain a (c ε) (X ε)) [true,true] (φ ε) p| ≤ A ∧
      (∀ w : List Bool, w.length=3 →
        |wordPartial (bnc04Domain a (c ε) (X ε)) w (φ ε) p| ≤ A ∧
        |wordPartial (bnc04Domain a (c ε) (X ε)) w (fun q => Real.log (Ω ε q)) p| ≤ A))
    (hμ : 0 < μ)
    (hLower : ∀ ε ∈ J, ∀ p ∈ bnc04Domain a (c ε) (X ε),
      μ ≤ Ω ε p ∧ μ ≤ partialV (bnc04Domain a (c ε) (X ε)) (r ε) p)
    (hCharts : ∀ ε ∈ J,
      YClass.ckNorm 4 H (chart ε)+YClass.ckNorm 4 (Htilde ε) (inverse ε) ≤ K) :
    ∃ B > 0,
      (∀ ε ∈ J, ∀ p ∈ bnc04Domain a (c ε) (X ε),
        (∑ i ∈ Finset.range 4, ∑ j ∈ Finset.range (4-i),
          (|((partialU (bnc04Domain a (c ε) (X ε)))^[i]
              ((partialV (bnc04Domain a (c ε) (X ε)))^[j] (Ω ε))) p|+
           |((partialU (bnc04Domain a (c ε) (X ε)))^[i]
              ((partialV (bnc04Domain a (c ε) (X ε)))^[j] (r ε))) p|+
           |((partialU (bnc04Domain a (c ε) (X ε)))^[i]
              ((partialV (bnc04Domain a (c ε) (X ε)))^[j] (φ ε))) p|)) ≤ B ∧
        B⁻¹ ≤ Ω ε p ∧ B⁻¹ ≤ partialV (bnc04Domain a (c ε) (X ε)) (r ε) p) ∧
      ∀ ε ∈ J,
        YClass.ckNorm 4 H (chart ε)+YClass.ckNorm 4 (Htilde ε) (inverse ε) ≤ B := by
  obtain ⟨B,hB,jets⟩ := bn05f_all_jets_on_polygon hδ hm hC hA hL hleft hright hspan hs hnorm hΩ hrad hXi hnear
  have canonical (ε : ℝ) (hε : ε ∈ J) (i j : ℕ) (hij : i+j ≤ 3)
      (p : ℝ × ℝ) (hp : p ∈ bnc04Domain a (c ε) (X ε)) :
      |((partialU (bnc04Domain a (c ε) (X ε)))^[i]
        ((partialV (bnc04Domain a (c ε) (X ε)))^[j] (Ω ε))) p|+
      |((partialU (bnc04Domain a (c ε) (X ε)))^[i]
        ((partialV (bnc04Domain a (c ε) (X ε)))^[j] (r ε))) p|+
      |((partialU (bnc04Domain a (c ε) (X ε)))^[i]
        ((partialV (bnc04Domain a (c ε) (X ε)))^[j] (φ ε))) p| ≤ 3*B := by
    have hcl := (BnChainB.bncdU1_polygon_geometry (hleft ε hε) (hright ε hε)).1
    have hO := bn05f_canonical_of_words (hs ε hε).2.1 hcl (hs ε hε).2.2.1
      (fun w hw p hp => (jets ε hε w hw p hp).1) i j hij hp
    have hR := bn05f_canonical_of_words (hs ε hε).2.1 hcl
      ((hs ε hε).2.2.2.1.of_le (by norm_num))
      (fun w hw p hp => (jets ε hε w hw p hp).2.1) i j hij hp
    have hP := bn05f_canonical_of_words (hs ε hε).2.1 hcl (hs ε hε).2.2.2.2.1
      (fun w hw p hp => (jets ε hε w hw p hp).2.2) i j hij hp
    linarith
  exact bn05f_sum_assembly hμ
    (fun ε hε p hp i _ j hij => canonical ε hε i j hij p hp)
    (fun ε hε p hp j hj => canonical ε hε 2 j (by omega) p hp)
    (fun ε hε p hp => canonical ε hε 3 0 (by omega) p hp) hLower hCharts

end CriticalCollapse.BnChainC
