module

public import CriticalCollapse.Proofs.P66ExtB.Taylor
public import CriticalCollapse.Proofs.GGGou2.Identities
public import CriticalCollapse.Proofs.Bnc04b.RadiusJets

@[expose] public section
namespace CriticalCollapse.P66ExtB
open Set

/-- Graph node P66-CORNER (P66-CLOSE §4.2, C1): restricting a classical
function to a nondegenerate closed subinterval preserves its within jets,
including both endpoints. -/
theorem intervalJets_subset {k : ℕ} {S T : Set ℝ} (hST : S ⊆ T)
    (hS : UniqueDiffOn ℝ S) (hT : UniqueDiffOn ℝ T)
    {f : ℝ → ℝ} (hf : ContDiffOn ℝ k f T) {x : ℝ} (hx : x ∈ S) :
    iteratedDerivWithin k f S x = iteratedDerivWithin k f T x := by
  simp only [iteratedDerivWithin_eq_iteratedFDerivWithin,
    iteratedFDerivWithin_subset hST hS hT hf hx]

/-- Graph node P66-CORNER (P66-CLOSE §4.2, C1): attaining one smooth
outgoing datum on the negative interval forces the from-below frozen
corner jets to agree with its positive outgoing jets, including order zero.
The same lemma applies at k=3 to scalar/log-lapse and k=4 to radius. -/
theorem corner_traceJets {k : ℕ} {a b lo W : ℝ}
    (hab : a < b) (hlo : lo < 0) (hW : 0 < W)
    {F : ℝ × ℝ → ℝ} {d : ℝ → ℝ}
    (hF : ContDiffOn ℝ k F (Icc a b ×ˢ Icc lo 0))
    (hd : ContDiffOn ℝ k d (Icc lo W))
    (hdata : ∀ w ∈ Icc lo 0, F (b,w) = d w) :
    ∀ j ≤ k,
      ((partialV (Icc a b ×ˢ Icc lo 0))^[j] F) (b,0) =
        iteratedDerivWithin j d (Icc 0 W) 0 := by
  have hneg : UniqueDiffOn ℝ (Icc lo 0) := uniqueDiffOn_Icc hlo
  have hpos : UniqueDiffOn ℝ (Icc 0 W) := uniqueDiffOn_Icc hW
  have hall : UniqueDiffOn ℝ (Icc lo W) := uniqueDiffOn_Icc (hlo.trans hW)
  have hB := (uniqueDiffOn_Icc hab).prod hneg
  have h0n : (0 : ℝ) ∈ Icc lo 0 := ⟨hlo.le, le_rfl⟩
  have h0p : (0 : ℝ) ∈ Icc 0 W := ⟨le_rfl,hW.le⟩
  intro j hj
  have hdj : ContDiffOn ℝ j d (Icc lo W) := hd.of_le (by exact_mod_cast hj)
  rw [GGGou2.iterate_partialV_edge hneg hB (right_mem_Icc.mpr hab.le) j
    (hF.of_le (by exact_mod_cast hj)) 0 h0n,
    iteratedDerivWithin_congr hdata h0n]
  exact (intervalJets_subset (Icc_subset_Icc le_rfl hW.le) hneg hall hdj h0n).trans
    (intervalJets_subset (Icc_subset_Icc hlo.le le_rfl) hpos hall hdj h0p).symm

/-- Graph node P66-CORNER (P66-CLOSE §4.2, C2): propagate identified
corner jets through the full ingoing interval using the landed triangular
transport theorem. This lemma uses frozen partials on each side's domain. -/
theorem corner_transportJets {k : ℕ} {Λ : ℝ}
    (N : Bnc04b.AuxiliaryJetInterface k Λ)
    (hφ : ∀ j ≤ k, ((partialV (Icc N.a N.b ×ˢ N.J))^[j] N.left.φ) (N.b,N.x0) =
      ((partialV (Icc N.a N.b ×ˢ N.K))^[j] N.right.φ) (N.b,N.x0))
    (hω : ∀ j ≤ k, ((partialV (Icc N.a N.b ×ˢ N.J))^[j]
      (fun p => Real.log (N.left.Ω2 p))) (N.b,N.x0) =
      ((partialV (Icc N.a N.b ×ˢ N.K))^[j]
        (fun p => Real.log (N.right.Ω2 p))) (N.b,N.x0))
    (hr : partialV (Icc N.a N.b ×ˢ N.J) N.left.r (N.b,N.x0) =
      partialV (Icc N.a N.b ×ˢ N.K) N.right.r (N.b,N.x0)) :
    ∀ u ∈ Icc N.a N.b,
      (∀ j ≤ k+1, ((partialV (Icc N.a N.b ×ˢ N.J))^[j] N.left.r) (u,N.x0) =
        ((partialV (Icc N.a N.b ×ˢ N.K))^[j] N.right.r) (u,N.x0)) ∧
      (∀ j ≤ k, ((partialV (Icc N.a N.b ×ˢ N.J))^[j]
        (fun p => Real.log (N.left.Ω2 p))) (u,N.x0) =
        ((partialV (Icc N.a N.b ×ˢ N.K))^[j]
          (fun p => Real.log (N.right.Ω2 p))) (u,N.x0)) ∧
      (∀ j ≤ k, ((partialV (Icc N.a N.b ×ˢ N.J))^[j] N.left.φ) (u,N.x0) =
        ((partialV (Icc N.a N.b ×ˢ N.K))^[j] N.right.φ) (u,N.x0)) :=
  Bnc04b.auxiliaryVanishingJets_transport_of_initial N hφ hω hr

/-- Graph node P:exterior-region-epsilon-proposition#renormalized-psi-eps
(TeX L.2796): the source sum is exactly the quadratic remainder used here. -/
theorem exteriorPsi_eq_sum (f : ℝ → ℝ) (a : ℕ → ℝ) (w : ℝ) :
    exteriorPsi f a w = f w -
      ∑ i ∈ Finset.range 3, w ^ i / (i.factorial : ℝ) * a i := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial,
    Nat.cast_one, Nat.cast_mul, pow_zero, pow_one, div_one, one_mul,
    zero_add, exteriorPsi]
  ring

/-- Graph node P:exterior-region-epsilon-proposition#renormalized-psi-eps
(TeX L.2795–2802; P66-CLOSE §4.2): the three printed outgoing remainder
bounds with the actual from-below frozen scalar jets. Corner agreement is
derived from attaining the common C3 datum, rather than assumed. This is
a component reduction for the actual STRIP2-G and TRANS instance. -/
theorem renormalizedPsiEps_fromClosedStrip {a b lo W C U β : ℝ}
    (hab : a < b) (hlo : lo < 0) (hW : 0 < W) (hC : 0 ≤ C)
    {F : ℝ × ℝ → ℝ} {d : ℝ → ℝ}
    (hStrip : ContDiffOn ℝ 3 F (Icc a b ×ˢ Icc lo 0))
    (hDatum : ContDiffOn ℝ 3 d (Icc lo W))
    (hData : ∀ w ∈ Icc lo 0, F (b,w) = d w)
    (hThird : ∀ w ∈ Icc 0 W,
      |iteratedDerivWithin 3 d (Icc 0 W) w| ≤ C * |U| ^ (3 * β)) :
    let ψ := exteriorPsi d (fun j => ((partialV (Icc a b ×ˢ Icc lo 0))^[j] F) (b,0))
    ∀ w ∈ Icc 0 W,
      |ψ w| ≤ C * w ^ 3 * |U| ^ (3 * β) ∧
      |derivWithin ψ (Icc 0 W) w| ≤ C * w ^ 2 * |U| ^ (3 * β) ∧
      |iteratedDerivWithin 2 ψ (Icc 0 W) w| ≤ C * w * |U| ^ (3 * β) := by
  have hj := corner_traceJets (k := 3) hab hlo hW hStrip hDatum hData
  have hdpos := hDatum.mono (Icc_subset_Icc hlo.le le_rfl)
  have hM : 0 ≤ C * |U| ^ (3 * β) := by positivity
  have hb := exteriorPsi_taylor hW hM hdpos hThird
    (fun j hj2 => hj j (by omega))
  dsimp only
  intro w hw
  simpa only [mul_assoc, mul_left_comm, mul_comm] using hb w hw

end CriticalCollapse.P66ExtB
