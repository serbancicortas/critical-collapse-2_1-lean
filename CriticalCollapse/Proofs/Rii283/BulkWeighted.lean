module

public import CriticalCollapse.Proofs.Rii283.BulkCalculus

@[expose] public section

namespace CriticalCollapse.Rii283.Bulk

open Set MeasureTheory

/-- Graph node P:bound-on-j-lemma#bulk-phi-product (arXiv v1 L.1657–1663):
weighted Cauchy–Schwarz on the exact source integration carrier, with opposite
real-power weights and explicit exponent accounting. -/
lemma weighted_product_le {n : ℕ} (hn : 4 ≤ n) {c Λ uIn u V A B a b d : ℝ}
    (hc : c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n)) (hΛ : Λ < 0)
    (hp : (u, V) ∈ regionIIV n c Λ uIn)
    (hnd : coordV n (vCurve c Λ u) < V)
    {f g : ℝ × ℝ → ℝ}
    (hf : ContinuousOn f (regionIIRect n c Λ uIn u V))
    (hg : ContinuousOn g (regionIIRect n c Λ uIn u V))
    (hF : (∫ t in u..uCurve c Λ (-|V| ^ (2 * n)),
      ∫ W in coordV n (vCurve c Λ t)..V, |t| ^ d * f (t, W) ^ 2) ≤ A * |u| ^ a)
    (hG : (∫ t in u..uCurve c Λ (-|V| ^ (2 * n)),
      ∫ W in coordV n (vCurve c Λ t)..V, |t| ^ (-d) * g (t, W) ^ 2) ≤ B * |u| ^ b) :
    (∫ t in u..uCurve c Λ (-|V| ^ (2 * n)),
      ∫ W in coordV n (vCurve c Λ t)..V, |f (t, W) * g (t, W)|) ≤
      ((A + B) / 2) * |u| ^ ((a + b) / 2) := by
  let D := regionIIRect n c Λ uIn u V
  have hgeom := SmallB151.regionIIRect_geometry hn hc hΛ hp hnd
  have hneg := hgeom.2.2.1
  let F : ℝ × ℝ → ℝ := fun q => |q.1| ^ (d / 2) * f q
  let G : ℝ × ℝ → ℝ := fun q => |q.1| ^ (-d / 2) * g q
  have hFc : ContinuousOn F D := (power_fst_continuous hneg (d / 2)).mul hf
  have hGc : ContinuousOn G D := (power_fst_continuous hneg (-d / 2)).mul hg
  have hsq (q : ℝ × ℝ) (hq : q ∈ D) (e : ℝ) (k : ℝ) :
      (|q.1| ^ (e / 2) * k) ^ 2 = |q.1| ^ e * k ^ 2 := by
    rw [mul_pow, ← Real.rpow_mul_natCast (abs_nonneg q.1)]
    norm_num
  have hEqF : (∫ t in u..uCurve c Λ (-|V| ^ (2 * n)),
      ∫ W in coordV n (vCurve c Λ t)..V, F (t, W) ^ 2) =
      ∫ t in u..uCurve c Λ (-|V| ^ (2 * n)),
        ∫ W in coordV n (vCurve c Λ t)..V, |t| ^ d * f (t, W) ^ 2 := by
    apply intervalIntegral.integral_congr
    intro t ht
    apply intervalIntegral.integral_congr
    intro W hW
    exact hsq (t, W) (hgeom.2.2.2.2 t ht W hW) d (f (t, W))
  have hEqG : (∫ t in u..uCurve c Λ (-|V| ^ (2 * n)),
      ∫ W in coordV n (vCurve c Λ t)..V, G (t, W) ^ 2) =
      ∫ t in u..uCurve c Λ (-|V| ^ (2 * n)),
        ∫ W in coordV n (vCurve c Λ t)..V, |t| ^ (-d) * g (t, W) ^ 2 := by
    apply intervalIntegral.integral_congr
    intro t ht
    apply intervalIntegral.integral_congr
    intro W hW
    exact hsq (t, W) (hgeom.2.2.2.2 t ht W hW) (-d) (g (t, W))
  have H := iterated_product_le hn hc hΛ hp hnd hFc hGc
    (hEqF.trans_le hF) (hEqG.trans_le hG)
  convert H using 1
  apply intervalIntegral.integral_congr
  intro t ht
  apply intervalIntegral.integral_congr
  intro W hW
  have hmem := hgeom.2.2.2.2 t ht W hW
  have ht0 : 0 < |t| := abs_pos.mpr (hneg (t, W) hmem).ne
  dsimp [F, G]
  congr 1
  symm
  calc
    _ = (|t| ^ (d / 2) * |t| ^ (-d / 2)) * (f (t, W) * g (t, W)) := by ring
    _ = _ := by
      rw [← Real.rpow_add ht0, show d / 2 + -d / 2 = 0 by ring, Real.rpow_zero, one_mul]

end CriticalCollapse.Rii283.Bulk
