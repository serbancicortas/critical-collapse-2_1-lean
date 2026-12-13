module

public import CriticalCollapse.Proofs.NonColl.RealEnergyCalculus

@[expose] public section

namespace CriticalCollapse.NonColl

open Set MeasureTheory DoubleNull RiiX2 Rii283

/-- Graph node L94-AUDIT (L1294-CLOSE §3.4, source L.1632–1675):
stronger real monomial weights preserve a bulk square estimate, with
its exact curve coefficient and scaling exponent. -/
theorem l94Audit_realMonomialSquare {c Λ uIn u v C δ a b d : ℝ}
    (hc : 3 / 4 ≤ c ^ 2) (hc1 : c ^ 2 < 1) (hΛ : Λ < 0)
    (hp : (u,v) ∈ regionII c Λ uIn) {f : ℝ × ℝ → ℝ} :
    let m := 1 / (2 * (1 - c ^ 2))
    let lo : ℝ → ℝ := fun t => l94VChart m (vCurve c Λ t)
    let V := l94VChart m v
    let hi := uCurve c Λ (inverseVChart m V)
    let S := (fun p : ℝ × ℝ => (p.1,l94VChart m p.2)) '' regionIIUVRect c Λ uIn u v
    let B := fun F : ℝ × ℝ → ℝ => ∫ t in u..hi, ∫ W in lo t..V, F (t,W)
    let K := Riid288.curveK c Λ ^ (1 - c ^ 2)
    ContinuousOn f S → B (fun p => |p.1| ^ d * f p ^ 2) ≤ C * |u| ^ δ →
    0 ≤ b → 0 ≤ a + (2 - alphaC c) * b - d →
    B (fun p => |p.1| ^ a * |p.2| ^ b * f p ^ 2) ≤
      C * K ^ b * |u| ^ (δ + a + (2 - alphaC c) * b - d) := by
  intro m lo V hi S B K hf hF hb ha
  let s := a + (2 - alphaC c) * b - d
  have hK : 0 < K := Real.rpow_pos_of_pos (Riid288.curveK_pos c hΛ) _
  have hX := abs_pos.mpr hp.2.1.ne
  have hneg := (l94Audit_realTriangle hc hc1 hΛ hp).2.2.1
  have hweight := l94Audit_realBulkWeights hc hc1 hΛ hp
  have hpow (p : ℝ × ℝ) (h : p ∈ S) :
      |p.1| ^ a * |p.2| ^ b * f p ^ 2 ≤
        (K ^ b * |u| ^ s) * (|p.1| ^ d * f p ^ 2) := by
    have hx := abs_pos.mpr (hneg p h).1.ne
    have hcurve := Real.rpow_le_rpow (abs_nonneg p.2) (hweight p h).2.2 hb
    rw [Real.mul_rpow hK.le (Real.rpow_nonneg hx.le _), ← Real.rpow_mul hx.le] at hcurve
    have hu := Real.rpow_le_rpow hx.le (hweight p h).2.1 ha
    calc
      _ ≤ (|p.1| ^ a * (K ^ b * |p.1| ^ ((2 - alphaC c) * b))) * f p ^ 2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcurve
          (Real.rpow_nonneg hx.le _)) (sq_nonneg _)
      _ = (K ^ b * |p.1| ^ s) * (|p.1| ^ d * f p ^ 2) := by
        have he : |p.1| ^ a * |p.1| ^ ((2 - alphaC c) * b) = |p.1| ^ s * |p.1| ^ d := by
          rw [← Real.rpow_add hx, ← Real.rpow_add hx]
          congr 1
          dsimp [s]
          ring
        calc
          _ = K ^ b * (|p.1| ^ a * |p.1| ^ ((2 - alphaC c) * b)) * f p ^ 2 := by ring
          _ = _ := by rw [he]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hu (Real.rpow_nonneg hK.le _)) (by positivity)
  have hfc : ContinuousOn (fun p => |p.1| ^ d * f p ^ 2) S :=
    (Bulk.power_fst_continuous (fun p h => (hneg p h).1) _).mul (hf.pow 2)
  have hmc : ContinuousOn (fun p => |p.1| ^ a * |p.2| ^ b * f p ^ 2) S :=
    ((Bulk.power_fst_continuous (fun p h => (hneg p h).1) _).mul
      (Bulk.power_snd_continuous (fun p h => (hneg p h).2) _)).mul (hf.pow 2)
  have H := l94Audit_realBulkMono hc hc1 hΛ hp hmc (continuousOn_const.mul hfc) hpow
  change B (fun p => |p.1| ^ a * |p.2| ^ b * f p ^ 2) ≤
    B (fun p => (K ^ b * |u| ^ s) * (|p.1| ^ d * f p ^ 2)) at H
  have heq : B (fun p => (K ^ b * |u| ^ s) * (|p.1| ^ d * f p ^ 2)) =
      (K ^ b * |u| ^ s) * B (fun p => |p.1| ^ d * f p ^ 2) := by
    dsimp only [B]
    simp_rw [intervalIntegral.integral_const_mul]
  rw [heq] at H
  refine (H.trans (mul_le_mul_of_nonneg_left hF (by positivity))).trans_eq ?_
  calc
    _ = C * K ^ b * (|u| ^ s * |u| ^ δ) := by ring
    _ = _ := by
      rw [← Real.rpow_add hX]
      congr 2
      dsimp [s]
      ring

/-- Graph node L94-AUDIT (L1294-CLOSE §3.4, source L.1632–1636,
L.1651–1652 and L.1670): real weighted mixed scalar products follow
from the literal A1/A2 energies on the compact source triangle. -/
theorem l94Audit_realMixedMonomial {c Λ uIn u v δ₁ δ₂ a b : ℝ}
    (hc : 3 / 4 ≤ c ^ 2) (hc1 : c ^ 2 < 1) (hΛ : Λ < 0)
    (hp : (u,v) ∈ regionII c Λ uIn) {eU eV : ℝ × ℝ → ℝ} :
    let m := 1 / (2 * (1 - c ^ 2))
    let lo : ℝ → ℝ := fun t => l94VChart m (vCurve c Λ t)
    let V := l94VChart m v
    let hi : ℝ → ℝ := fun W => uCurve c Λ (inverseVChart m W)
    let S := (fun p : ℝ × ℝ => (p.1,l94VChart m p.2)) '' regionIIUVRect c Λ uIn u v
    let B := fun F : ℝ × ℝ → ℝ => ∫ t in u..hi V, ∫ W in lo t..V, F (t,W)
    let K := Riid288.curveK c Λ ^ (1 - c ^ 2)
    ContinuousOn eU S → ContinuousOn eV S →
    B (fun p => |p.1|⁻¹ * eV p ^ 2) ≤ |u| ^ δ₁ →
    (∀ W ∈ Icc (lo u) V, (∫ t in u..hi W, |t| ^ (c ^ 2) * eU (t,W) ^ 2) ≤ |u| ^ δ₂) →
    0 ≤ b → c ^ 2 ≤ 2 * a + 1 + (2 - alphaC c) * (2 * b) →
    B (fun p => |p.1| ^ a * |p.2| ^ b * |eU p * eV p|) ≤
      ((1 + K * K ^ (2 * b)) / 2) *
        |u| ^ ((δ₁ + δ₂ + (2 - alphaC c) + 2 * a + 1 +
          (2 - alphaC c) * (2 * b) - c ^ 2) / 2) := by
  intro m lo V hi S B K heU heV hA1 hA2 hb ha
  have hneg := (l94Audit_realTriangle hc hc1 hΛ hp).2.2.1
  have hEU := (l94Audit_realIncomingBulk hc hc1 hΛ hp heU hA2).1
  have hG := l94Audit_realMonomialSquare (a := 2 * a + 1) (b := 2 * b)
    hc hc1 hΛ hp heU hEU (by linarith) (by linarith)
  let g : ℝ × ℝ → ℝ := fun p => (|p.1| ^ a * |p.2| ^ b) * eU p
  have hg : ContinuousOn g S :=
    ((Bulk.power_fst_continuous (fun p h => (hneg p h).1) a).mul
      (Bulk.power_snd_continuous (fun p h => (hneg p h).2) b)).mul heU
  have hG' : B (fun p => |p.1| ^ (-(-1 : ℝ)) * g p ^ 2) ≤
      K * K ^ (2 * b) *
        |u| ^ (δ₂ + (2 - alphaC c) + 2 * a + 1 + (2 - alphaC c) * (2 * b) - c ^ 2) := by
    have heq := l94Audit_realBulkCongr hc hc1 hΛ hp
      (f := fun p => |p.1| ^ (-(-1 : ℝ)) * g p ^ 2)
      (g := fun p => |p.1| ^ (2 * a + 1) * |p.2| ^ (2 * b) * eU p ^ 2) (by
        intro p hp
        dsimp only [g]
        rw [mul_pow, ← mul_assoc, Riia291.monomial_weighted_sq
          (abs_pos.mpr (hneg p hp).1.ne) (abs_pos.mpr (hneg p hp).2.ne) a b (-1)]
        congr 2
        ring)
    change B (fun p => |p.1| ^ (-(-1 : ℝ)) * g p ^ 2) = _ at heq
    rw [heq]
    dsimp only [K]
    convert hG using 1 <;> ring
  have H := l94Audit_realWeightedBulk (w := -1) (C := 1) (d := δ₁) hc hc1 hΛ hp heV hg
    (by simpa only [Real.rpow_neg_one,one_mul] using hA1) hG'
  have heq := l94Audit_realBulkCongr hc hc1 hΛ hp (f := fun p => |eV p * g p|)
    (g := fun p => |p.1| ^ a * |p.2| ^ b * |eU p * eV p|) (by
      intro p hp
      dsimp only [g]
      simp only [abs_mul,abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
      ring)
  change B (fun p => |eV p * g p|) = _ at heq
  change B (fun p => |eV p * g p|) ≤ _ at H
  rw [heq] at H
  convert H using 1 <;> ring

end CriticalCollapse.NonColl
