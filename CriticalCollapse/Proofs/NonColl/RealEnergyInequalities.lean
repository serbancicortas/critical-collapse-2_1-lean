module

public import CriticalCollapse.Proofs.NonColl.RealBootstrapWave
public import CriticalCollapse.Proofs.NonColl.RealEnergyCalculus

@[expose] public section

namespace CriticalCollapse.NonColl

open Set MeasureTheory DoubleNull RiiX2 Rii283 Riixi300

/-- Graph node L94-AUDIT (L1294-CLOSE §3.3; source L.1512–1533):
the two signed balances give the outgoing coercive energy and incoming
energy inequalities on the actual real chart. The factors `2*m` from the
coordinate change are retained. No integer-parameter estimate is used. -/
theorem l94Audit_realEnergyInequalities {c Λ uIn u v : ℝ}
    (hc : 3 / 4 ≤ c ^ 2) (hc1 : c ^ 2 < 1) (hΛ : Λ < 0)
    (hp : (u,v) ∈ regionII c Λ uIn) (hwidth : vCurve c Λ u < v) :
    let m := 1 / (2 * (1 - c ^ 2))
    let κ := m * (4 : ℝ) ^ (-2 * c ^ 2) * |Λ| / (c ^ 2 + 2)
    let a : ℝ → ℝ := fun t => l94VChart m (vCurve c Λ t)
    let V := l94VChart m v
    let b : ℝ → ℝ := fun W => uCurve c Λ (inverseVChart m W)
    let S := (fun q : ℝ × ℝ => (q.1,l94VChart m q.2)) '' regionIIUVRect c Λ uIn u v
    let B := fun F : ℝ × ℝ → ℝ => ∫ t in u..b V, ∫ W in a t..V, F (t,W)
    ∀ ψ Err : ℝ × ℝ → ℝ, ContDiffOn ℝ 2 ψ S →
    (∀ q ∈ S,
      2 * partialU S (partialV S ψ) q - |q.1|⁻¹ * partialV S ψ q +
        (2 * m * |q.1|⁻¹ * |q.2| ^ (2 * m - 1) + κ * |q.1| ^ (c ^ 2 + 1)) * partialU S ψ q =
      (2 * m * |q.2| ^ (2 * m - 1)) * Err q) →
    let eU := partialU S ψ
    let eV := partialV S ψ
    let G := fun q : ℝ × ℝ => |q.2| ^ (2 * m - 1) * Err q
    ((∫ W in a u..V, eV (u,W) ^ 2) + B (fun q => |q.1|⁻¹ * eV q ^ 2) ≤
      (∫ W in a u..V, eV (b W,W) ^ 2) +
        κ * B (fun q => |q.1| ^ (c ^ 2 + 1) * |eU q * eV q|) +
        2 * m * B (fun q => |q.1|⁻¹ * |q.2| ^ (2 * m - 1) * |eU q * eV q|) +
        2 * m * B (fun q => |G q * eV q|)) ∧
    ((∫ t in u..b V, |t| ^ (c ^ 2) * eU (t,V) ^ 2) ≤
      (∫ t in u..b V, |t| ^ (c ^ 2) * eU (t,a t) ^ 2) +
        B (fun q => |q.1| ^ (c ^ 2 - 1) * |eU q * eV q|) +
        2 * m * B (fun q => |q.1| ^ (c ^ 2) * |G q * eU q|)) := by
  intro m κ a V b S B ψ Err hψ hEq eU eV G
  have hm : 0 < m := (l94Audit_sourceParameters hc hc1).2.1
  have hcn : c ≠ 0 := (l94Audit_sourceParameters hc hc1).2.2.2
  have hκ : 0 ≤ κ := by dsimp only [κ]; positivity
  obtain ⟨hu,hV,hneg,hvert,hhor,hUnique⟩ := l94Audit_realTriangle hc hc1 hΛ hp
  have hS : UniqueDiffOn ℝ S := hUnique
    ((l94Audit_realChartDiffeomorphism hm 1).strictMonoOn
      (vCurve_neg_of_neg hcn hΛ hp.2.1) hp.2.2.2 hwidth)
  have hint := l94Audit_realTriangleInterior hc hc1 hΛ hp hwidth
  have heU : ContinuousOn eU S := (contDiffOn_partialU (n := 1) hψ hS).continuousOn
  have heV : ContinuousOn eV S := (contDiffOn_partialV (n := 1) hψ hS).continuousOn
  have heUV : ContinuousOn (partialU S (partialV S ψ)) S :=
    (contDiffOn_partialU (n := 0) (contDiffOn_partialV (n := 1) hψ hS) hS).continuousOn
  have hpow (e : ℝ) : ContinuousOn (fun q : ℝ × ℝ => |q.1| ^ e) S :=
    Bulk.power_fst_continuous (fun q hq => (hneg q hq).1) e
  have hrho : ContinuousOn (fun q : ℝ × ℝ => |q.2| ^ (2 * m - 1)) S :=
    Bulk.power_snd_continuous (fun q hq => (hneg q hq).2) _
  have hinv : ContinuousOn (fun q : ℝ × ℝ => |q.1|⁻¹) S := by
    simpa only [Real.rpow_neg_one] using hpow (-1)
  have hG : ContinuousOn G S := by
    have H := ((heUV.const_mul 2).sub (hinv.mul heV)).add
      (((hinv.const_mul (2 * m)).mul hrho).add ((hpow (c ^ 2 + 1)).const_mul κ) |>.mul heU)
    apply (H.div_const (2 * m)).congr
    intro q hq
    dsimp only [G]
    have Hq := hEq q hq
    apply (eq_div_iff (by positivity : 2 * m ≠ 0)).2
    convert Hq.symm using 1 <;> (try simp only [Pi.add_apply,Pi.sub_apply,Pi.mul_apply,eU,eV]) <;> ring
  let Q := fun q : ℝ × ℝ => |q.1|⁻¹ * eV q ^ 2
  let T := fun q : ℝ × ℝ => κ * |q.1| ^ (c ^ 2 + 1) * |eU q * eV q| +
    2 * m * |q.1|⁻¹ * |q.2| ^ (2 * m - 1) * |eU q * eV q| + 2 * m * |G q * eV q|
  let H := fun q : ℝ × ℝ => -|q.1|⁻¹ * eV q ^ 2 +
    κ * |q.1| ^ (c ^ 2 + 1) * eU q * eV q +
    2 * m * |q.1|⁻¹ * |q.2| ^ (2 * m - 1) * eU q * eV q -
    2 * m * |q.2| ^ (2 * m - 1) * Err q * eV q
  have hQ : ContinuousOn Q S := hinv.mul (heV.pow 2)
  have hT : ContinuousOn T S :=
    ((((hpow (c ^ 2 + 1)).const_mul κ).mul (heU.mul heV).abs).add
      ((((hinv.const_mul (2 * m)).mul hrho).mul (heU.mul heV).abs))).add
      ((hG.mul heV).abs.const_mul (2 * m))
  have hH : ContinuousOn H S := by
    have h₁ := hQ.neg.add (((hpow (c ^ 2 + 1)).const_mul κ).mul (heU.mul heV))
    have h₂ := h₁.add ((((hinv.const_mul (2 * m)).mul hrho).mul (heU.mul heV)))
    have Hc := h₂.sub ((hG.mul heV).const_mul (2 * m))
    exact Hc.congr (fun q _ => by simp only [H,Q,G,Pi.add_apply,Pi.mul_apply,Pi.sub_apply,Pi.neg_apply,Pi.pow_apply]; ring)
  have hmono : B H ≤ B (fun q => -Q q + T q) :=
    l94Audit_realBulkMono hc hc1 hΛ hp hH (hQ.neg.add hT) (by
      intro q hq
      have h₁ := mul_le_mul_of_nonneg_left (le_abs_self (eU q * eV q))
        (show 0 ≤ κ * |q.1| ^ (c ^ 2 + 1) by positivity)
      have h₂ := mul_le_mul_of_nonneg_left (le_abs_self (eU q * eV q))
        (show 0 ≤ 2 * m * |q.1|⁻¹ * |q.2| ^ (2 * m - 1) by positivity)
      have h₃ := mul_le_mul_of_nonneg_left (neg_le_abs (G q * eV q)) (show 0 ≤ 2 * m by positivity)
      simp only [H,Q,T,Pi.add_apply,Pi.mul_apply,Pi.sub_apply,Pi.neg_apply]
      dsimp only [G] at h₃
      nlinarith only [h₁,h₂,h₃])
  have hsplit : B (fun q => -Q q + T q) = -B Q + B T := by
    have HH := l94Audit_realBulkAdd hc hc1 hΛ hp hQ.neg hT
    change B (fun q => -Q q + T q) = B (fun q => -Q q) + B T at HH
    rw [HH]
    simp only [B,intervalIntegral.integral_neg]
  have hbV : b V < 0 := (hneg (b V,V) ((hhor V ⟨hV,le_rfl⟩).2.2 _ ⟨hu,le_rfl⟩)).1
  have haC : ContinuousOn a (Icc u (b V)) := by
    have hβ : 0 < 2 - alphaC c := by
      unfold alphaC
      nlinarith [mul_pos (sub_pos.mpr hc1) (show 0 < c ^ 2 + 2 by positivity)]
    have Hc : ContinuousOn (fun t => -(Riid288.curveK c Λ ^ (1 - c ^ 2) * |t| ^ (2 - alphaC c)))
        (Icc u (b V)) := (SmallB151.continuous_negPow hβ.le).continuousOn
    exact Hc.congr (fun t ht => l94Audit_realChartCurve hcn hc1 hΛ (ht.2.trans_lt hbV))
  have hbC : ContinuousOn b (Icc (a u) V) := by
    have huC : Continuous (uCurve c Λ) := by
      unfold uCurve
      exact (continuous_const.mul (continuous_abs.rpow_const (fun _ => Or.inr (by unfold alphaC; positivity)))).neg
    exact (huC.continuousOn.comp (l94Audit_inverseSmooth m).continuousOn
      (fun W _ => mem_univ _)).mono (fun W hW => hW.2.trans_lt
        ((l94Audit_realChartDiffeomorphism hm 1).mapsTo hp.2.2.2))
  have hv0 := ((heV.comp (continuousOn_const.prodMk continuousOn_id)
    (fun W hW => (hhor W hW).2.2 _ ⟨le_rfl,(hhor W hW).1⟩)).pow 2).intervalIntegrable_of_Icc
      (μ := volume) hV
  have hvb := ((heV.comp (hbC.prodMk continuousOn_id)
    (fun W hW => (hhor W hW).2.2 _ ⟨(hhor W hW).1,le_rfl⟩)).pow 2).intervalIntegrable_of_Icc
      (μ := volume) hV
  have hweightU : ContinuousOn (fun t : ℝ => |t| ^ (c ^ 2)) (Icc u (b V)) :=
    continuous_abs.continuousOn.rpow_const (fun t ht => Or.inl (abs_ne_zero.mpr (ht.2.trans_lt hbV).ne))
  have hu0 := (hweightU.mul ((heU.comp (continuousOn_id.prodMk continuousOn_const)
    (fun t ht => (hvert t ht).2.2 _ ⟨(hvert t ht).2.1,le_rfl⟩)).pow 2)).intervalIntegrable_of_Icc
      (μ := volume) hu
  have hub := (hweightU.mul ((heU.comp (continuousOn_id.prodMk haC)
    (fun t ht => (hvert t ht).2.2 _ ⟨le_rfl,(hvert t ht).2.1⟩)).pow 2)).intervalIntegrable_of_Icc
      (μ := volume) hu
  have hDV := (l94Audit_realEnergyDV m c κ ψ Err hS hψ hEq).2 u V b a (by
    intro W hW t ht
    rw [uIcc_of_le hV] at hW
    rw [uIcc_of_le (hhor W hW).1] at ht
    exact (hhor W hW).2.2 t ht)
  have hswap := (l94Audit_realFubini hm hcn hΛ hp hH).2.2
  change (∫ W in a u..V, (eV (u,W) ^ 2 - eV (b W,W) ^ 2)) = _ at hDV
  change IntervalIntegrable (fun W => eV (u,W) ^ 2) volume (a u) V at hv0
  change IntervalIntegrable (fun W => eV (b W,W) ^ 2) volume (a u) V at hvb
  rw [intervalIntegral.integral_sub hv0 hvb] at hDV
  change _ = B H at hswap
  rw [hswap] at hDV
  have hDU := (l94Audit_realEnergyDu m c κ ψ Err hS hint
    (fun q hq => (hneg q hq).1) hψ hEq).2 u V b a (by
      intro t ht W hW
      rw [uIcc_of_le hu] at ht
      rw [uIcc_of_le (hvert t ht).2.1] at hW
      exact (hvert t ht).2.2 W hW)
  change (∫ t in u..b V, (|t| ^ (c ^ 2) * eU (t,V) ^ 2 - |t| ^ (c ^ 2) * eU (t,a t) ^ 2)) = _ at hDU
  change IntervalIntegrable (fun t => |t| ^ (c ^ 2) * eU (t,V) ^ 2) volume u (b V) at hu0
  change IntervalIntegrable (fun t => |t| ^ (c ^ 2) * eU (t,a t) ^ 2) volume u (b V) at hub
  rw [intervalIntegral.integral_sub hu0 hub] at hDU
  let J := fun q : ℝ × ℝ =>
    -(κ * |q.1| ^ (2 * c ^ 2 + 1) + 2 * m * |q.1| ^ (c ^ 2 - 1) * |q.2| ^ (2 * m - 1)) * eU q ^ 2 +
      |q.1| ^ (c ^ 2 - 1) * eU q * eV q + 2 * m * |q.1| ^ (c ^ 2) * |q.2| ^ (2 * m - 1) * Err q * eU q
  let N := fun q : ℝ × ℝ => |q.1| ^ (c ^ 2 - 1) * |eU q * eV q| + 2 * m * |q.1| ^ (c ^ 2) * |G q * eU q|
  have hJ : ContinuousOn J S := by
    have Hc := (((((hpow (2 * c ^ 2 + 1)).const_mul κ).add
      ((((hpow (c ^ 2 - 1)).const_mul (2 * m)).mul hrho))).neg.mul (heU.pow 2)).add
      ((hpow (c ^ 2 - 1)).mul (heU.mul heV))) |>.add
      (((hpow (c ^ 2)).mul (hG.mul heU)).const_mul (2 * m))
    exact Hc.congr (fun q _ => by simp only [J,G,Pi.add_apply,Pi.mul_apply,Pi.sub_apply,Pi.neg_apply,Pi.pow_apply]; ring)
  have hN : ContinuousOn N S := ((hpow (c ^ 2 - 1)).mul (heU.mul heV).abs).add
    ((((hpow (c ^ 2)).const_mul (2 * m)).mul (hG.mul heU).abs))
  have hmonoU : B J ≤ B N := l94Audit_realBulkMono hc hc1 hΛ hp hJ hN (by
    intro q hq
    have h₁ := mul_le_mul_of_nonneg_left (le_abs_self (eU q * eV q))
      (Real.rpow_nonneg (abs_nonneg q.1) (c ^ 2 - 1))
    have h₂ := mul_le_mul_of_nonneg_left (le_abs_self (G q * eU q))
      (show 0 ≤ 2 * m * |q.1| ^ (c ^ 2) by positivity)
    have h₃ : 0 ≤ (κ * |q.1| ^ (2 * c ^ 2 + 1) +
        2 * m * |q.1| ^ (c ^ 2 - 1) * |q.2| ^ (2 * m - 1)) * eU q ^ 2 := by positivity
    simp only [J,N,Pi.add_apply,Pi.mul_apply,Pi.sub_apply,Pi.neg_apply]
    dsimp only [G] at h₂
    nlinarith only [h₁,h₂,h₃])
  change _ = B J at hDU
  rw [hsplit] at hmono
  have hT₁ := ((hpow (c ^ 2 + 1)).const_mul κ).mul (heU.mul heV).abs
  have hT₂ := (((hinv.const_mul (2 * m)).mul hrho).mul (heU.mul heV).abs)
  have hT₃ := (hG.mul heV).abs.const_mul (2 * m)
  have hTsplit := l94Audit_realBulkAdd hc hc1 hΛ hp (hT₁.add hT₂) hT₃
  have hTsplit' := l94Audit_realBulkAdd hc hc1 hΛ hp hT₁ hT₂
  change B T = _ at hTsplit
  change B (fun q => κ * |q.1| ^ (c ^ 2 + 1) * |eU q * eV q| +
    2 * m * |q.1|⁻¹ * |q.2| ^ (2 * m - 1) * |eU q * eV q|) = _ at hTsplit'
  change B T = B (fun q => κ * |q.1| ^ (c ^ 2 + 1) * |eU q * eV q| +
    2 * m * |q.1|⁻¹ * |q.2| ^ (2 * m - 1) * |eU q * eV q|) + B (fun q => 2 * m * |G q * eV q|) at hTsplit
  rw [hTsplit'] at hTsplit
  have hTlin : B T = κ * B (fun q => |q.1| ^ (c ^ 2 + 1) * |eU q * eV q|) +
      2 * m * B (fun q => |q.1|⁻¹ * |q.2| ^ (2 * m - 1) * |eU q * eV q|) +
      2 * m * B (fun q => |G q * eV q|) := by
    simpa only [B,Pi.add_apply,Pi.mul_apply,mul_assoc,intervalIntegral.integral_const_mul] using hTsplit
  have hNsplit := l94Audit_realBulkAdd hc hc1 hΛ hp
    ((hpow (c ^ 2 - 1)).mul (heU.mul heV).abs)
    ((((hpow (c ^ 2)).const_mul (2 * m)).mul (hG.mul heU).abs))
  have hNlin : B N = B (fun q => |q.1| ^ (c ^ 2 - 1) * |eU q * eV q|) +
      2 * m * B (fun q => |q.1| ^ (c ^ 2) * |G q * eU q|) := by
    simpa only [N,B,Pi.add_apply,Pi.mul_apply,mul_assoc,intervalIntegral.integral_const_mul] using hNsplit
  constructor
  · have Hout : (∫ W in a u..V, eV (u,W) ^ 2) + B Q ≤
        (∫ W in a u..V, eV (b W,W) ^ 2) + B T := by linarith
    rw [hTlin] at Hout
    convert Hout using 1 <;> ring
  · have Hin : (∫ t in u..b V, |t| ^ (c ^ 2) * eU (t,V) ^ 2) ≤
        (∫ t in u..b V, |t| ^ (c ^ 2) * eU (t,a t) ^ 2) + B N := by linarith
    rw [hNlin] at Hin
    convert Hin using 1 <;> ring

end CriticalCollapse.NonColl
