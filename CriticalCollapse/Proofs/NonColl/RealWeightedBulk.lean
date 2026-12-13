module

public import CriticalCollapse.Proofs.NonColl.RealChartBulkPowers
public import CriticalCollapse.Proofs.Rii283.BulkCalculus
public import CriticalCollapse.Proofs.Rii283.BulkPointwise

@[expose] public section

namespace CriticalCollapse.NonColl

open Set MeasureTheory RiiX2 Rii283

private theorem realBulkAdd {c Λ uIn u v : ℝ}
    (hc : 3 / 4 ≤ c ^ 2) (hc1 : c ^ 2 < 1) (hΛ : Λ < 0)
    (hp : (u,v) ∈ regionII c Λ uIn) {f g : ℝ × ℝ → ℝ} :
    let m := 1 / (2 * (1 - c ^ 2))
    let a : ℝ → ℝ := fun t => l94VChart m (vCurve c Λ t)
    let V := l94VChart m v
    let b := uCurve c Λ (inverseVChart m V)
    let S := (fun p : ℝ × ℝ => (p.1,l94VChart m p.2)) '' regionIIUVRect c Λ uIn u v
    let B := fun F : ℝ × ℝ → ℝ => ∫ t in u..b, ∫ W in a t..V, F (t,W)
    ContinuousOn f S → ContinuousOn g S →
    B (fun p => f p + g p) = B f + B g := by
  intro m a V b S B hf hg
  have hcn : c ≠ 0 := by intro hz; norm_num [hz] at hc
  have hm : 0 < m := by dsimp [m]; positivity
  obtain ⟨hub, _, _, hvert, _, _⟩ := l94Audit_realTriangle hc hc1 hΛ hp
  have hfi := (l94Audit_realFubini hm hcn hΛ hp hf).2.1
  have hgi := (l94Audit_realFubini hm hcn hΛ hp hg).2.1
  dsimp only [B]
  rw [← intervalIntegral.integral_add hfi hgi]
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le hub] at ht
  obtain ⟨_, ha, hmem⟩ := hvert t ht
  have hf' := (hf.comp (continuousOn_const.prodMk continuousOn_id) hmem).intervalIntegrable_of_Icc
    (μ := volume) ha
  have hg' := (hg.comp (continuousOn_const.prodMk continuousOn_id) hmem).intervalIntegrable_of_Icc
    (μ := volume) ha
  exact intervalIntegral.integral_add hf' hg'

private theorem realBulkMono {c Λ uIn u v : ℝ}
    (hc : 3 / 4 ≤ c ^ 2) (hc1 : c ^ 2 < 1) (hΛ : Λ < 0)
    (hp : (u,v) ∈ regionII c Λ uIn) {f g : ℝ × ℝ → ℝ} :
    let m := 1 / (2 * (1 - c ^ 2))
    let a : ℝ → ℝ := fun t => l94VChart m (vCurve c Λ t)
    let V := l94VChart m v
    let b := uCurve c Λ (inverseVChart m V)
    let S := (fun p : ℝ × ℝ => (p.1,l94VChart m p.2)) '' regionIIUVRect c Λ uIn u v
    let B := fun F : ℝ × ℝ → ℝ => ∫ t in u..b, ∫ W in a t..V, F (t,W)
    ContinuousOn f S → ContinuousOn g S → (∀ p ∈ S, f p ≤ g p) →
    B f ≤ B g := by
  intro m a V b S B hf hg h
  have hcn : c ≠ 0 := by intro hz; norm_num [hz] at hc
  have hm : 0 < m := by dsimp [m]; positivity
  obtain ⟨hub, _, _, hvert, _, _⟩ := l94Audit_realTriangle hc hc1 hΛ hp
  have hfi := (l94Audit_realFubini hm hcn hΛ hp hf).2.1
  have hgi := (l94Audit_realFubini hm hcn hΛ hp hg).2.1
  refine intervalIntegral.integral_mono_on hub hfi hgi (fun t ht => ?_)
  obtain ⟨_, ha, hmem⟩ := hvert t ht
  have hf' := (hf.comp (continuousOn_const.prodMk continuousOn_id) hmem).intervalIntegrable_of_Icc
    (μ := volume) ha
  have hg' := (hg.comp (continuousOn_const.prodMk continuousOn_id) hmem).intervalIntegrable_of_Icc
    (μ := volume) ha
  exact intervalIntegral.integral_mono_on ha hf' hg' (fun W hW => h (t,W) (hmem W hW))

/-- Graph node L94-AUDIT (L1294-CLOSE §3.2–3.4, source L.1598–1604):
the weighted product of two bulk factors is controlled by the opposite
weighted square integrals, with the mean of their real scaling exponents. -/
theorem l94Audit_realWeightedBulk {c Λ uIn u v C D d e w : ℝ}
    (hc : 3 / 4 ≤ c ^ 2) (hc1 : c ^ 2 < 1) (hΛ : Λ < 0)
    (hp : (u,v) ∈ regionII c Λ uIn) {f g : ℝ × ℝ → ℝ} :
    let m := 1 / (2 * (1 - c ^ 2))
    let a : ℝ → ℝ := fun t => l94VChart m (vCurve c Λ t)
    let V := l94VChart m v
    let b := uCurve c Λ (inverseVChart m V)
    let S := (fun p : ℝ × ℝ => (p.1,l94VChart m p.2)) '' regionIIUVRect c Λ uIn u v
    let B := fun F : ℝ × ℝ → ℝ => ∫ t in u..b, ∫ W in a t..V, F (t,W)
    ContinuousOn f S → ContinuousOn g S →
    B (fun p => |p.1| ^ w * f p ^ 2) ≤ C * |u| ^ d →
    B (fun p => |p.1| ^ (-w) * g p ^ 2) ≤ D * |u| ^ e →
    B (fun p => |f p * g p|) ≤ ((C + D) / 2) * |u| ^ ((d + e) / 2) := by
  intro m a V b S B hf hg hF hG
  obtain ⟨hub, _, hneg, hvert, _, _⟩ := l94Audit_realTriangle hc hc1 hΛ hp
  have hX := abs_pos.mpr hp.2.1.ne
  let s := |u| ^ ((e - d) / 2)
  have hs := Real.rpow_pos_of_pos hX ((e - d) / 2)
  let F : ℝ × ℝ → ℝ := fun p => |p.1| ^ w * f p ^ 2
  let G : ℝ × ℝ → ℝ := fun p => |p.1| ^ (-w) * g p ^ 2
  have hfc : ContinuousOn F S := (Bulk.power_fst_continuous (fun p h => (hneg p h).1) w).mul (hf.pow 2)
  have hgc : ContinuousOn G S := (Bulk.power_fst_continuous (fun p h => (hneg p h).1) (-w)).mul (hg.pow 2)
  have hpoint (p : ℝ × ℝ) (h : p ∈ S) :
      2 * |f p * g p| ≤ s * F p + s⁻¹ * G p := by
    have ht := abs_pos.mpr (hneg p h).1.ne
    let z := s * |p.1| ^ w
    have hz := mul_pos hs (Real.rpow_pos_of_pos ht w)
    have hG' : s⁻¹ * G p = z⁻¹ * g p ^ 2 := by
      dsimp [G,z]
      rw [Real.rpow_neg ht.le, mul_inv_rev]
      ring
    rw [hG', abs_mul]
    change 2 * (|f p| * |g p|) ≤ s * (|p.1| ^ w * f p ^ 2) + z⁻¹ * g p ^ 2
    conv_rhs => lhs; rw [← mul_assoc]
    change _ ≤ z * f p ^ 2 + z⁻¹ * g p ^ 2
    have hsquare := sq_nonneg (z * |f p| - |g p|)
    simp only [sub_sq, mul_pow, sq_abs] at hsquare
    have heq : z * f p ^ 2 + z⁻¹ * g p ^ 2 = (z ^ 2 * f p ^ 2 + g p ^ 2) / z := by
      field_simp [hz.ne']
    rw [heq, le_div_iff₀ hz]
    nlinarith only [hsquare]
  have hmono := realBulkMono hc hc1 hΛ hp
    (continuousOn_const.mul (hf.mul hg).abs)
    ((continuousOn_const.mul hfc).add (continuousOn_const.mul hgc)) hpoint
  change B (fun p => 2 * |f p * g p|) ≤ B (fun p => s * F p + s⁻¹ * G p) at hmono
  have hadd := realBulkAdd hc hc1 hΛ hp
    (f := fun p => s * F p) (g := fun p => s⁻¹ * G p)
    (continuousOn_const.mul hfc) (continuousOn_const.mul hgc)
  change B (fun p => s * F p + s⁻¹ * G p) = B (fun p => s * F p) + B (fun p => s⁻¹ * G p) at hadd
  rw [hadd] at hmono
  have hscale (k : ℝ) (f : ℝ × ℝ → ℝ) : B (fun p => k * f p) = k * B f := by
    dsimp only [B]
    simp_rw [intervalIntegral.integral_const_mul]
  rw [hscale 2 (fun p => |f p * g p|), hscale s F, hscale s⁻¹ G] at hmono
  have hbounds := add_le_add (mul_le_mul_of_nonneg_left hF hs.le)
    (mul_le_mul_of_nonneg_left hG (inv_nonneg.mpr hs.le))
  have hcomb : s * (C * |u| ^ d) + s⁻¹ * (D * |u| ^ e) =
      (C + D) * |u| ^ ((d + e) / 2) := by
    dsimp [s]
    rw [← Real.rpow_neg hX.le]
    calc
      _ = C * (|u| ^ ((e - d) / 2) * |u| ^ d) +
          D * (|u| ^ (-((e - d) / 2)) * |u| ^ e) := by ring
      _ = _ := by rw [← Real.rpow_add hX, ← Real.rpow_add hX]; ring_nf
  rw [hcomb] at hbounds
  linarith only [hmono.trans hbounds]

private theorem realJProductPointwise {f g x y a b L : ℝ}
    (hL : 0 ≤ L) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hf : |f - x| ≤ L * a) (hg : |g - y| ≤ L * b) :
    |f * g| ≤ (L + 1) ^ 2 * (a * b + |x| * b + |y| * a + |y| * |x|) := by
  have hf' : |f| ≤ L * a + |x| := by
    calc
      |f| = |(f - x) + x| := congrArg abs (by ring)
      _ ≤ |f - x| + |x| := abs_add_le _ _
      _ ≤ _ := add_le_add hf le_rfl
  have hg' : |g| ≤ L * b + |y| := by
    calc
      |g| = |(g - y) + y| := congrArg abs (by ring)
      _ ≤ |g - y| + |y| := abs_add_le _ _
      _ ≤ _ := add_le_add hg le_rfl
  have h₁ := mul_le_mul_of_nonneg_right (show L ^ 2 ≤ (L + 1) ^ 2 by nlinarith) (mul_nonneg ha hb)
  have h₂ := mul_le_mul_of_nonneg_right (show L ≤ (L + 1) ^ 2 by nlinarith) (mul_nonneg (abs_nonneg x) hb)
  have h₃ := mul_le_mul_of_nonneg_right (show L ≤ (L + 1) ^ 2 by nlinarith) (mul_nonneg (abs_nonneg y) ha)
  have h₄ := mul_le_mul_of_nonneg_right (show 1 ≤ (L + 1) ^ 2 by nlinarith)
    (mul_nonneg (abs_nonneg y) (abs_nonneg x))
  rw [abs_mul]
  apply (mul_le_mul hf' hg' (abs_nonneg _) (by positivity)).trans
  nlinarith only [h₁,h₂,h₃,h₄]

/-- Graph node L94-AUDIT (L1294-CLOSE §3.2, source L.1598–1605):
the real-chart scalar-product contribution to Lemma J follows from the
four source majorants and the two scalar bootstrap energies. -/
theorem l94Audit_realJChartProduct {c Λ uIn u v δ₁ δ₂ L : ℝ}
    (hc : 3 / 4 ≤ c ^ 2) (hc1 : c ^ 2 < 1) (hΛ : Λ < 0)
    (hp : (u,v) ∈ regionII c Λ uIn) (hL : 0 ≤ L) {fU fV eU eV : ℝ × ℝ → ℝ} :
    let m := 1 / (2 * (1 - c ^ 2))
    let a : ℝ → ℝ := fun t => l94VChart m (vCurve c Λ t)
    let V := l94VChart m v
    let b : ℝ → ℝ := fun W => uCurve c Λ (inverseVChart m W)
    let S := (fun p : ℝ × ℝ => (p.1,l94VChart m p.2)) '' regionIIUVRect c Λ uIn u v
    let B := fun F : ℝ × ℝ → ℝ => ∫ t in u..b V, ∫ W in a t..V, F (t,W)
    let α := alphaC c
    let β := 2 - α
    let K := Riid288.curveK c Λ ^ (1 - c ^ 2)
    let C := (L + 1) ^ 2 *
      (K ^ m / (m * ((c ^ 2 + 1) / 2)) + (K + K ^ (2 * m - 1) / ((2 * m - 1) * α)) / 2 +
        (1 + K / β) / 2 + (1 + K) / 2)
    ContinuousOn fU S → ContinuousOn fV S → ContinuousOn eU S → ContinuousOn eV S →
    (∀ p ∈ S, |fU p - eU p| ≤ L * |p.1| ^ (-(1 : ℝ)) ∧
      |fV p - eV p| ≤ L * (|p.1| ^ (-(1 / 2 : ℝ)) * |p.2| ^ (m - 1))) →
    ((∫ W in a u..V, eV (u,W) ^ 2) + B (fun p => |p.1|⁻¹ * eV p ^ 2) ≤ |u| ^ δ₁) →
    (∀ W ∈ Icc (a u) V, (∫ t in u..b W, |t| ^ (c ^ 2) * eU (t,W) ^ 2) ≤ |u| ^ δ₂) →
    B (fun p => |fU p * fV p|) ≤ C * (|u| ^ ((c ^ 2 + 1) / 2) + |u| ^ (1 + δ₂ / 2) +
      |u| ^ ((δ₁ + β) / 2) + |u| ^ ((δ₁ + δ₂ + 1 - c ^ 2 + β) / 2)) := by
  intro m a V b S B α β K C hfU hfV heU heV hleading hA1 hA2
  obtain ⟨hub, haV, hneg, hvert, _, _⟩ := l94Audit_realTriangle hc hc1 hΛ hp
  have hX := abs_pos.mpr hp.2.1.ne
  have hq : 0 < c ^ 2 := by linarith
  have hm : 2 ≤ m := by
    dsimp [m]
    rw [le_div_iff₀ (by linarith)]
    linarith
  have hα : 0 < α := by dsimp [α,alphaC]; positivity
  have hβeq : β = (1 - c ^ 2) * (c ^ 2 + 2) := by dsimp [β,α,alphaC]; ring
  have hβ : 0 < β := by rw [hβeq]; positivity
  have hK : 0 < K := Real.rpow_pos_of_pos (Riid288.curveK_pos c hΛ) _
  have hβm : β * m = (c ^ 2 + 2) / 2 := by
    rw [hβeq]
    dsimp [m]
    field_simp [sub_ne_zero.mpr (ne_of_gt hc1)]
  have hβm' : β * (2 * m - 1) = α + c ^ 2 := by
    calc
      _ = 2 * (β * m) - β := by ring
      _ = _ := by rw [hβm, hβeq]; dsimp [α,alphaC]; ring
  have hA1' : B (fun p => |p.1|⁻¹ * eV p ^ 2) ≤ |u| ^ δ₁ :=
    (le_add_of_nonneg_left (intervalIntegral.integral_nonneg haV (fun W hW => sq_nonneg _))).trans hA1
  obtain ⟨hA2q, hA2r⟩ := l94Audit_realIncomingBulk hc hc1 hΛ hp heU hA2
  let A : ℝ × ℝ → ℝ := fun p => |p.1| ^ (-(1 : ℝ))
  let Q : ℝ × ℝ → ℝ := fun p => |p.1| ^ (-(1 / 2 : ℝ)) * |p.2| ^ (m - 1)
  have hA : ContinuousOn A S := Bulk.power_fst_continuous (fun p hp => (hneg p hp).1) _
  have hQ : ContinuousOn Q S := (Bulk.power_fst_continuous (fun p hp => (hneg p hp).1) _).mul
    (Bulk.power_snd_continuous (fun p hp => (hneg p hp).2) _)
  have hEq (f g : ℝ × ℝ → ℝ) (h : ∀ p ∈ S, f p = g p) : B f = B g := by
    dsimp only [B]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hub] at ht
    apply intervalIntegral.integral_congr
    intro W hW
    obtain ⟨_, ha, hs⟩ := hvert t ht
    rw [uIcc_of_le ha] at hW
    exact h (t,W) (hs W hW)
  have hModelA : B (fun p => |p.1| ^ (-(-(1 : ℝ))) * A p ^ 2) ≤ K / β * |u| ^ β := by
    have hkernel := l94Audit_realChartBulkPower (d := -1) (e := 0) hc hc1 hΛ hp (by norm_num)
      (by change 0 < -1 + β * (0 + 1) + 1; linarith)
    have hk : B (fun p => |p.1| ^ (-(-(1 : ℝ))) * A p ^ 2) =
        B (fun p => |p.1| ^ (-(1 : ℝ)) * |p.2| ^ (0 : ℝ)) := by
      refine hEq (fun p => |p.1| ^ (-(-(1 : ℝ))) * A p ^ 2)
        (fun p => |p.1| ^ (-(1 : ℝ)) * |p.2| ^ (0 : ℝ)) ?_
      intro p hp
      have hx := abs_pos.mpr (hneg p hp).1.ne
      dsimp [A]
      rw [← Real.rpow_mul_natCast hx.le, ← Real.rpow_add hx]
      norm_num
    rw [hk]
    change B (fun p => |p.1| ^ (-(1 : ℝ)) * |p.2| ^ (0 : ℝ)) ≤
      K ^ ((0 : ℝ) + 1) / ((0 + 1) * (-1 + β * (0 + 1) + 1)) *
        |u| ^ (-(1 : ℝ) + β * (0 + 1) + 1) at hkernel
    rw [show -(1 : ℝ) + β * (0 + 1) + 1 = β by ring] at hkernel
    simpa only [zero_add, one_mul, Real.rpow_one] using hkernel
  have hModelQ : B (fun p => |p.1| ^ (-c ^ 2) * Q p ^ 2) ≤
      K ^ (2 * m - 1) / ((2 * m - 1) * α) * |u| ^ α := by
    have he : (-(1 : ℝ) - c ^ 2) + β * ((2 * m - 2) + 1) + 1 = α := by
      rw [show 2 * m - 2 + 1 = 2 * m - 1 by ring, hβm']
      ring
    have hk := l94Audit_realChartBulkPower (d := -(1 : ℝ) - c ^ 2) (e := 2 * m - 2)
      hc hc1 hΛ hp (by linarith) (by change 0 < -(1 : ℝ) - c ^ 2 + β * (2 * m - 2 + 1) + 1; rwa [he])
    have hKern : B (fun p => |p.1| ^ (-c ^ 2) * Q p ^ 2) =
        B (fun p => |p.1| ^ (-(1 : ℝ) - c ^ 2) * |p.2| ^ (2 * m - 2)) := by
      refine hEq (fun p => |p.1| ^ (-c ^ 2) * Q p ^ 2)
        (fun p => |p.1| ^ (-(1 : ℝ) - c ^ 2) * |p.2| ^ (2 * m - 2)) ?_
      intro p hp
      have hx := abs_pos.mpr (hneg p hp).1.ne
      dsimp [Q]
      rw [mul_pow, ← Real.rpow_mul_natCast hx.le, ← Real.rpow_mul_natCast (abs_nonneg p.2),
        ← mul_assoc, ← Real.rpow_add hx]
      congr 1 <;> congr 1 <;> push_cast <;> ring
    rw [hKern]
    change B (fun p => |p.1| ^ (-(1 : ℝ) - c ^ 2) * |p.2| ^ (2 * m - 2)) ≤ K ^ (2 * m - 2 + 1) /
      ((2 * m - 2 + 1) * (-(1 : ℝ) - c ^ 2 + β * (2 * m - 2 + 1) + 1)) *
      |u| ^ (-(1 : ℝ) - c ^ 2 + β * (2 * m - 2 + 1) + 1) at hk
    rw [he, show 2 * m - 2 + 1 = 2 * m - 1 by ring] at hk
    exact hk
  let f₁ : ℝ × ℝ → ℝ := fun p => |p.1| ^ (-(3 / 2 : ℝ)) * |p.2| ^ (m - 1)
  let f₂ : ℝ × ℝ → ℝ := fun p => |eU p * Q p|
  let f₃ : ℝ × ℝ → ℝ := fun p => |eV p * A p|
  let f₄ : ℝ × ℝ → ℝ := fun p => |eV p * eU p|
  have h₁ : B f₁ ≤ K ^ m / (m * ((c ^ 2 + 1) / 2)) * |u| ^ ((c ^ 2 + 1) / 2) := by
    have hei : -(3 / 2 : ℝ) + β * (m - 1 + 1) + 1 = (c ^ 2 + 1) / 2 := by
      rw [sub_add_cancel, hβm]
      ring
    have h := l94Audit_realChartBulkPower hc hc1 hΛ hp (d := -(3 / 2 : ℝ)) (e := m - 1)
      (by linarith) (by change 0 < -(3 / 2 : ℝ) + β * (m - 1 + 1) + 1; rw [hei]; positivity)
    change B f₁ ≤ K ^ (m - 1 + 1) / ((m - 1 + 1) * (-(3 / 2 : ℝ) + β * (m - 1 + 1) + 1)) *
      |u| ^ (-(3 / 2 : ℝ) + β * (m - 1 + 1) + 1) at h
    rwa [hei, sub_add_cancel] at h
  have h₂ : B f₂ ≤ (K + K ^ (2 * m - 1) / ((2 * m - 1) * α)) / 2 * |u| ^ (1 + δ₂ / 2) := by
    have h := l94Audit_realWeightedBulk hc hc1 hΛ hp (w := c ^ 2) heU hQ hA2q hModelQ
    change B f₂ ≤ _ * |u| ^ ((δ₂ + β + α) / 2) at h
    rwa [show (δ₂ + β + α) / 2 = 1 + δ₂ / 2 by dsimp [β]; ring] at h
  have h₃ : B f₃ ≤ (1 + K / β) / 2 * |u| ^ ((δ₁ + β) / 2) := by
    exact l94Audit_realWeightedBulk hc hc1 hΛ hp (w := -1) (C := 1) (d := δ₁) heV hA
      (by simpa only [Real.rpow_neg_one,one_mul] using hA1') hModelA
  have h₄ : B f₄ ≤ (1 + K) / 2 * |u| ^ ((δ₁ + δ₂ + 1 - c ^ 2 + β) / 2) := by
    have h := l94Audit_realWeightedBulk hc hc1 hΛ hp (w := -1) (C := 1) (D := K) (d := δ₁) (e := δ₂ + β + 1 - c ^ 2) heV heU
      (by simpa only [Real.rpow_neg_one,one_mul] using hA1')
      (by simpa only [neg_neg,Real.rpow_one] using hA2r)
    change B f₄ ≤ _ * |u| ^ ((δ₁ + (δ₂ + β + 1 - c ^ 2)) / 2) at h
    rwa [show (δ₁ + (δ₂ + β + 1 - c ^ 2)) / 2 = (δ₁ + δ₂ + 1 - c ^ 2 + β) / 2 by ring] at h
  have hfc₁ : ContinuousOn f₁ S := (Bulk.power_fst_continuous (fun p hp => (hneg p hp).1) _).mul
    (Bulk.power_snd_continuous (fun p hp => (hneg p hp).2) _)
  have hfc₂ : ContinuousOn f₂ S := (heU.mul hQ).abs
  have hfc₃ : ContinuousOn f₃ S := (heV.mul hA).abs
  have hfc₄ : ContinuousOn f₄ S := (heV.mul heU).abs
  let G : ℝ × ℝ → ℝ := fun p => ((f₁ p + f₂ p) + f₃ p) + f₄ p
  have hG : ContinuousOn G S := ((hfc₁.add hfc₂).add hfc₃).add hfc₄
  have hpoint (p : ℝ × ℝ) (hp : p ∈ S) :
      |fU p * fV p| ≤ (L + 1) ^ 2 * G p := by
    have h := hleading p hp
    have ha : 0 ≤ A p := Real.rpow_nonneg (abs_nonneg _) _
    have hq' : 0 ≤ Q p := by dsimp [Q]; positivity
    have hAQ : A p * Q p = f₁ p := by
      dsimp [A,Q,f₁]
      rw [← mul_assoc, ← Real.rpow_add (abs_pos.mpr (hneg p hp).1.ne)]
      norm_num
    have h2 : f₂ p = |eU p| * Q p := by
      dsimp only [f₂]
      rw [abs_mul, abs_of_nonneg hq']
    have h3 : f₃ p = |eV p| * A p := by
      dsimp only [f₃]
      rw [abs_mul, abs_of_nonneg ha]
    have h4 : f₄ p = |eV p| * |eU p| := abs_mul _ _
    have hm := realJProductPointwise hL ha hq' h.1 h.2
    simpa only [G,h2,h3,h4,hAQ] using hm
  have hmono := realBulkMono hc hc1 hΛ hp (hfU.mul hfV).abs (continuousOn_const.mul hG) hpoint
  have h12 := realBulkAdd hc hc1 hΛ hp hfc₁ hfc₂
  have h123 := realBulkAdd hc hc1 hΛ hp (hfc₁.add hfc₂) hfc₃
  have h1234 := realBulkAdd hc hc1 hΛ hp ((hfc₁.add hfc₂).add hfc₃) hfc₄
  have hEqG : B G = B f₁ + B f₂ + B f₃ + B f₄ := by
    change B (fun p => f₁ p + f₂ p) = B f₁ + B f₂ at h12
    change B (fun p => f₁ p + f₂ p + f₃ p) = B (fun p => f₁ p + f₂ p) + B f₃ at h123
    change B G = B (fun p => f₁ p + f₂ p + f₃ p) + B f₄ at h1234
    rw [h1234,h123,h12]
  have hscale : B (fun p => (L + 1) ^ 2 * G p) = (L + 1) ^ 2 * B G := by
    dsimp only [B]
    simp_rw [intervalIntegral.integral_const_mul]
  change B (fun p => |fU p * fV p|) ≤ B (fun p => (L + 1) ^ 2 * G p) at hmono
  rw [hscale, hEqG] at hmono
  apply hmono.trans
  dsimp only [C]
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  have hbound := add_le_add (add_le_add (add_le_add h₁ h₂) h₃) h₄
  refine hbound.trans ?_
  have hcoeff₁ : 0 ≤ K ^ m / (m * ((c ^ 2 + 1) / 2)) := by
    exact div_nonneg (Real.rpow_nonneg hK.le _) (mul_nonneg (by linarith) (by positivity))
  have hcoeff₂ : 0 ≤ (K + K ^ (2 * m - 1) / ((2 * m - 1) * α)) / 2 := by
    have hpos : 0 < 2 * m - 1 := by linarith
    positivity
  have hcoeff₃ : 0 ≤ (1 + K / β) / 2 := by positivity
  have hcoeff₄ : 0 ≤ (1 + K) / 2 := by positivity
  rw [mul_add, mul_add, mul_add]
  apply add_le_add
  · apply add_le_add
    · apply add_le_add
      · exact mul_le_mul_of_nonneg_right (by linarith only [hcoeff₂,hcoeff₃,hcoeff₄]) (Real.rpow_nonneg hX.le _)
      · exact mul_le_mul_of_nonneg_right (by linarith only [hcoeff₁,hcoeff₃,hcoeff₄]) (Real.rpow_nonneg hX.le _)
    · exact mul_le_mul_of_nonneg_right (by linarith only [hcoeff₁,hcoeff₂,hcoeff₄]) (Real.rpow_nonneg hX.le _)
  · exact mul_le_mul_of_nonneg_right (by linarith only [hcoeff₁,hcoeff₂,hcoeff₃]) (Real.rpow_nonneg hX.le _)

end CriticalCollapse.NonColl
