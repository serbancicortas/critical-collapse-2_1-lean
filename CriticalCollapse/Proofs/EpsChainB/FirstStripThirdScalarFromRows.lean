module

public import CriticalCollapse.Proofs.EpsChainB.FirstStripThirdTransport
public import CriticalCollapse.Proofs.EpsChainB.FirstStripThirdScalarWeights
public import CriticalCollapse.Proofs.EpsChainB.FirstStripThirdScalarBulk

@[expose] public section

namespace CriticalCollapse.EpsChainB

open Set DoubleNull

/-- RR-64-B2-SIDES, RR-64-B-C23 §5.2. The transport source is
the negative of the bulk source on the positive-radius solution domain.
Their twice-commuted integrals therefore have the same magnitude. -/
theorem firstStrip_thirdScalarSourceIntegralAbs {D : Set (ℝ × ℝ)}
    {Ω r φ : ℝ × ℝ → ℝ} {Λ u b v : ℝ}
    (hSol : IsDoubleNullSolution 3 Λ D Ω r φ)
    (hPos : ∀ q ∈ D, 0 < r q) (hub : u ≤ b)
    (hSeg : ∀ t ∈ Icc u b, (t,v) ∈ D) :
    let U := partialU D
    let V := partialV D
    |∫ t in u..b, V (V (fun q => -(V r q * U φ q / (2 * Real.sqrt (r q))))) (t,v)| =
    |∫ t in u..b, V (V (fun q => (1/2:ℝ) * (r q)^(-(1/2):ℝ) * V r q * U φ q)) (t,v)| := by
  intro U V
  let f := fun q => (1/2:ℝ) * (r q)^(-(1/2):ℝ) * V r q * U φ q
  let g := fun q => -(V r q * U φ q / (2 * Real.sqrt (r q)))
  have hEq : EqOn g (fun q => -f q) D := by
    intro q hq
    change -(V r q * U φ q / (2 * Real.sqrt (r q))) = -f q
    dsimp only [f]
    rw [Real.rpow_neg (hPos q hq).le, ← Real.sqrt_eq_rpow]
    ring
  have negV (F : ℝ × ℝ → ℝ) : EqOn (V (fun q => -F q)) (fun q => -V F q) D := by
    intro q hq
    simp only [V, partialV, fderivWithin_fun_neg (hSol.2.1 q hq), neg_apply]
  have hV : EqOn (V g) (fun q => -V f q) D :=
    fun q hq => (DoubleNull.partialV_congr hEq hq).trans (negV f hq)
  have hVV : EqOn (V (V g)) (fun q => -V (V f) q) D :=
    fun q hq => (DoubleNull.partialV_congr hV hq).trans (negV (V f) hq)
  change |∫ t in u..b, V (V g) (t,v)| = |∫ t in u..b, V (V f) (t,v)|
  rw [intervalIntegral.integral_congr (fun t ht => hVV (hSeg t (uIcc_of_le hub ▸ ht))),
    intervalIntegral.integral_neg, abs_neg]

/-- RR-64-B2-SIDES, RR-64-B-C23 §5.2. The weighted third scalar
oscillation follows from the corrected segment rows. The scale W is
the original power-chart magnitude and v is the corrected label. -/
theorem firstStrip_thirdScalarOscillationFromRows {D : Set (ℝ × ℝ)}
    {Λ u₀ b v W a m K C : ℝ} {Ω r φ : ℝ × ℝ → ℝ}
    (hSol : IsDoubleNullSolution 3 Λ D Ω r φ) (hcl : D ⊆ closure (interior D))
    (hPos : ∀ p ∈ D, 0 < r p)
    (hb : b < 0) (hu₀ : |u₀| ≤ 1) (hW : 0 < W) (hW₁ : W ≤ 1)
    (ha : 0 ≤ a) (hm : 3 ≤ m) (hK : 0 ≤ K) (hC : 4 ≤ C)
    (hSeg₀ : ∀ t ∈ Icc u₀ b, (t,v) ∈ D)
    (hRect₀ : ∀ t ∈ Ico u₀ b, ∃ l d : ℝ,
      l < d ∧ v ∈ Icc l d ∧ Icc u₀ t ×ˢ Icc l d ⊆ D) :
    let U := partialU D
    let V := partialV D
    let T := |b|
    let B := fun X : ℝ => X^(3*a+7/2)+W^(2*m-3)*T^(-1:ℝ)+
      W^(m-2)*T^(-(1/2):ℝ)*X^(a+3/2)
    let M := max 32 (C*(1+K))
    let k := max 1 (Real.sqrt K)
    W^m ≤ K*T →
    (∀ t ∈ Icc u₀ b,
      let X := |t|
      X/4 ≤ r (t,v) ∧
      |V r (t,v)| ≤ C*(X^(a+2)+W^(2*m-1)) ∧
      |V (V r) (t,v)| ≤ C*(X^(2*a+3)+X^(a+2)*(W^(m-1)*T^(-(1/2):ℝ))+W^(2*m-2)) ∧
      |V (V (V r)) (t,v)| ≤ C*(X^(3*a+4)+X^(a+2)*(W^(m-2)*T^(-(1/2):ℝ))+W^(2*m-3)) ∧
      |U φ (t,v)| ≤ C*X^(-1:ℝ) ∧
      |U (V φ) (t,v)| ≤ C*(X^a+W^(m-1)*X^(-(3/2):ℝ)) ∧
      |U (V (V φ)) (t,v)| ≤ C*(X^(2*a+1)+W^(m-2)*X^(-(3/2):ℝ)) ∧
      |V φ (t,v)| ≤ C*(X^(a+1)+W^(m-1)*X^(-(1/2):ℝ)) ∧
      |V (V φ) (t,v)| ≤ C*(X^(2*a+2)+W^(m-2)*X^(-(1/2):ℝ))) →
    ∀ u ∈ Icc u₀ b,
    |Real.sqrt (r (u,v))*V (V (V φ)) (u,v) -
      Real.sqrt (r (b,v))*V (V (V φ)) (b,v)| ≤
      (2*C^6*(8+4*K^2)+2*(M^5*(8*k+6*(3+k)+1)))*B |u| := by
  intro U V T B M k hCurve hRows₀ u huMem
  have hub : u ≤ b := huMem.2
  have hu : |u| ≤ 1 := by
    apply le_trans _ hu₀
    rw [abs_of_neg (hub.trans_lt hb),abs_of_neg (huMem.1.trans_lt (hub.trans_lt hb))]
    exact neg_le_neg huMem.1
  have hSub : Icc u b ⊆ Icc u₀ b := fun _ ht => ⟨huMem.1.trans ht.1,ht.2⟩
  have hSeg (t) (ht : t ∈ Icc u b) := hSeg₀ t (hSub ht)
  have hRows (t) (ht : t ∈ Icc u b) := hRows₀ t (hSub ht)
  have hRect (t) (ht : t ∈ Ico u b) : ∃ l d : ℝ,
      l < d ∧ v ∈ Icc l d ∧ Icc u t ×ˢ Icc l d ⊆ D := by
    obtain ⟨l,d,hld,hv,hD⟩ := hRect₀ t ⟨huMem.1.trans ht.1,ht.2⟩
    exact ⟨l,d,hld,hv,fun q hq => hD ⟨⟨huMem.1.trans hq.1.1,hq.1.2⟩,hq.2⟩⟩
  have hC₁ : 1 ≤ C := by linarith only [hC]
  have hT : 0 < T := abs_pos.mpr hb.ne
  let L := 2*(M^5*(8*k+6*(3+k)+1))
  let E := C^6*(8+4*K^2)
  let P := fun q => -(V r q * U φ q / (2 * Real.sqrt (r q)))
  let lower := fun p =>
    (r p)^(-(1/2):ℝ)*V r p*V (V φ) p +
    ((1/2:ℝ)*(r p)^(-(1/2):ℝ)*V (V r) p -
      (1/4:ℝ)*(r p)^(-(3/2):ℝ)*(V r p)^2)*V φ p
  have hCurveDiv : W^m*T^(-1:ℝ) ≤ K := by
    rw [Real.rpow_neg_one, ← div_eq_mul_inv, div_le_iff₀ hT]
    exact hCurve
  have hBulk : |∫ t in u..b, V (V P) (t,v)| ≤ L*B |u| := by
    rw [firstStrip_thirdScalarSourceIntegralAbs hSol hPos hub hSeg]
    have h := firstStrip_thirdScalarBulk hSol hcl hPos hub hb hu hW hW₁ ha
      (show 2 ≤ m by linarith only [hm]) hC₁ hK hCurveDiv hSeg (fun t ht => by
        obtain ⟨hr,hr₁,hr₂,hr₃,hφu,hφuv,hφuvv,_,_⟩ := hRows t ht
        exact ⟨hr,hr₁,hr₂,hr₃,hφu,hφuv,hφuvv⟩)
    simpa only [neg_div] using h
  have hEq := firstStrip_thirdScalarFromTrace hSol hPos hub hSeg hRect
  have hLower (t : ℝ) (ht : t ∈ ({u,b} : Set ℝ)) : |lower (t,v)| ≤ E*B |u| := by
    have htI : t ∈ Icc u b := by
      rcases ht with rfl | h
      · exact left_mem_Icc.mpr hub
      · rw [Set.mem_singleton_iff.mp h]
        exact right_mem_Icc.mpr hub
    have ht₀ := htI.2.trans_lt hb
    have hTt : T ≤ |t| := by
      rw [show T = |b| from rfl,abs_of_neg hb,abs_of_neg ht₀]
      exact neg_le_neg htI.2
    have htU : |t| ≤ |u| := by
      rw [abs_of_neg ht₀,abs_of_neg (hub.trans_lt hb)]
      exact neg_le_neg htI.1
    obtain ⟨hr,hr₁,hr₂,_,_,_,_,hφ₁,hφ₂⟩ := hRows t htI
    have hRadius : |t| ≤ C*r (t,v) := by
      have hC4 := mul_le_mul_of_nonneg_right hC (hPos _ (hSeg t htI)).le
      linarith only [hr,hC4]
    have H := firstStrip_thirdScalarLowerJets hSol (hSeg t htI) hPos hRadius hC₁
      (hT.trans_le hTt) (htU.trans hu) hW hW₁ hT hTt ha hm hK hCurve hr₁ (by simpa only [mul_assoc] using hr₂) hφ₁ hφ₂
    refine H.trans ?_
    change E*B |t| ≤ E*B |u|
    apply mul_le_mul_of_nonneg_left _ (by dsimp [E]; positivity)
    dsimp only [B]
    exact add_le_add
      (add_le_add (Real.rpow_le_rpow (abs_nonneg t) htU (show 0 ≤ 3*a+7/2 by linarith)) le_rfl)
      (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (abs_nonneg t) htU (show 0 ≤ a+3/2 by linarith)) (by positivity))
  have hL₁ := hLower u (by simp)
  have hL₂ := hLower b (by simp)
  have he : Real.sqrt (r (u,v))*V (V (V φ)) (u,v) -
      Real.sqrt (r (b,v))*V (V (V φ)) (b,v) =
      lower (b,v)-lower (u,v)-(∫ t in u..b, V (V P) (t,v)) := by
    dsimp [lower,U,V,P]
    linarith only [hEq]
  rw [he]
  calc
    _ ≤ |lower (b,v)| + |lower (u,v)| + |∫ t in u..b, V (V P) (t,v)| :=
      (abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)
    _ ≤ E*B |u| + E*B |u| + L*B |u| := add_le_add (add_le_add hL₂ hL₁) hBulk
    _ = _ := by dsimp only [E]; ring

end CriticalCollapse.EpsChainB
