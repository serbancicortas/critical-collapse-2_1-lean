module

public import CriticalCollapse.Proofs.EpsChainB.FirstStripIncomingBulk
public import CriticalCollapse.Proofs.EpsChainB.RealResidualIntegral

@[expose] public section

namespace CriticalCollapse.EpsChainB

open Set

/-- Graph node P:region-ii-epsilon-part-1-proposition#existence-and-c3-uV-eps,
RR64B-CLOSE §3.2 row 3: weighted Cauchy–Schwarz puts the approximate
residual into the outgoing energy with its exact source exponent. The
squared-residual bound is derived from T4 on the same curved past domain
as the outgoing dissipative integral. -/
theorem realFirstStrip_outgoingResidualBulk {n m uIn uE K Kmax C δ : ℝ}
    (hn : 4 ≤ n) (hml : n-0.02 ≤ m) (hmn : m ≤ n)
    (huIn : -1 ≤ uIn) (huE : uE < 0)
    (hK : 0 < K) (hKmax : K ≤ Kmax) (hC : 0 ≤ C) {F g : ℝ × ℝ → ℝ} :
    let a := RiiEps.squareParameter m
    let α := RiiEps.alphaParameter m
    let β := 2-α
    let VC := fun t : ℝ => -(K*|t|^β)
    let s := fun W : ℝ => -(|W|/K)^(1/β)
    let D := {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 ≤ uE ∧ VC p.1 ≤ p.2 ∧ p.2 ≤ VC uE}
    ContinuousOn F D → ContinuousOn g D →
    (∀ p ∈ D, |p.1| * |p.2|^(4*m-2) * F p^2 ≤
      C*(|p.1|^(2-2*α)*|p.2|^(2*m-2)+|p.1|^(2*a+1))) →
    ∀ u V : ℝ, (u,V) ∈ D →
    (∫ t in u..s V, ∫ W in VC t..V, |t|⁻¹*g (t,W)^2) ≤ |u|^δ →
    (∫ W in VC u..V, ∫ t in u..s W, |W|^(2*m-1)*|F (t,W)*g (t,W)|) ≤
      Real.sqrt (2*C*max 1 (Kmax^(2*n-1))) *
        |u|^(δ/2+1+(4*m-1)/(8*m^2)) := by
  intro a α β VC s D hF hg hbound u V hp henergy
  have hm := RiiEps.real_parameter_lower hn hml
  have hm0 : 0 < m := by linarith
  have hβid : 2*m*β = a+2 := (RiiEps.real_parameter_identities hm0).2.1
  have hβ : 0 < β := by
    by_contra! hc
    have hb := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 2*m by positivity) hc
    have h := (RiiEps.real_bulk_ranges hm).1
    change (437/500:ℝ) ≤ a at h
    linarith
  obtain ⟨uR,⟨huR,heq⟩,_⟩ := realFirstStrip_matchingPoint huE hK hβ hp
  have huR0 := huR.2.trans_lt huE
  have hs : s V = uR := Prio12.strip2B_realFirstStripMatchingTime hK hβ huR0 heq
  have hmatch : VC (s V) = V := by rw [hs]; exact heq
  have hsI : s V ∈ Icc u uE := hs ▸ huR
  have hu0 := hp.2.1.trans_lt huE
  have hV0 := hp.2.2.2.trans_lt (neg_neg_of_pos
    (mul_pos hK (Real.rpow_pos_of_pos (abs_pos.mpr huE.ne) β)))
  let P := {q : ℝ × ℝ | q.1 ∈ Icc u (s V) ∧ VC q.1 ≤ q.2 ∧ q.2 ≤ V}
  have hsub : P ⊆ D := fun _ h =>
    ⟨hp.1.trans h.1.1,h.1.2.trans hsI.2,h.2.1,h.2.2.trans hp.2.2.2⟩
  have hleft (q : ℝ × ℝ) (hq : q ∈ P) : 0 < |q.1| :=
    abs_pos.mpr ((hsub hq).2.1.trans_lt huE).ne
  have hright (q : ℝ × ℝ) (hq : q ∈ P) : 0 < |q.2| :=
    abs_pos.mpr (hq.2.2.trans_lt hV0).ne
  let f₁ := fun q : ℝ × ℝ => |q.1|^(1/2:ℝ)*|q.2|^(2*m-1)*F q
  let g₁ := fun q : ℝ × ℝ => |q.1|^(-1/2:ℝ)*g q
  have hf₁ : ContinuousOn f₁ P :=
    ((continuousOn_fst.abs.rpow_const (fun q hq => Or.inl (hleft q hq).ne')).mul
      (continuousOn_snd.abs.rpow_const (fun q hq => Or.inl (hright q hq).ne'))).mul
        (hF.mono hsub)
  have hg₁ : ContinuousOn g₁ P :=
    (continuousOn_fst.abs.rpow_const (fun q hq => Or.inl (hleft q hq).ne')).mul
      (hg.mono hsub)
  have integrate_eq {L R : ℝ × ℝ → ℝ} (h : EqOn L R P) :
      (∫ t in u..s V, ∫ W in VC t..V, L (t,W)) =
        ∫ t in u..s V, ∫ W in VC t..V, R (t,W) := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hsI.1] at ht
    have ht0 := ht.2.trans_lt (hsI.2.trans_lt huE)
    have hVC : VC t ≤ V := by
      rw [← hmatch]
      apply neg_le_neg
      apply mul_le_mul_of_nonneg_left _ hK.le
      apply Real.rpow_le_rpow (abs_nonneg _) _ hβ.le
      rw [abs_of_neg (hsI.2.trans_lt huE),abs_of_neg ht0]
      exact neg_le_neg ht.2
    apply intervalIntegral.integral_congr
    intro W hW
    rw [uIcc_of_le hVC] at hW
    exact h ⟨ht,hW.1,hW.2⟩
  have hfSq : EqOn (fun q => f₁ q^2)
      (fun q => |q.1| *|q.2|^(4*m-2)*F q^2) P := by
    intro q hq
    dsimp [f₁]
    rw [mul_pow,mul_pow,← Real.rpow_two (|q.1|^(1/2:ℝ)), ← Real.rpow_mul (hleft q hq).le,
      ← Real.rpow_two (|q.2|^(2*m-1)), ← Real.rpow_mul (hright q hq).le]
    rw [show (1/2:ℝ)*2 = 1 by norm_num, Real.rpow_one, show (2*m-1)*2 = 4*m-2 by ring]
  have hgSq : EqOn (fun q => g₁ q^2) (fun q => |q.1|⁻¹ *g q^2) P := by
    intro q hq
    dsimp [g₁]
    rw [mul_pow,← Real.rpow_two (|q.1|^(-1/2:ℝ)), ← Real.rpow_mul (hleft q hq).le]
    rw [show (-1/2:ℝ)*2 = -1 by norm_num, Real.rpow_neg_one]
  have hfg : EqOn (fun q => |f₁ q*g₁ q|) (fun q => |q.2|^(2*m-1)*|F q*g q|) P := by
    intro q hq
    dsimp [f₁,g₁]
    have hcancel : |q.1|^(1/2:ℝ)*|q.1|^(-1/2:ℝ) = 1 := by
      rw [← Real.rpow_add (hleft q hq),show (1/2:ℝ)+(-1/2) = 0 by norm_num,Real.rpow_zero]
    rw [show |q.1|^(1/2:ℝ)*|q.2|^(2*m-1)*F q*(|q.1|^(-1/2:ℝ)*g q) =
      (|q.1|^(1/2:ℝ)*|q.1|^(-1/2:ℝ))*(|q.2|^(2*m-1)*(F q*g q)) by ring,
      hcancel,one_mul,abs_mul,abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
  have hres := realFirstStrip_residualSquareIntegral (F := F) hn hml hmn hsI.1
    (hsI.2.trans_lt huE) (huIn.trans hp.1) hK hKmax hC
    (by simpa only [VC,abs_of_neg (hsI.2.trans_lt huE)] using hmatch)
    (by
      intro t ht W hW
      have ht0 := ht.2.trans_lt (hsI.2.trans_lt huE)
      have htW : (t,W) ∈ P := ⟨ht,by simpa only [VC,abs_of_neg ht0] using hW.1,hW.2⟩
      simpa only [abs_of_neg ht0,abs_of_neg (hW.2.trans_lt hV0)] using hbound _ (hsub htW))
  have hres' : (∫ t in u..s V, ∫ W in VC t..V, f₁ (t,W)^2) ≤
      (2*C*max 1 (Kmax^(2*n-1)))*|u|^(2+(4*m-1)/(4*m^2)) := by
    rw [integrate_eq hfSq,abs_of_neg hu0]
    convert hres using 1
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hsI.1] at ht
    dsimp only [VC]
    rw [abs_of_neg (ht.2.trans_lt (hsI.2.trans_lt huE))]
  have H := Prio12.strip2B_realFirstStripCauchy huE hK hβ hp hf₁ hg₁ hres'
    ((integrate_eq hgSq).trans_le henergy)
  rw [integrate_eq hfg] at H
  have hCauchy := (Prio12.strip2B_realFirstStripFubini huE hK hβ hp
    (((continuousOn_snd.abs.rpow_const (fun q hq => Or.inl (hright q hq).ne')).mul
      ((hF.mono hsub).mul (hg.mono hsub)).abs) :
      ContinuousOn (fun q => |q.2|^(2*m-1)*|F q*g q|) P)).2.2.1
  simp only [Pi.mul_apply] at hCauchy
  refine hCauchy.symm.trans_le ?_
  rw [Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow (x := |u|^_), Real.sqrt_eq_rpow (x := |u|^_),
    ← Real.rpow_mul (abs_nonneg u), ← Real.rpow_mul (abs_nonneg u),
    mul_assoc, ← Real.rpow_add (abs_pos.mpr hu0.ne)] at H
  have he : (2+(4*m-1)/(4*m^2))*(1/2)+δ*(1/2) =
      δ/2+1+(4*m-1)/(8*m^2) := by ring
  simpa only [he] using H

end CriticalCollapse.EpsChainB
