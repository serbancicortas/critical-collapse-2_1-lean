module

public import CriticalCollapse.Proofs.Energy2.EnergyIdentity
public import CriticalCollapse.Proofs.EpsChainB.RealFirstStripHorizontal

@[expose] public section

namespace CriticalCollapse.Prio12
open Set DoubleNull EpsChainB

/-- Supporting curve identity for RR-64-B1 (RR64B-CLOSE §3.1):
the matching time is the inverse of the real-power curve. -/
theorem strip2B_realFirstStripMatchingTime {K β t V : ℝ} (hK : 0 < K) (hβ : 0 < β)
    (ht : t < 0) (h : -(K * |t|^β) = V) :
    -(|V| / K)^(1/β) = t := by
  have hprod : 0 ≤ K * |t|^β := mul_nonneg hK.le (Real.rpow_nonneg (abs_nonneg _) _)
  rw [← h, abs_neg, abs_of_nonneg hprod, mul_div_cancel_left₀ _ hK.ne',
    ← Real.rpow_mul (abs_nonneg t)]
  have hexp : β * (1/β) = 1 := by field_simp
  rw [hexp, Real.rpow_one, abs_of_neg ht, neg_neg]

/-- Supporting step for RR-64-B1 (RR64B-CLOSE §§3.1–3.4). The exact
outgoing and incoming energy identities hold on the real-power first
strip, with the moving curve flux retained in both identities. -/
theorem strip2B_realFirstStripEnergyIdentities {uIn uE K β m a κ : ℝ}
    (hu : uIn < uE) (huE : uE < 0) (hK : 0 < K) (hβ : 0 < β) (hβ1 : β ≤ 1)
    {ψ Err : ℝ × ℝ → ℝ} :
    let VC : ℝ → ℝ := fun u => -(K*|u|^β)
    let uC : ℝ → ℝ := fun V => -(|V|/K)^(1/β)
    let D := {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 ≤ uE ∧ VC p.1 ≤ p.2 ∧ p.2 ≤ VC uE}
    let f := partialU D ψ
    let g := partialV D ψ
    let B : ℝ × ℝ → ℝ := fun p => 2*m*|p.2|^(2*m-1)
    let C : ℝ × ℝ → ℝ := fun p => |p.1|⁻¹*B p+κ*|p.1|^(a+1)
    ContDiffOn ℝ 2 ψ D →
    (∀ p ∈ D, 2*partialU D g p-|p.1|⁻¹*g p+C p*f p = B p*Err p) →
    ∀ p ∈ D,
      ((∫ V in VC p.1..p.2, g (p.1,V)^2-g (uC V,V)^2) =
        ∫ V in VC p.1..p.2, ∫ u in p.1..uC V,
          -|u|⁻¹*g (u,V)^2+C (u,V)*f (u,V)*g (u,V)-B (u,V)*Err (u,V)*g (u,V)) ∧
      ((∫ u in p.1..uC p.2, |u|^a*(f (u,p.2)^2-f (u,VC u)^2)) =
        ∫ u in p.1..uC p.2, ∫ V in VC u..p.2,
          |u|^a*(-C (u,V)*f (u,V)^2+|u|⁻¹*f (u,V)*g (u,V)+B (u,V)*Err (u,V)*f (u,V))) := by
  intro VC uC D f g B C hψ hEq p hp
  obtain ⟨_,_,hD,hcl⟩ := realFirstStrip_calculus hu huE hK hβ hβ1
  have hf : ContDiffOn ℝ 1 f D := contDiffOn_partialU hψ hD
  have hg : ContDiffOn ℝ 1 g D := contDiffOn_partialV hψ hD
  have hseg {x V : ℝ} (hx : (x,V) ∈ D) :
      uC V ∈ Icc x uE ∧ ∀ t ∈ uIcc x (uC V), (t,V) ∈ D := by
    obtain ⟨s,⟨hs,he⟩,_⟩ := realFirstStrip_matchingPoint huE hK hβ hx
    have hs' : uC V = s := strip2B_realFirstStripMatchingTime hK hβ (hs.2.trans_lt huE) he
    rw [hs']
    exact ⟨hs, fun t ht => (realFirstStrip_horizontal huE hK hβ hx hs he).2 t
      (by simpa only [uIcc_of_le hs.1] using ht)⟩
  constructor
  · apply intervalIntegral.integral_congr
    intro V hV
    dsimp only
    rw [uIcc_of_le hp.2.2.1] at hV
    have hx : (p.1,V) ∈ D := ⟨hp.1,hp.2.1,hV.1,hV.2.trans hp.2.2.2⟩
    have H := Energy2.integral_partialU_segment hD (hg.pow 2) (hseg hx).2
    rw [← neg_sub, ← H, ← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr
    intro u huI
    dsimp only
    have hq := (hseg hx).2 u huI
    rw [partialU_sq (hD _ hq) (hg.differentiableOn (by norm_num) _ hq)]
    change -(2*g (u,V)*partialU D g (u,V)) = _
    linear_combination -g (u,V) * hEq (u,V) hq
  · apply intervalIntegral.integral_congr
    intro u huI
    dsimp only
    have hx := (hseg hp).2 u huI
    have hVseg (V : ℝ) (hV : V ∈ uIcc (VC u) p.2) : (u,V) ∈ D :=
      (realFirstStrip_vertical huE hK hx).2.1 V (by
        simpa only [uIcc_of_le hx.2.2.1] using hV)
    have H := Energy2.integral_partialV_segment hD (hf.pow 2) hVseg
    rw [← H, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro V hV
    dsimp only
    have hq := hVseg V hV
    rw [partialV_sq (hD _ hq) (hf.differentiableOn (by norm_num) _ hq)]
    have hcomm : partialV D f (u,V) = partialU D g (u,V) :=
      (partialU_partialV_comm hψ hD hq (hcl hq)).symm
    rw [hcomm]
    change |u|^a*(2*f (u,V)*partialU D g (u,V)) = _
    linear_combination (|u|^a*f (u,V)) * hEq (u,V) hq

end CriticalCollapse.Prio12
