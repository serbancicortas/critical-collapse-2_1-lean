module

public import CriticalCollapse.Proofs.RrChainD.GTraceJets
public import CriticalCollapse.Proofs.RiiOwnerB.CurvePowers

@[expose] public section
namespace CriticalCollapse.RrChainD
open Set RiiOwnerB

/-- STRIP2-CLOSE §3.1. An outgoing Region II bound on the frozen
jet transfers to the full cone derivative at the matching curve and
extends to the zero endpoint by continuity of the cone data and weight. -/
theorem strip2G_regionIITraceBound
    {P : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ} {g W : ℝ → ℝ}
    {u VC mid V0 : ℝ} {k m : ℕ}
    (hleft : VC ≤ mid) (hmid : mid < 0) (hV0 : 0 ≤ V0)
    (hP : UniqueDiffOn ℝ P) (hf : ContDiffOn ℝ m f P)
    (hg : ContDiffOn ℝ m g (Icc VC V0)) (hk : k ≤ m)
    (hseg : ∀ V ∈ Ico mid 0, (u,V) ∈ P)
    (htrace : ∀ V ∈ Ico mid 0, g V = f (u,V))
    (hW : ContinuousOn W (Icc mid 0))
    (hbound : ∀ V ∈ Ico mid 0, |((partialV P)^[k] f) (u,V)| ≤ W V) :
    ∀ V ∈ Icc mid 0, |iteratedDerivWithin k g (Icc VC V0) V| ≤ W V := by
  have hS : VC < V0 := hleft.trans_lt (hmid.trans_le hV0)
  have hneg : ∀ V ∈ Ico mid 0, |iteratedDerivWithin k g (Icc VC V0) V| ≤ W V := by
    intro V hV
    have hJ : V < V/2 := by linarith only [hV.2]
    have hJI : Icc V (V/2) ⊆ Ico mid 0 :=
      fun x hx => ⟨hV.1.trans hx.1,hx.2.trans_lt (by linarith only [hV.2])⟩
    have hJS : Icc V (V/2) ⊆ Icc VC V0 :=
      fun x hx => ⟨hleft.trans (hJI hx).1,(hJI hx).2.le.trans hV0⟩
    have hVJ : V ∈ Icc V (V/2) := ⟨le_rfl,hJ.le⟩
    have eqJet : iteratedDerivWithin k g (Icc V (V/2)) V =
        iteratedDerivWithin k g (Icc VC V0) V := by
      unfold iteratedDerivWithin
      rw [iteratedFDerivWithin_subset hJS (uniqueDiffOn_Icc hJ) (uniqueDiffOn_Icc hS)
        (hg.of_le (by exact_mod_cast hk)) hVJ]
    rw [← eqJet,iteratedDerivWithin_congr (fun x hx => htrace x (hJI hx)) hVJ,
      strip2G_traceJets hJ hP hf (fun x hx => hseg x (hJI hx)) hk V hVJ]
    exact hbound V hV
  have hcon : ContinuousOn (fun V => |iteratedDerivWithin k g (Icc VC V0) V|) (Icc mid 0) :=
    (hg.continuousOn_iteratedDerivWithin (m := k) (by exact_mod_cast hk)
      (uniqueDiffOn_Icc hS)).abs.mono (Icc_subset_Icc hleft hV0)
  have hcl : closure (Ico mid 0) = Icc mid 0 := closure_Ico hmid.ne
  intro V hV
  exact le_on_closure hneg (hcl.symm ▸ hcon) (hcl.symm ▸ hW) (hcl.symm ▸ hV)

/-- STRIP2-CLOSE §3.1. The inverse square-root scale on the background
matching curve contributes precisely the loss n/(c²+2) in the V exponent. -/
theorem strip2G_curveInverseSqrt {n : ℕ} (hn : 4 ≤ n) {c Λ uIn u V : ℝ}
    (hc : c^2 = (2*(n : ℝ)-1)/(2*(n : ℝ))) (hΛ : Λ < 0)
    (hp : (u,V) ∈ regionIIV n c Λ uIn) :
    let q := (2*(n : ℝ)-1)/(2*(n : ℝ))
    let K := (4 : ℝ)^(-2-1/(2*q))*|Λ|^(1/q)
    |uCurve c Λ (-|V|^(2*n))|^(-(1 : ℝ)/2) =
      K^(1/(2*(q+2)))*|V|^(-(n : ℝ)/(c^2+2)) := by
  intro q K
  let W := |V|
  let Z := |uCurve c Λ (-|V|^(2*n))|
  have hn1 : 1 ≤ n := by omega
  have hW : 0 < W :=
    abs_pos.mpr ((SmallB151.regionIIV_iff hn1 c Λ uIn (u,V)).mp hp).2.2.2.ne
  have hK : 0 < K := by dsimp [K]; have := abs_pos.mpr hΛ.ne; positivity
  have hKC : Riid288.curveK c Λ = K := by unfold Riid288.curveK zC K; rw [hc]
  have hcurve := matching_curve_power hn hc hΛ hp
  change W^(2*(n : ℝ)) = Riid288.curveK c Λ*Z^(c^2+2) at hcurve
  rw [hKC] at hcurve
  have hZ : 0 < Z := by
    by_contra! h
    have hz : Z = 0 := le_antisymm h (abs_nonneg _)
    rw [hz,Real.zero_rpow (by positivity : c^2+2 ≠ 0),mul_zero] at hcurve
    exact (Real.rpow_pos_of_pos hW _).ne' hcurve
  have hZExp : (c^2+2)*(-(1/(2*(c^2+2)))) = -(1 : ℝ)/2 := by field_simp
  have hWExp : (2*(n : ℝ))*(-(1/(2*(c^2+2)))) = -(n : ℝ)/(c^2+2) := by field_simp
  have hpow := congrArg (fun x : ℝ => x^(-(1/(2*(c^2+2))))) hcurve
  change (W^(2*(n : ℝ)))^(-(1/(2*(c^2+2)))) =
    (K*Z^(c^2+2))^(-(1/(2*(c^2+2)))) at hpow
  rw [Real.mul_rpow hK.le (by positivity),← Real.rpow_mul hZ.le,hZExp,
    ← Real.rpow_mul hW.le,hWExp] at hpow
  have hk : K^(-(1/(2*(c^2+2))))*K^(1/(2*(q+2))) = 1 := by
    rw [hc,← Real.rpow_add hK,neg_add_cancel,Real.rpow_zero]
  calc
    _ = (K^(-(1/(2*(c^2+2))))*Z^(-(1 : ℝ)/2))*K^(1/(2*(q+2))) := by
      rw [mul_right_comm,hk,one_mul]
    _ = _ := by rw [← hpow,mul_comm]

end CriticalCollapse.RrChainD
