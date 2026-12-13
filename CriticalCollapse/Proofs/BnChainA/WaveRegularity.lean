module

public import CriticalCollapse.Proofs.GGGou2.Radius
public import CriticalCollapse.Proofs.BnChainA.SystemLimit

@[expose] public section
namespace CriticalCollapse.BnChainA
open Set Filter Topology GGGou2 Goursat

/-- Graph node BNC09-Rp-LOC#limit-c3, regularity transport
: a C2 solution of the scalar wave equation
with a Ck forcing and C(k+1) characteristic traces is C(k+1)
on the original closed rectangle, including its four vertices. -/
theorem bnc09RpLoc_wave_regular_upgrade {u₀ u₁ v₀ v₁ : ℝ}
    (hu : u₀ ≠ u₁) (hv : v₀ ≠ v₁) (k : ℕ)
    {f H : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f (uIcc u₀ u₁ ×ˢ uIcc v₀ v₁))
    (hH : ContDiffOn ℝ k H (uIcc u₀ u₁ ×ˢ uIcc v₀ v₁))
    (heq : EqOn (partialU (uIcc u₀ u₁ ×ˢ uIcc v₀ v₁)
      (partialV (uIcc u₀ u₁ ×ˢ uIcc v₀ v₁) f)) H (uIcc u₀ u₁ ×ˢ uIcc v₀ v₁))
    (heU : ContDiffOn ℝ (k+1 : ℕ) (fun u => f (u,v₀)) (uIcc u₀ u₁))
    (heV : ContDiffOn ℝ (k+1 : ℕ) (fun v => f (u₀,v)) (uIcc v₀ v₁)) :
    ContDiffOn ℝ (k+1 : ℕ) f (uIcc u₀ u₁ ×ˢ uIcc v₀ v₁) := by
  let I := uIcc u₀ u₁
  let J := uIcc v₀ v₁
  let Q := I ×ˢ J
  have hint := rectangle_interior_nonempty hu hv
  have hconv : Convex ℝ Q := (convex_uIcc _ _).prod (convex_uIcc _ _)
  have hQ : UniqueDiffOn ℝ Q := uniqueDiffOn_convex hconv hint
  have hcl : Q ⊆ closure (interior Q) := by
    rw [hconv.closure_interior_eq_closure_of_nonempty_interior hint]
    exact subset_closure
  have cU : ContDiffOn ℝ 1 (partialU Q f) Q := Calc.contDiffOn_partialU hQ hf
  have cV : ContDiffOn ℝ 1 (partialV Q f) Q := Calc.contDiffOn_partialV hQ hf
  have dU (p : ℝ × ℝ) (hp : p ∈ Q) := Calc.hasDerivWithinAt_slice_partialU hp.2
    (hf.differentiableOn (by norm_num) p hp)
  have dV (p : ℝ × ℝ) (hp : p ∈ Q) := Calc.hasDerivWithinAt_slice_partialV hp.1
    (hf.differentiableOn (by norm_num) p hp)
  have dVU (p : ℝ × ℝ) (hp : p ∈ Q) :
      HasDerivWithinAt (fun v => partialU Q f (p.1,v)) (H p) J p.2 := by
    have hh := Calc.hasDerivWithinAt_slice_partialV hp.1
      (cU.differentiableOn one_ne_zero p hp)
    rw [Calc.partialV_partialU_comm hQ hcl hf hp,heq hp] at hh
    exact hh
  have dUV (p : ℝ × ℝ) (hp : p ∈ Q) :
      HasDerivWithinAt (fun u => partialV Q f (u,p.2)) (H p) I p.1 := by
    have hh := Calc.hasDerivWithinAt_slice_partialU hp.2
      (cV.differentiableOn one_ne_zero p hp)
    rw [heq hp] at hh
    exact hh
  have edgeU : ContDiffOn ℝ k (fun u => partialU Q f (u,v₀)) I :=
    contDiffOn_edge_derivative (uniqueDiffOn_uIcc_of_ne hu) heU
      (fun u hu' => dU (u,v₀) ⟨hu',left_mem_uIcc⟩)
  have edgeV : ContDiffOn ℝ k (fun v => partialV Q f (u₀,v)) J :=
    contDiffOn_edge_derivative (uniqueDiffOn_uIcc_of_ne hv) heV
      (fun v hv' => dV (u₀,v) ⟨left_mem_uIcc,hv'⟩)
  have newU := transport_contDiffOn hu hv k cU.continuousOn hH edgeU dVU
  have newVswap : ContDiffOn ℝ k (fun p => partialV Q f (p.2,p.1)) (J ×ˢ I) :=
    transport_contDiffOn hv hu k
      (cV.continuousOn.comp (by fun_prop) (fun _ hp => ⟨hp.2,hp.1⟩))
      (hH.comp (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ).contDiff.contDiffOn
        (fun _ hp => ⟨hp.2,hp.1⟩)) edgeV
      (fun p hp => dUV (p.2,p.1) ⟨hp.2,hp.1⟩)
  have newV : ContDiffOn ℝ k (partialV Q f) Q :=
    newVswap.comp (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ).contDiff.contDiffOn
      (fun _ hp => ⟨hp.2,hp.1⟩)
  exact contDiffOn_succ_of_slices (convex_uIcc _ _) (convex_uIcc _ _) hint
    hf.continuousOn newU newV dU dV

/-- Graph node BNC09-Rp-LOC#limit-c3, metric regularity after the
scalar loop: the original lapse wave equation
transports C3 regularity from the C3 edge data, and the radius wave
equation gives C4 from the C4 radius edge data. The fields and all
five equations are retained on the same closed quadrant. -/
theorem bnc09RpLoc_metric_classical_upgrade {u₀ u₁ v₀ v₁ Λ : ℝ}
    (hu : u₀ ≠ u₁) (hv : v₀ ≠ v₁)
    {ω r φ : ℝ × ℝ → ℝ}
    (hs : IsDoubleNullSolution 2 Λ (uIcc u₀ u₁ ×ˢ uIcc v₀ v₁)
      (fun p => Real.exp (ω p)) r φ)
    (hφ : ContDiffOn ℝ 3 φ (uIcc u₀ u₁ ×ˢ uIcc v₀ v₁))
    (hwU : ContDiffOn ℝ 3 (fun u => ω (u,v₀)) (uIcc u₀ u₁))
    (hwV : ContDiffOn ℝ 3 (fun v => ω (u₀,v)) (uIcc v₀ v₁))
    (hrU : ContDiffOn ℝ 4 (fun u => r (u,v₀)) (uIcc u₀ u₁))
    (hrV : ContDiffOn ℝ 4 (fun v => r (u₀,v)) (uIcc v₀ v₁)) :
    ContDiffOn ℝ 3 ω (uIcc u₀ u₁ ×ˢ uIcc v₀ v₁) ∧
      IsDoubleNullSolution 3 Λ (uIcc u₀ u₁ ×ˢ uIcc v₀ v₁)
        (fun p => Real.exp (ω p)) r φ := by
  let Q := uIcc u₀ u₁ ×ˢ uIcc v₀ v₁
  have hlog : (fun p => Real.log (Real.exp (ω p))) = ω := by
    funext p
    exact Real.log_exp _
  have hw : ContDiffOn ℝ 2 ω Q := by
    have hh := hs.2.2.1.log (fun p _ => (Real.exp_pos (ω p)).ne')
    rw [hlog] at hh
    exact hh
  have hH : ContDiffOn ℝ 2
      (fun p => -(partialU Q φ p*partialV Q φ p)+Λ/2*Real.exp (ω p)) Q :=
    ((Calc.contDiffOn_partialU hs.2.1 hφ).mul (Calc.contDiffOn_partialV hs.2.1 hφ)).neg.add
      (contDiffOn_const.mul hw.exp)
  have heq : EqOn (partialU Q (partialV Q ω))
      (fun p => -(partialU Q φ p*partialV Q φ p)+Λ/2*Real.exp (ω p)) Q := by
    intro p hp
    have hh := (hs.2.2.2.2.2.2 p hp).2.2.1
    rw [hlog] at hh
    linear_combination hh/2
  have hw3 := bnc09RpLoc_wave_regular_upgrade hu hv 2 hw hH heq hwU hwV
  have hR : ContDiffOn ℝ 3 (fun p => Λ/2*Real.exp (ω p)*r p) Q :=
    (contDiffOn_const.mul hw3.exp).mul hs.2.2.2.1
  have heqr : EqOn (partialU Q (partialV Q r)) (fun p => Λ/2*Real.exp (ω p)*r p) Q := by
    intro p hp
    linear_combination (hs.2.2.2.2.2.2 p hp).2.1/2
  have hr4 := bnc09RpLoc_wave_regular_upgrade hu hv 3
    (hs.2.2.2.1.of_le (by norm_num : (2:WithTop ℕ∞) ≤ 3)) hR heqr hrU hrV
  exact ⟨hw3,by norm_num,hs.2.1,hw3.exp,hr4,hφ,
    (fun p _ => Real.exp_pos _),hs.2.2.2.2.2.2⟩

end CriticalCollapse.BnChainA
