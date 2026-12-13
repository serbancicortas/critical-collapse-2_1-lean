module

public import CriticalCollapse.Proofs.C3Fwd.ConstraintLimit

@[expose] public section
namespace CriticalCollapse.C3Fwd
open Set Filter Topology Goursat

/-- Graph node P53G-CONV, all equations and constraints of the limit
(P52-GAPS L268–270): a classical limit of frozen solutions needs only
first-jet uniform convergence to satisfy the entire frozen system.
The wave equations and both constraints are proved through closed
coordinate derivatives; no second-jet convergence premise is imposed. -/
theorem p53gConv_solution_of_first_jet_limits
    {k : ℕ} (hk : 2 ≤ k) {a b T Λ ε₀ r₀ : ℝ}
    (hab : a < b) (hT : 0 < T) (hε₀ : 0 < ε₀) (hr₀ : 0 < r₀)
    {Ω R P : ℝ → ℝ × ℝ → ℝ} {l r φ : ℝ × ℝ → ℝ}
    (hsol : ∀ ε ∈ Ioo 0 ε₀,
      IsDoubleNullSolution k Λ (Icc a b ×ˢ Icc 0 T) (Ω ε) (R ε) (P ε))
    (hl : ContDiffOn ℝ k l (Icc a b ×ˢ Icc 0 T))
    (hr : ContDiffOn ℝ (k+1:ℕ) r (Icc a b ×ˢ Icc 0 T))
    (hφ : ContDiffOn ℝ k φ (Icc a b ×ˢ Icc 0 T))
    (hUL : ∀ j ≤ 1, TendstoUniformlyOn
      (fun ε => iteratedFDerivWithin ℝ j (fun p => Real.log (Ω ε p)) (Icc a b ×ˢ Icc 0 T))
      (iteratedFDerivWithin ℝ j l (Icc a b ×ˢ Icc 0 T)) (𝓝[>] (0:ℝ)) (Icc a b ×ˢ Icc 0 T))
    (hUR : ∀ j ≤ 1, TendstoUniformlyOn
      (fun ε => iteratedFDerivWithin ℝ j (R ε) (Icc a b ×ˢ Icc 0 T))
      (iteratedFDerivWithin ℝ j r (Icc a b ×ˢ Icc 0 T)) (𝓝[>] (0:ℝ)) (Icc a b ×ˢ Icc 0 T))
    (hUP : ∀ j ≤ 1, TendstoUniformlyOn
      (fun ε => iteratedFDerivWithin ℝ j (P ε) (Icc a b ×ˢ Icc 0 T))
      (iteratedFDerivWithin ℝ j φ (Icc a b ×ˢ Icc 0 T)) (𝓝[>] (0:ℝ)) (Icc a b ×ˢ Icc 0 T))
    (hlower : ∀ ε ∈ Ioo 0 ε₀, ∀ p ∈ Icc a b ×ˢ Icc 0 T, r₀ ≤ R ε p) :
    IsDoubleNullSolution k Λ (Icc a b ×ˢ Icc 0 T) (fun p => Real.exp (l p)) r φ ∧
      ∀ p ∈ Icc a b ×ˢ Icc 0 T, r₀ ≤ r p := by
  let Q := Icc a b ×ˢ Icc 0 T
  have hQ : UniqueDiffOn ℝ Q := (uniqueDiffOn_Icc hab).prod (uniqueDiffOn_Icc hT)
  obtain ⟨hwave,hlo⟩ := p53gConv_wave_of_first_limits hab hT hε₀ hr₀ hsol hlower hUL hUR hUP
  have hl2 : ContDiffOn ℝ 2 l Q := hl.of_le (by exact_mod_cast hk)
  have hr2 : ContDiffOn ℝ 2 r Q := hr.of_le
    (by exact_mod_cast (show 2 ≤ k+1 by omega))
  have hφ2 : ContDiffOn ℝ 2 φ Q := hφ.of_le (by exact_mod_cast hk)
  have hcon := p53gConv_constraints_of_first_limits hab hT hε₀ hsol hl2 hr2 hφ2 hUL hUR hUP
  let X := fun p => (r p,l p,φ p)
  let A := fun p => (partialU Q r p,partialU Q l p,partialU Q φ p)
  let B := fun p => (partialV Q r p,partialV Q l p,partialV Q φ p)
  have hpos : ∀ p ∈ uIcc a b ×ˢ uIcc 0 T, 0 < (X p).1 := by
    simpa only [uIcc_of_le hab.le,uIcc_of_le hT.le] using
      (fun p hp => hr₀.trans_le (hlo p hp))
  let Lr : (ℝ × ℝ × ℝ) →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)
  let Ll : (ℝ × ℝ × ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  let Lφ : (ℝ × ℝ × ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  have hmr := (GGGou2.projected_mixed_derivatives hab.ne hT.ne hwave hpos Lr).2
  have hml := (GGGou2.projected_mixed_derivatives hab.ne hT.ne hwave hpos Ll).2
  have hmφ := (GGGou2.projected_mixed_derivatives hab.ne hT.ne hwave hpos Lφ).2
  refine ⟨⟨hk,hQ,hl.exp,hr,hφ,(fun p hp => Real.exp_pos _),?_⟩,hlo⟩
  intro p hp
  have hp' : p ∈ uIcc a b ×ˢ uIcc 0 T := by
    simpa only [uIcc_of_le hab.le,uIcc_of_le hT.le] using hp
  have hR := hmr p hp'
  have hL := hml p hp'
  have hP := hmφ p hp'
  simp only [uIcc_of_le hab.le,uIcc_of_le hT.le] at hR hL hP
  change HasDerivWithinAt (fun s => partialV Q r (s,p.2))
    (waveF Λ (X p) (A p) (B p)).1 (Icc a b) p.1 at hR
  change HasDerivWithinAt (fun s => partialV Q l (s,p.2))
    (waveF Λ (X p) (A p) (B p)).2.1 (Icc a b) p.1 at hL
  change HasDerivWithinAt (fun s => partialV Q φ (s,p.2))
    (waveF Λ (X p) (A p) (B p)).2.2 (Icc a b) p.1 at hP
  have mixed (f : ℝ × ℝ → ℝ) (hf : ContDiffOn ℝ 2 f Q) (H : ℝ)
      (hh : HasDerivWithinAt (fun s => partialV Q f (s,p.2)) H (Icc a b) p.1) :
      partialU Q (partialV Q f) p=H := by
    have hd := Calc.hasDerivWithinAt_slice_partialU hp.2
      ((Calc.contDiffOn_partialV hQ hf).differentiableOn one_ne_zero p hp)
    exact (hd.derivWithin (uniqueDiffOn_Icc hab p.1 hp.1)).symm.trans
      (hh.derivWithin (uniqueDiffOn_Icc hab p.1 hp.1))
  have er := mixed r hr2 _ hR
  have el := mixed l hl2 _ hL
  have ep := mixed φ hφ2 _ hP
  dsimp only [waveF,X,A,B] at er el ep
  have hrp : 0 < r p := hr₀.trans_le (hlo p hp)
  have hpEq := (eq_div_iff (mul_ne_zero (by norm_num : (2:ℝ) ≠ 0) hrp.ne')).mp ep
  have heq : (fun q => Real.log (Real.exp (l q)))=l := by
    funext q
    exact Real.log_exp _
  refine ⟨?_,?_,?_,(hcon p hp).1,(hcon p hp).2⟩
  · linear_combination hpEq
  · linear_combination 2*er
  · rw [heq]
    linear_combination 2*el

end CriticalCollapse.C3Fwd
