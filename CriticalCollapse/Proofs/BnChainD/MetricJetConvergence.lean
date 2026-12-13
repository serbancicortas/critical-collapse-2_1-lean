module

public import CriticalCollapse.Proofs.BnChainD.WaveJetConvergence
public import CriticalCollapse.Proofs.BnChainA.MetricForcing

@[expose] public section

set_option autoImplicit false

namespace CriticalCollapse.BnChainD

open Set Filter Topology GtCt14

/-- Graph node BNC09-06: C2 scalar and
C1 log-lapse convergence imply convergence of the actual lapse wave
forcing in C1. The frozen equation and prescribed pure second edge
jets then yield ALL log-lapse second jets, including the corner. -/
theorem bnc0906_lapse_c2_convergence {a b d e Λ : ℝ} (hab : a ≠ b) (hde : d ≠ e)
    {ωn rn φn : ℕ → ℝ × ℝ → ℝ} {ω φ : ℝ × ℝ → ℝ} {EU EV : ℝ → ℝ}
    (hs : ∀ n, IsDoubleNullSolution 2 Λ (uIcc a b ×ˢ uIcc d e)
      (fun p => Real.exp (ωn n p)) (rn n) (φn n))
    (hω : ContDiffOn ℝ 1 ω (uIcc a b ×ˢ uIcc d e))
    (hφ : ContDiffOn ℝ 2 φ (uIcc a b ×ˢ uIcc d e))
    (lω : UniformJetLimit 1 (uIcc a b ×ˢ uIcc d e) ωn ω)
    (lφ : UniformJetLimit 2 (uIcc a b ×ˢ uIcc d e) φn φ)
    (lU : TendstoUniformlyOn (fun n => iteratedDerivWithin 2 (fun u => ωn n (u,d)) (uIcc a b)) EU atTop (uIcc a b))
    (lV : TendstoUniformlyOn (fun n => iteratedDerivWithin 2 (fun v => ωn n (a,v)) (uIcc d e)) EV atTop (uIcc d e)) :
    ContDiffOn ℝ 2 ω (uIcc a b ×ˢ uIcc d e) ∧ UniformJetLimit 2 (uIcc a b ×ˢ uIcc d e) ωn ω := by
  let Q := uIcc a b ×ˢ uIcc d e
  have hK : IsCompact Q := isCompact_uIcc.prod isCompact_uIcc
  have hu : UniqueDiffOn ℝ Q := (hs 0).2.1
  have cωn (n : ℕ) : ContDiffOn ℝ 2 (ωn n) Q := by
    have ho : ContDiffOn ℝ 2 (fun p => Real.exp (ωn n p)) Q := (hs n).2.2.1
    have hh := ho.log (fun p _ => (Real.exp_pos (ωn n p)).ne')
    have he : (fun p => Real.log (Real.exp (ωn n p)))=ωn n := by funext p; exact Real.log_exp _
    rw [he] at hh
    exact hh
  have cφn := fun n => (hs n).2.2.2.2.1
  have cUn := fun n => Calc.contDiffOn_partialU hu (cφn n)
  have cVn := fun n => Calc.contDiffOn_partialV hu (cφn n)
  have cU := Calc.contDiffOn_partialU hu hφ
  have cV := Calc.contDiffOn_partialV hu hφ
  have cp := BnChainA.bnc09RpLoc_jet_mul hK hu cUn cVn cU cV lφ.2.1 lφ.2.2
  have cn := BnChainA.bnc09RpLoc_jet_const_mul hK hu
    (fun n => (cUn n).mul (cVn n)) (cU.mul cV) cp (-1)
  have ce := BnChainA.bnc09RpLoc_jet_exp hK hu
    (fun n => (cωn n).of_le (by norm_num)) hω lω
  have cs := BnChainA.bnc09RpLoc_jet_const_mul hK hu
    (fun n => ((cωn n).of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).exp) hω.exp ce (Λ/2)
  let Hn := fun n p => -(partialU Q (φn n) p*partialV Q (φn n) p)+Λ/2*Real.exp (ωn n p)
  let H := fun p => -(partialU Q φ p*partialV Q φ p)+Λ/2*Real.exp (ω p)
  have chn (n : ℕ) : ContDiffOn ℝ 1 (Hn n) Q :=
    ((cUn n).mul (cVn n)).neg.add (contDiffOn_const.mul ((cωn n).of_le (by norm_num)).exp)
  have ch : ContDiffOn ℝ 1 H Q := (cU.mul cV).neg.add (contDiffOn_const.mul hω.exp)
  have lh : UniformJetLimit 1 Q Hn H := by
    simpa only [neg_one_mul] using BnChainA.bnc09RpLoc_jet_add hu
      (fun n => contDiffOn_const.mul ((cUn n).mul (cVn n)))
      (fun n => contDiffOn_const.mul ((cωn n).of_le (by norm_num)).exp)
      (contDiffOn_const.mul (cU.mul cV)) (contDiffOn_const.mul hω.exp) cn cs
  have heq (n : ℕ) : EqOn (partialU Q (partialV Q (ωn n))) (Hn n) Q := by
    intro p hp
    have he := ((hs n).2.2.2.2.2.2 p hp).2.2.1
    have el : (fun p => Real.log (Real.exp (ωn n p)))=ωn n := by funext p; exact Real.log_exp _
    rw [el] at he
    dsimp only [Hn]
    linarith
  exact bnc0906_wave_c2_convergence hab hde cωn chn ch heq lω lh lU lV

/-- Graph node BNC09-06: the actual frozen
radius wave equation, C2 log-lapse/radius limits and prescribed pure
third edge jets reconstruct ALL radius third jets on the closed
rectangle. No third derivative of the limiting radius is assumed. -/
theorem bnc0906_radius_c3_convergence {a b d e Λ : ℝ} (hab : a ≠ b) (hde : d ≠ e)
    {ωn rn φn : ℕ → ℝ × ℝ → ℝ} {ω r : ℝ × ℝ → ℝ} {EU EV : ℝ → ℝ}
    (hs : ∀ n, IsDoubleNullSolution 2 Λ (uIcc a b ×ˢ uIcc d e)
      (fun p => Real.exp (ωn n p)) (rn n) (φn n))
    (hω : ContDiffOn ℝ 2 ω (uIcc a b ×ˢ uIcc d e))
    (hr : ContDiffOn ℝ 2 r (uIcc a b ×ˢ uIcc d e))
    (lω : UniformJetLimit 2 (uIcc a b ×ˢ uIcc d e) ωn ω)
    (lr : UniformJetLimit 2 (uIcc a b ×ˢ uIcc d e) rn r)
    (lU : TendstoUniformlyOn (fun n => iteratedDerivWithin 3 (fun u => rn n (u,d)) (uIcc a b)) EU atTop (uIcc a b))
    (lV : TendstoUniformlyOn (fun n => iteratedDerivWithin 3 (fun v => rn n (a,v)) (uIcc d e)) EV atTop (uIcc d e)) :
    ContDiffOn ℝ 3 r (uIcc a b ×ˢ uIcc d e) ∧ UniformJetLimit 3 (uIcc a b ×ˢ uIcc d e) rn r := by
  let Q := uIcc a b ×ˢ uIcc d e
  have hK : IsCompact Q := isCompact_uIcc.prod isCompact_uIcc
  have hu : UniqueDiffOn ℝ Q := (hs 0).2.1
  have cωn (n : ℕ) : ContDiffOn ℝ 2 (ωn n) Q := by
    have ho : ContDiffOn ℝ 2 (fun p => Real.exp (ωn n p)) Q := (hs n).2.2.1
    have hh := ho.log (fun p _ => (Real.exp_pos (ωn n p)).ne')
    have he : (fun p => Real.log (Real.exp (ωn n p)))=ωn n := by funext p; exact Real.log_exp _
    rw [he] at hh
    exact hh
  have crn := fun n => (hs n).2.2.2.1
  let Hn := fun n p => Λ/2*Real.exp (ωn n p)*rn n p
  let H := fun p => Λ/2*Real.exp (ω p)*r p
  have ce := BnChainA.bnc09RpLoc_jet_exp hK hu cωn hω lω
  have cs := BnChainA.bnc09RpLoc_jet_const_mul hK hu (fun n => (cωn n).exp) hω.exp ce (Λ/2)
  have chn (n : ℕ) : ContDiffOn ℝ 2 (Hn n) Q :=
    (contDiffOn_const.mul (cωn n).exp).mul ((crn n).of_le (by norm_num))
  have ch : ContDiffOn ℝ 2 H Q := (contDiffOn_const.mul hω.exp).mul hr
  have lh : UniformJetLimit 2 Q Hn H := BnChainA.bnc09RpLoc_jet_mul hK hu
    (fun n => contDiffOn_const.mul (cωn n).exp) (fun n => (crn n).of_le (by norm_num))
    (contDiffOn_const.mul hω.exp) hr cs lr
  have heq (n : ℕ) : EqOn (partialU Q (partialV Q (rn n))) (Hn n) Q := by
    intro p hp
    have he := ((hs n).2.2.2.2.2.2 p hp).2.1
    dsimp only [Hn]
    linarith
  exact bnc0906_wave_c3_convergence hab hde crn chn ch heq lr lh lU lV

end CriticalCollapse.BnChainD
