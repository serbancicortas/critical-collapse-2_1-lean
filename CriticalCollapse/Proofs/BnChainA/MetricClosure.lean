module

public import CriticalCollapse.Proofs.BnChainA.MetricForcing
public import CriticalCollapse.Proofs.BnChainA.WaveConvergence

@[expose] public section
namespace CriticalCollapse.BnChainA
open Set Filter Topology GtCt14 Bnc04b

/-- Graph node BNC09-Rp-LOC#limit-c3, full metric jet convergence
: after the scalar loop, the actual lapse
transport gives all third log-lapse derivatives and the radius transport
gives all fourth radius derivatives, uniformly through the corner.
The premises are the lower extracted jets, the actual equations and
prescribed data; no top metric convergence or Cauchy premise is added. -/
theorem bnc09RpLoc_metric_jet_limits {c η Λ : ℝ} (hη : 0 < η)
    {rn ωn φn : ℕ → ℝ × ℝ → ℝ} {r ω φ : ℝ × ℝ → ℝ} {rC ωC : ℝ → ℝ}
    (hsn : ∀ n, IsDoubleNullSolution 3 Λ (bncQuadrant c η)
      (fun p => Real.exp (ωn n p)) (rn n) (φn n))
    (hs : IsDoubleNullSolution 3 Λ (bncQuadrant c η) (fun p => Real.exp (ω p)) r φ)
    (lr : UniformJetLimit 3 (bncQuadrant c η) rn r)
    (lw : UniformJetLimit 2 (bncQuadrant c η) ωn ω)
    (lp : UniformJetLimit 3 (bncQuadrant c η) φn φ)
    (hrC : ContDiffOn ℝ 4 rC (Icc 0 η))
    (hwC : ContDiffOn ℝ 3 ωC (Icc 0 η))
    (hbottom : ∀ n u, u ∈ Icc (c-η) c →
      rn n (u,c)=rn 0 (u,c) ∧ ωn n (u,c)=ωn 0 (u,c))
    (hrcone : Tendsto (fun n => YClass.ckNorm 4 η
      ((fun y => rn n (c,c+y))-rC)) atTop (𝓝 0))
    (hwcone : Tendsto (fun n => YClass.ckNorm 3 η
      ((fun y => ωn n (c,c+y))-ωC)) atTop (𝓝 0)) :
    UniformJetLimit 3 (bncQuadrant c η) ωn ω ∧
    UniformJetLimit 4 (bncQuadrant c η) rn r := by
  let Q := bncQuadrant c η
  have hu := hs.2.1
  have hc : IsCompact Q := isCompact_Icc.prod isCompact_Icc
  have logreg {w s t : ℝ × ℝ → ℝ}
      (h : IsDoubleNullSolution 3 Λ Q (fun p => Real.exp (w p)) s t) :
      ContDiffOn ℝ 3 w Q := by
    have hh := h.2.2.1.log (fun p _ => (Real.exp_pos (w p)).ne')
    have he : (fun p => Real.log (Real.exp (w p)))=w := by funext p; exact Real.log_exp _
    rwa [he] at hh
  have hwn (n : ℕ) := logreg (hsn n)
  have hw := logreg hs
  have hwn2 (n : ℕ) : ContDiffOn ℝ 2 (ωn n) Q := (hwn n).of_le (by norm_num)
  have hw2 : ContDiffOn ℝ 2 ω Q := hw.of_le (by norm_num)
  have hpn (n : ℕ) : ContDiffOn ℝ 3 (φn n) Q := (hsn n).2.2.2.2.1
  have hp : ContDiffOn ℝ 3 φ Q := hs.2.2.2.2.1
  have hrn (n : ℕ) : ContDiffOn ℝ 4 (rn n) Q := (hsn n).2.2.2.1
  have hrn3 (n : ℕ) : ContDiffOn ℝ 3 (rn n) Q := (hrn n).of_le (by norm_num)
  have hr3 : ContDiffOn ℝ 3 r Q := hs.2.2.2.1.of_le (by norm_num)
  let Hn := fun n p => -(partialU Q (φn n) p*partialV Q (φn n) p)+Λ/2*Real.exp (ωn n p)
  let H := fun p => -(partialU Q φ p*partialV Q φ p)+Λ/2*Real.exp (ω p)
  have cHn (n : ℕ) : ContDiffOn ℝ 2 (Hn n) Q :=
    ((Calc.contDiffOn_partialU hu (hpn n)).mul (Calc.contDiffOn_partialV hu (hpn n))).neg.add
      (contDiffOn_const.mul (hwn2 n).exp)
  have cH : ContDiffOn ℝ 2 H Q :=
    ((Calc.contDiffOn_partialU hu hp).mul (Calc.contDiffOn_partialV hu hp)).neg.add
      (contDiffOn_const.mul hw2.exp)
  have eqH (n : ℕ) : EqOn (partialU Q (partialV Q (ωn n))) (Hn n) Q := by
    intro p hp'
    have hh := ((hsn n).2.2.2.2.2.2 p hp').2.2.1
    have he : (fun q => Real.log (Real.exp (ωn n q)))=ωn n := by funext q; exact Real.log_exp _
    rw [he] at hh
    dsimp [Hn]
    linear_combination hh/2
  have lH := bnc09RpLoc_lapse_forcing_jet_limit hc hu Λ hwn2 hpn hw2 hp lw lp
  have wu := bnc09RpLoc_fixed_bottom_jets 3 (fun n u hu' => (hbottom n u hu').2)
  have wv := bnc09RpLoc_shifted_trace_jet_limit hη 3 hwn hwC hwcone
  have hI : uIcc c (c-η)=Icc (c-η) c := uIcc_of_ge (by linarith)
  have hJ : uIcc c (c+η)=Icc c (c+η) := uIcc_of_le (by linarith)
  have wnew := bnc09RpLoc_wave_jet_limit (show c ≠ c-η by linarith)
    (show c ≠ c+η by linarith) (k := 2) (by norm_num)
    (by simpa [hI,hJ,Q,bncQuadrant,Hn,H] using hwn)
    (by simpa [hI,hJ,Q,bncQuadrant,Hn,H] using cHn)
    (by simpa [hI,hJ,Q,bncQuadrant,Hn,H] using cH)
    (by simpa [hI,hJ,Q,bncQuadrant,Hn,H] using eqH)
    (by simpa [hI,hJ,Q,bncQuadrant,Hn,H] using lw)
    (by simpa [hI,hJ,Q,bncQuadrant,Hn,H] using lH)
    (by simpa only [hI] using wu) (by simpa only [hJ] using wv)
  have lw3 : UniformJetLimit 3 Q ωn ω := by simpa [hI,hJ,Q,bncQuadrant,Hn,H] using wnew.2
  let Rn := fun n p => Λ/2*Real.exp (ωn n p)*rn n p
  let R := fun p => Λ/2*Real.exp (ω p)*r p
  have cRn (n : ℕ) : ContDiffOn ℝ 3 (Rn n) Q :=
    (contDiffOn_const.mul (hwn n).exp).mul (hrn3 n)
  have cR : ContDiffOn ℝ 3 R Q := (contDiffOn_const.mul hw.exp).mul hr3
  have eqR (n : ℕ) : EqOn (partialU Q (partialV Q (rn n))) (Rn n) Q := by
    intro p hp'
    dsimp [Rn]
    linear_combination ((hsn n).2.2.2.2.2.2 p hp').2.1/2
  have lR := bnc09RpLoc_radius_forcing_jet_limit hc hu Λ hwn hrn3 hw hr3 lw3 lr
  have ru := bnc09RpLoc_fixed_bottom_jets 4 (fun n u hu' => (hbottom n u hu').1)
  have rv := bnc09RpLoc_shifted_trace_jet_limit hη 4 hrn hrC hrcone
  have rnew := bnc09RpLoc_wave_jet_limit (show c ≠ c-η by linarith)
    (show c ≠ c+η by linarith) (k := 3) (by norm_num)
    (by simpa [hI,hJ,Q,bncQuadrant,Rn,R] using hrn)
    (by simpa [hI,hJ,Q,bncQuadrant,Rn,R] using cRn)
    (by simpa [hI,hJ,Q,bncQuadrant,Rn,R] using cR)
    (by simpa [hI,hJ,Q,bncQuadrant,Rn,R] using eqR)
    (by simpa [hI,hJ,Q,bncQuadrant,Rn,R] using lr)
    (by simpa [hI,hJ,Q,bncQuadrant,Rn,R] using lR)
    (by simpa only [hI] using ru) (by simpa only [hJ] using rv)
  exact ⟨lw3,by simpa [hI,hJ,Q,bncQuadrant,Rn,R] using rnew.2⟩

end CriticalCollapse.BnChainA
