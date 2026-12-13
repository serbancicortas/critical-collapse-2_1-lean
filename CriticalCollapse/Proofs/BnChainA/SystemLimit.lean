module

public import CriticalCollapse.Proofs.GtCt14.Limit
public import CriticalCollapse.Proofs.C3Fwd.LimitFlux

@[expose] public section
namespace CriticalCollapse.BnChainA
open Set Filter Topology Abel GtCt14

/-- Graph node BNC09-Rp-LOC#limit-c3, system passage
: the C2 log-lapse/scalar and C3 radius limit
of actual classical approximants satisfies all five frozen equations
on the same closed carrier. Positivity of the limit lapse is derived
from its exponential representation. No limiting equation is an input. -/
theorem bnc09RpLoc_system_of_jet_limit {D : Set (ℝ × ℝ)} {Λ : ℝ}
    (hD : UniqueDiffOn ℝ D)
    {rn ωn φn : ℕ → ℝ × ℝ → ℝ} {r ω φ : ℝ × ℝ → ℝ}
    (hs : ∀ n, IsDoubleNullSolution 3 Λ D (fun p => Real.exp (ωn n p)) (rn n) (φn n))
    (hr : ContDiffOn ℝ 3 r D) (hω : ContDiffOn ℝ 2 ω D) (hφ : ContDiffOn ℝ 2 φ D)
    (lr : UniformJetLimit 3 D rn r) (lw : UniformJetLimit 2 D ωn ω)
    (lp : UniformJetLimit 2 D φn φ) :
    IsDoubleNullSolution 2 Λ D (fun p => Real.exp (ω p)) r φ := by
  have wn2 (n : ℕ) : ContDiffOn ℝ 2 (ωn n) D := by
    have hh := ((hs n).2.2.1.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)).log
      (fun p _ => (Real.exp_pos (ωn n p)).ne')
    simpa only [Real.log_exp] using hh
  have rn2 (n : ℕ) : ContDiffOn ℝ 2 (rn n) D := (hs n).2.2.2.1.of_le (by norm_num)
  have hr2 : ContDiffOn ℝ 2 r D := hr.of_le (by norm_num)
  have eqLimit {a b : ℝ} {A B : ℕ → ℝ}
      (hA : Tendsto A atTop (𝓝 a)) (hB : Tendsto B atTop (𝓝 b))
      (he : ∀ n, A n = B n) : a = b :=
    tendsto_nhds_unique hA (hB.congr (fun n => (he n).symm))
  refine ⟨by norm_num,hD,hω.exp,hr,hφ,(fun p _ => Real.exp_pos _),?_⟩
  intro p hp
  have r0 := lr.tendsto.tendsto_at hp
  have w0 := lw.tendsto.tendsto_at hp
  have rU := lr.2.1.tendsto.tendsto_at hp
  have rV := lr.2.2.tendsto.tendsto_at hp
  have wU := lw.2.1.tendsto.tendsto_at hp
  have wV := lw.2.2.tendsto.tendsto_at hp
  have pU := lp.2.1.tendsto.tendsto_at hp
  have pV := lp.2.2.tendsto.tendsto_at hp
  have rUV := lr.2.2.2.1.tendsto.tendsto_at hp
  have wUV := lw.2.2.2.1.tendsto.tendsto_at hp
  have pUV := lp.2.2.2.1.tendsto.tendsto_at hp
  have rUU := lr.2.1.2.1.tendsto.tendsto_at hp
  have rVV := lr.2.2.2.2.tendsto.tendsto_at hp
  have hExp := Real.continuous_exp.continuousAt.tendsto.comp w0
  have hInv := hExp.inv₀ (Real.exp_ne_zero _)
  refine ⟨?_,?_,?_,?_,?_⟩
  · exact eqLimit ((tendsto_const_nhds.mul r0).mul pUV)
      ((rU.mul pV).neg.sub (rV.mul pU)) (fun n => ((hs n).2.2.2.2.2.2 p hp).1)
  · exact eqLimit (tendsto_const_nhds.mul rUV) ((tendsto_const_nhds.mul hExp).mul r0)
      (fun n => ((hs n).2.2.2.2.2.2 p hp).2.1)
  · have hlog : (fun p => Real.log (Real.exp (ω p))) = ω := by funext p; exact Real.log_exp _
    rw [hlog]
    apply eqLimit (tendsto_const_nhds.mul wUV)
      (((tendsto_const_nhds.mul pU).mul pV).add (tendsto_const_nhds.mul hExp))
    intro n
    have hh := ((hs n).2.2.2.2.2.2 p hp).2.2.1
    have he : (fun q => Real.log (Real.exp (ωn n q))) = ωn n := by
      funext q
      exact Real.log_exp _
    rw [he] at hh
    exact hh
  · change fderivWithin ℝ (fun x => (Real.exp (ω x))⁻¹ *
      fderivWithin ℝ r D x (1,0)) D p (1,0) = _
    rw [C3Fwd.p53gConv_flux_derivative hD hω hr2 hp (1,0)]
    apply eqLimit (hInv.mul (rUU.sub (wU.mul rU))) (((hInv.mul r0).mul (pU.pow 2)).neg)
    intro n
    have hh := ((hs n).2.2.2.2.2.2 p hp).2.2.2.1
    change fderivWithin ℝ (fun x => (Real.exp (ωn n x))⁻¹ *
      fderivWithin ℝ (rn n) D x (1,0)) D p (1,0) = _ at hh
    rwa [C3Fwd.p53gConv_flux_derivative hD (wn2 n) (rn2 n) hp (1,0)] at hh
  · change fderivWithin ℝ (fun x => (Real.exp (ω x))⁻¹ *
      fderivWithin ℝ r D x (0,1)) D p (0,1) = _
    rw [C3Fwd.p53gConv_flux_derivative hD hω hr2 hp (0,1)]
    apply eqLimit (hInv.mul (rVV.sub (wV.mul rV))) (((hInv.mul r0).mul (pV.pow 2)).neg)
    intro n
    have hh := ((hs n).2.2.2.2.2.2 p hp).2.2.2.2
    change fderivWithin ℝ (fun x => (Real.exp (ωn n x))⁻¹ *
      fderivWithin ℝ (rn n) D x (0,1)) D p (0,1) = _ at hh
    rwa [C3Fwd.p53gConv_flux_derivative hD (wn2 n) (rn2 n) hp (0,1)] at hh

end CriticalCollapse.BnChainA
