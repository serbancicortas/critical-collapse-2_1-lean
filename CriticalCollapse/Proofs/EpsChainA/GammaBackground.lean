module

public import CriticalCollapse.Proofs.MgEndA.GammaVariation

@[expose] public section
namespace CriticalCollapse.EpsChainA
open Set Filter Topology

/-- Graph node P:future-non-collapsing-proposition#gamma-background-exterior
(source L2358–2359), analytic assembly. Integrate the logarithmic outgoing
bound and combine it with the COMPLETE C0-minus limit and relative error.
The resulting coefficient is chosen before the initial time, width and
fields, and depends only on K and CB. Supplying the logarithmic bound from
the complete exterior proposition remains a separate source application. -/
theorem gammaBackgroundExterior_of_logDerivative_and_limit
    (c Lambda K CB : ℝ) (hK : 0 ≤ K) (hCB : 0 ≤ CB)
    (hc : 3/4 ≤ c^2) (hc1 : c^2 < 1) :
    ∃ C > 0, ∀ uIn : ℝ, |uIn| ≤ 1 → ∀ V0 ∈ Ioc (0 : ℝ) 1,
      ∀ gamma q : ℝ × ℝ → ℝ,
      (∀ u ∈ Ico uIn 0, ∀ V ∈ Icc 0 V0, 0 < gamma (u,V)) →
      (∀ u ∈ Ico uIn 0, ∀ V ∈ Icc 0 V0,
        HasDerivWithinAt (fun W => Real.log (gamma (u,W))) (q (u,V)) (Icc 0 V0) V) →
      (∀ u ∈ Ico uIn 0, ∀ V ∈ Icc 0 V0, |q (u,V)| ≤ K*|u|^(c^2+1)) →
      (∀ u ∈ Ico uIn 0,
        Tendsto (fun V => gamma (u,V)) (𝓝[<] 0) (𝓝 (gamma (u,0))) ∧
        ∃ e : ℝ, gamma (u,0) = (4*(c^2+2)/|Lambda|)*|u|^(-2 : ℝ)*(1+e) ∧
          |e| ≤ CB*|u|^(2-c^2*(c^2+1))) →
      ∀ u ∈ Ico uIn 0, ∀ V ∈ Icc 0 V0,
        ∃ e0 e1 : ℝ,
          gamma (u,V) = gamma (u,0)*(1+e0) ∧
          |e0| ≤ C*V*|u|^(c^2+1) ∧
          gamma (u,V) = (4*(c^2+2)/|Lambda|)*|u|^(-2 : ℝ)*(1+e1) ∧
          |e1| ≤ C*|u|^(2-c^2*(c^2+1)) := by
  let A := Real.exp K*K
  let C := 1+A+CB+A*CB
  have hA : 0 ≤ A := mul_nonneg (Real.exp_pos _).le hK
  have hC : 0 < C := by dsimp only [C]; positivity
  have hAC : A ≤ C := by dsimp only [C]; nlinarith [mul_nonneg hA hCB]
  have hBC : CB+A+A*CB ≤ C := by dsimp only [C]; ring_nf; linarith
  refine ⟨C,hC,?_⟩
  intro uIn huIn V0 hV0 gamma q hg hd hq hC0 u hu V hV
  have hu0 : 0 < |u| := abs_pos.mpr hu.2.ne
  have hu1 : |u| ≤ 1 := by
    have hi : uIn < 0 := hu.1.trans_lt hu.2
    rw [abs_of_neg hu.2,abs_of_neg hi] at *
    linarith [hu.1]
  have hb : |u|^(c^2+1) ≤ 1 := Real.rpow_le_one hu0.le hu1 (by positivity)
  have hd0 : 0 ≤ 2-c^2*(c^2+1) := by
    have hx := mul_nonneg (sq_nonneg c) (show 0 ≤ 1-c^2 by linarith)
    nlinarith
  have hbd : 2-c^2*(c^2+1) ≤ c^2+1 := by nlinarith [sq_nonneg (c^2)]
  have hpow : |u|^(c^2+1) ≤ |u|^(2-c^2*(c^2+1)) :=
    Real.rpow_le_rpow_of_exponent_ge hu0 hu1 hbd
  have hpow1 : |u|^(2-c^2*(c^2+1)) ≤ 1 := Real.rpow_le_one hu0.le hu1 hd0
  have hVn : 0 ≤ V := hV.1
  have hV0n : 0 ≤ V0 := hV0.1.le
  have hArg : K*|u|^(c^2+1)*V0 ≤ K := by
    calc
      _ ≤ K*1*1 := by gcongr; exact hV0.2
      _ = K := by ring
  have H := MgEndA.mgAppMass_gammaRelative_of_logDerivative hV0.1.le
    (mul_nonneg hK (Real.rpow_nonneg hu0.le _)) (hg u hu) (hd u hu) (hq u hu) V hV
  let e0 := gamma (u,V)/gamma (u,0)-1
  have hE0 : |e0| ≤ A*V*|u|^(c^2+1) := by
    calc
      _ ≤ (Real.exp ((K*|u|^(c^2+1))*V0)*(K*|u|^(c^2+1)))*V := H
      _ ≤ (Real.exp K*(K*|u|^(c^2+1)))*V := by
        apply mul_le_mul_of_nonneg_right _ hVn
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact Real.exp_le_exp.mpr hArg
      _ = _ := by dsimp only [A]; ring
  have hgamma : gamma (u,V) = gamma (u,0)*(1+e0) := by
    dsimp only [e0]
    field_simp [(hg u hu 0 ⟨le_rfl,hV0.1.le⟩).ne']
    ring
  obtain ⟨eB,hBase,hEB⟩ := (hC0 u hu).2
  have hE0d : |e0| ≤ A*|u|^(2-c^2*(c^2+1)) := by
    calc
      _ ≤ A*V*|u|^(c^2+1) := hE0
      _ ≤ A*1*|u|^(2-c^2*(c^2+1)) := by gcongr; exact hV.2.trans hV0.2
      _ = _ := by ring
  have hEB1 : |eB| ≤ CB := hEB.trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hpow1 hCB)
  refine ⟨e0,eB+e0+eB*e0,hgamma,hE0.trans (by gcongr),?_,?_⟩
  · rw [hgamma,hBase]
    ring
  · calc
      _ ≤ |eB|+|e0|+|eB*e0| := (abs_add_le _ _).trans (by gcongr; exact abs_add_le _ _)
      _ ≤ CB*|u|^(2-c^2*(c^2+1))+A*|u|^(2-c^2*(c^2+1))+
          CB*(A*|u|^(2-c^2*(c^2+1))) := by rw [abs_mul]; gcongr
      _ = (CB+A+A*CB)*|u|^(2-c^2*(c^2+1)) := by ring
      _ ≤ C*|u|^(2-c^2*(c^2+1)) := by gcongr

end CriticalCollapse.EpsChainA
