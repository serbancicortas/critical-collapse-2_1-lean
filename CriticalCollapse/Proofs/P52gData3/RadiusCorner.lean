module

public import CriticalCollapse.Proofs.P52gData3.RadiusData
public import CriticalCollapse.Proofs.Bnc04b.RadiusJets

@[expose] public section

namespace CriticalCollapse.P52gData

open Set

/-- Graph node P52G-DATAR (source L.1971–1973; P52-GAPS L.157): the
Taylor radius edge has the background radius jets through order k+1 at
the corner. The background ODE is derived from the frozen solution, and
the all-order matching induction is the landed predecessor. -/
theorem RadiusEdge.corner_jets {k : ℕ} {ε w C_H T Λ u : ℝ}
    {d : EdgeCoefficients k ε w C_H} (e : RadiusEdge d T)
    {I J : Set ℝ} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hsol : IsDoubleNullSolution k Λ (I ×ˢ J) Ω2 r φ)
    (hJ : UniqueDiffOn ℝ J) (hu : u ∈ I) (h0 : (0 : ℝ) ∈ J) (hT : 0 < T)
    (hlog : ∀ j ≤ k, d.logLapse j =
      iteratedDerivWithin j (fun V => Real.log (Ω2 (u,V))) J 0)
    (hscalar : ∀ j ≤ k, d.scalar j = iteratedDerivWithin j (fun V => φ (u,V)) J 0)
    (hq0 : e.radius 0 = r (u,0))
    (hq1 : derivWithin e.radius (Icc 0 T) 0 = derivWithin (fun V => r (u,V)) J 0) :
    ∀ j ≤ k + 1, iteratedDerivWithin j e.radius (Icc 0 T) 0 =
      iteratedDerivWithin j (fun V => r (u,V)) J 0 := by
  have hs := uniqueDiffOn_Icc hT
  have h0s : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT.le⟩
  have hmap : MapsTo (fun V : ℝ => (u,V)) J (I ×ˢ J) := fun _ hv => ⟨hu,hv⟩
  have htrace : ContDiffOn ℝ ⊤ (fun V : ℝ => (u,V)) J :=
    contDiffOn_const.prodMk contDiffOn_id
  have hr : ContDiffOn ℝ (k + 1) (fun V => r (u,V)) J :=
    hsol.2.2.2.1.comp (htrace.of_le (by simp)) hmap
  have hφ : ContDiffOn ℝ k (fun V => φ (u,V)) J :=
    hsol.2.2.2.2.1.comp (htrace.of_le (by simp)) hmap
  have hω : ContDiffOn ℝ k (fun V => Real.log (Ω2 (u,V))) J :=
    (hsol.2.2.1.log (fun p hp => (hsol.2.2.2.2.2.1 p hp).ne')).comp (htrace.of_le (by simp)) hmap
  have htaylor (c : ℕ → ℝ) : ContDiffOn ℝ k (Ode.taylorPoly k c) (Icc 0 T) :=
    ((Ode.contDiff_taylorPoly k c).of_le (by simp)).contDiffOn
  have hjet (c : ℕ → ℝ) (j : ℕ) (hj : j ≤ k) :
      iteratedDerivWithin j (Ode.taylorPoly k c) (Icc 0 T) 0 = c j := by
    rw [iteratedDerivWithin_eq_iteratedDeriv hs
      (((Ode.contDiff_taylorPoly k c).of_le (by simp)).contDiffAt) h0s]
    exact iteratedTaylor_at_zero k c hj
  have hderiv (c : ℕ → ℝ) (V : ℝ) (hV : V ∈ Icc 0 T) :
      derivWithin (Ode.taylorPoly k c) (Icc 0 T) V = deriv (Ode.taylorPoly k c) V :=
    ((Ode.contDiff_taylorPoly k c).differentiable (by simp)).differentiableAt.derivWithin (hs V hV)
  apply Bnc04b.auxiliaryVanishingJets_radiusInitial hs hJ h0s h0 e.regular hr
    (htaylor d.logLapse) hω (htaylor d.scalar) hφ
    (fun j hj => (hjet d.logLapse j hj).trans (hlog j hj))
    (fun j hj => (hjet d.scalar j hj).trans (hscalar j hj)) hq0 hq1
  · intro V hV
    dsimp only
    rw [hderiv d.logLapse V hV, hderiv d.scalar V hV, e.equation V hV]
    ring
  · exact Bnc04b.auxiliaryRadius_slice_ode hsol hJ hu

end CriticalCollapse.P52gData
