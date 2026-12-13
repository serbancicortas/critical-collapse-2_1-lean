module

public import CriticalCollapse.Proofs.EpsChainB.FirstStripSmoothCorrectedChart
public import CriticalCollapse.Proofs.RrChainB.ChartInverse
public import CriticalCollapse.Proofs.GarfProv.Bridge

@[expose] public section

namespace CriticalCollapse.NonColl

open Set EpsChainB RrChainB

/-- Graph node SEAM-C3-S1 (RR64B-CLOSE §2.4 and RR-64-B-C23 §5.5).
The solution transferred on a smooth subinterval of the integral chart
uses the very same fields and global inverse as the whole corrected
strip. This also applies to open subintervals that exclude the seam. -/
theorem seamC3S1_correctedSideRestriction
    {a b β Λ : ℝ} {H : ℝ → ℝ} {J : Set ℝ}
    {S : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hab : a < b) (hβ : 0 < β) (hH : ContDiffOn ℝ 1 H (Icc a b))
    (hJ : J ⊆ Icc a b) (hOrd : J.OrdConnected)
    (hNt : J.Nontrivial) (hSmooth : ContDiffOn ℝ 3 H J)
    (hNeg : ∀ p ∈ S, p.2 < 0) (hMap : ∀ p ∈ S, negativePowerChart β p.2 ∈ J)
    (hSol : IsDoubleNullSolution 3 Λ S Ω r φ) :
    let g := renormalizedV H b
    let inv := Function.invFunOn g (Icc a b)
    let chart := fun p : ℝ × ℝ => (p.1,g (negativePowerChart β p.2))
    let back := fun q : ℝ × ℝ => (q.1,negativePowerChart β⁻¹ (inv q.2))
    let Lapse := fun q => Ω (back q)/(β*(-(back q).2)^(β-1))*Real.exp (-H (inv q.2))
    IsDoubleNullSolution 3 Λ (chart '' S) Lapse (r ∘ back) (φ ∘ back) ∧
    ∀ p ∈ S, back (chart p) = p := by
  intro g inv chart back Lapse
  have hGlobal := rrF1ChDef_diffeomorphism hab 1 hH
  obtain ⟨hLocal,_⟩ := firstStrip_correctedChart_sideDiffeo hH.continuousOn hJ hOrd hNt hSmooth
  let localInv := Function.invFunOn g J
  let localBack := fun q : ℝ × ℝ => (q.1,negativePowerChart β⁻¹ (localInv q.2))
  let localLapse := fun q => Ω (localBack q) /
    (β*(-(localBack q).2)^(β-1)*Real.exp (H (localInv q.2)))
  have hInv (p : ℝ × ℝ) (hp : p ∈ S) :
      localInv (chart p).2 = inv (chart p).2 :=
    (hLocal.leftInvOn (hMap p hp)).trans (hGlobal.leftInvOn (hJ (hMap p hp))).symm
  have hBack : EqOn localBack back (chart '' S) := by
    rintro _ ⟨p,hp,rfl⟩
    exact Prod.ext rfl (congrArg (negativePowerChart β⁻¹) (hInv p hp))
  have hLapse : EqOn localLapse Lapse (chart '' S) := by
    rintro _ ⟨p,hp,rfl⟩
    change Ω (localBack (chart p)) /
      (β*(-(localBack (chart p)).2)^(β-1)*Real.exp (H (localInv (chart p).2))) = _
    rw [hBack (mem_image_of_mem chart hp),hInv p hp]
    change Ω (back (chart p)) /
      (β*(-(back (chart p)).2)^(β-1)*Real.exp (H (inv (chart p).2))) =
        Ω (back (chart p))/(β*(-(back (chart p)).2)^(β-1))*Real.exp (-H (inv (chart p).2))
    simp only [Real.exp_neg, div_eq_mul_inv, mul_inv_rev, mul_left_comm, mul_comm]
  have hLocalSol : IsDoubleNullSolution 3 Λ (chart '' S) localLapse
      (r ∘ localBack) (φ ∘ localBack) :=
    firstStrip_solution_powerAndCorrectedSide hβ hNeg hH.continuousOn
      hJ hOrd hNt hSmooth hMap hSol
  refine ⟨GarfProv.solution_congr hLapse.symm (fun q hq => congrArg r (hBack hq).symm)
    (fun q hq => congrArg φ (hBack hq).symm) hLocalSol,?_⟩
  intro p hp
  refine Prod.ext ?_ ?_
  · rfl
  change negativePowerChart β⁻¹ (inv (g (negativePowerChart β p.2))) = p.2
  have hExact : inv (g (negativePowerChart β p.2)) = negativePowerChart β p.2 :=
    hGlobal.leftInvOn (hJ (hMap p hp))
  rw [hExact]
  exact negativePowerChart_inverse hβ.ne' (hNeg p hp)

end CriticalCollapse.NonColl
