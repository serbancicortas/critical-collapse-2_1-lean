module

public import CriticalCollapse.Proofs.CondP_region_ii_epsilon_part_1_proposition.BondiPowerTransfer
public import CriticalCollapse.Proofs.RrChainC.Bondi
public import CriticalCollapse.Proofs.RrChainB.Chart

@[expose] public section
namespace CriticalCollapse.Cond

open Set EpsChainB RrChainB RrChainC

/-- Proposition 6.4, L.2562 and L.2614. Agreement of the two terminal anomalies
up to the strip endpoint gives the same corrected coordinate in the Bondi weight. -/
theorem firstStrip_bondiChart_eq {seam Vend Z : ℝ} {A A₀ inv : ℝ → ℝ}
    (hZ : Z ≤ Vend)
    (h : ∀ W ≤ Vend, A (inv (if seam < W then W else seam)) =
      A₀ (inv (if seam < W then W else seam))) :
    renormalizedV (fun W => if seam < W then A (inv W) else A (inv seam)) Vend Z =
    renormalizedV (fun W => if seam < W then A₀ (inv W) else A₀ (inv seam)) Vend Z := by
  unfold renormalizedV
  congr 1
  apply intervalIntegral.integral_congr
  intro W hW
  rw [uIcc_comm, uIcc_of_le hZ] at hW
  have he := h W hW.2
  apply congrArg Real.exp
  by_cases hs : seam < W <;> simpa only [hs,ite_true,ite_false] using he

/-- Proposition 6.4 (L.2614–2623). Read the quantitative four-field Bondi
estimate on the physical mixed polygon using the verified power-chart identities. -/
theorem firstStrip_transferBondiBound {D S : Set (ℝ × ℝ)} {Λ b B : ℝ}
    {Ω r φ : ℝ × ℝ → ℝ}
    (hb : 0 < b) (hn : ∀ p ∈ S, p.2 < 0) (hSD : S ⊆ D)
    (hs : IsDoubleNullSolution 3 Λ S Ω r φ) (hd : IsDoubleNullSolution 3 Λ D Ω r φ)
    (hi : D ⊆ closure (interior D)) (hr : ∀ p ∈ S, 0 < r p)
    (hv : ∀ p ∈ D, 0 < partialV D r p) {p : ℝ × ℝ} (hp : p ∈ S)
    {j : ℕ} (hj : j ≤ 3) {A A₀ : ℝ} (hW : A = A₀) :
    let F := fun p : ℝ × ℝ => (p.1,negativePowerChart b p.2)
    let T := F '' S
    let w := fun p : ℝ × ℝ => (p.1,negativePowerChart b⁻¹ p.2)
    let R := r ∘ w
    let Φ := φ ∘ w
    let L := fun p => Ω (w p)/(b*(-(w p).2)^(b-1))
    let x := |p.1|
    let W := fun Z : ℝ => |Z|^(1/2:ℝ)*x^(-20:ℝ)
    let dr := (radialOperator T R)^[j]
    let Dr := (BdBondi.radial D r)^[j]
    (|dr (Gt36.bondiGamma T L R) (F p)| ≤ B*(x^(-2-(j:ℝ)) + W A) ∧
      |dr (Gt36.bondiGammabar T R) (F p)| ≤ B*(x^(-(j:ℝ)) + W A) ∧
      |dr Φ (F p)| ≤ B*(x^(-(j:ℝ)) + W A) ∧
      |dr (partialU T Φ) (F p)| ≤ B*(x^(-1-(j:ℝ)) + W A)) →
    |Dr (Gt36.bondiGamma D Ω r) p| ≤ B*(x^(-2-(j:ℝ)) + W A₀) ∧
      |Dr (Gt36.bondiGammabar D r) p| ≤ B*(x^(-(j:ℝ)) + W A₀) ∧
      |Dr φ p| ≤ B*(x^(-(j:ℝ)) + W A₀) ∧
      |Dr (partialU D φ) p| ≤ B*(x^(-1-(j:ℝ)) + W A₀) := by
  intro F T w R Φ L x W dr Dr h
  have hOp : radialOperator T R = BdBondi.radial T R := by
    funext f z
    exact mul_comm _ _ |>.trans (div_eq_mul_inv _ _).symm
  obtain ⟨eγ,eb,eφ,eN⟩ := firstStrip_bondiPowerJets hb hn hSD hs hd hi hr hv j hj p hp
  subst A₀
  dsimp only [dr] at h
  rw [hOp,eγ,eb,eφ,eN] at h
  exact h

end CriticalCollapse.Cond
