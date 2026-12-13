module

public import CriticalCollapse.Proofs.Rho260.Ext3Bounds
public import CriticalCollapse.Proofs.YClass.Y3Restrict
public import CriticalCollapse.Proofs.YClass.Y1

@[expose] public section
namespace CriticalCollapse.Rho260
open Set YClass Rho254

/-- Graph node C3-CT-MAIN#rho-extension (b) (325–327):
after restricting to rho_hat and applying E_3, both data norms and the C1 norm
have the same absolute bound; the datum interval is admissible for CORE. -/
theorem c3CtMainRhoExtension_data {α ρ M M3 : ℝ} {φ : ℝ → ℝ}
    (hα : 1/2 < α ∧ α < 1) (hρ : 0 < ρ)
    (hφ : MemY3 α ρ φ)
    (hM : yNorm α ρ φ ≤ M) (hM3 : y3Norm α ρ φ ≤ M3) :
    let ψ := ext3 (rhoHat ρ) φ
    let L := 2*rhoHat ρ
    0 < L ∧ L ≤ 1 ∧ MemY α L ψ ∧ MemY3 α L ψ ∧
      yNorm α L ψ ≤ cE*M ∧ y3Norm α L ψ ≤ cE*M3 ∧
      ckNorm 1 L ψ ≤ cE*M ∧ ψ 0 = φ 0 ∧
      EqOn ψ φ (Icc 0 (rhoHat ρ)) ∧
      (∀ δ, δ ≤ 64/17*rhoHat ρ → 17/32*δ ≤ L) := by
  dsimp only
  have hφY := (gtCtY1_c3_subset hα.2.le hφ.1).1
  obtain ⟨hh,hhρ,hh1,hL1,hcap⟩ := c3CtMainRhoExtension_cap ρ hρ
  obtain ⟨hY,hYN⟩ := memY_restrict hφY hh hhρ
  obtain ⟨hY3,hY3N⟩ := memY3_restrict hφ hh hhρ
  have hE := ext3_memY hh hα hY
  have hE3 := ext3_memY3 hh hα hY3
  have hc : 0 ≤ cE := by norm_num [cE]
  have hEN := hE.2.2.trans (mul_le_mul_of_nonneg_left (hYN.trans hM) hc)
  have hEN3 := hE3.2.2.trans (mul_le_mul_of_nonneg_left (hY3N.trans hM3) hc)
  have hC1 : ckNorm 1 (2*rhoHat ρ) (ext3 (rhoHat ρ) φ) ≤ cE*M :=
    ((ckNorm_mono hE.1.1 (by norm_num : (1:ℕ) ≤ 2)).trans
      (le_add_of_nonneg_right ySemi_nonneg)).trans hEN
  have heq : EqOn (ext3 (rhoHat ρ) φ) φ (Icc 0 (rhoHat ρ)) :=
    fun x hx => reflExt_of_le hx.2
  exact ⟨by positivity,hL1,hE.1,hE3.1,hEN,hEN3,hC1,
    heq ⟨le_rfl,hh.le⟩,heq,hcap⟩

end CriticalCollapse.Rho260
