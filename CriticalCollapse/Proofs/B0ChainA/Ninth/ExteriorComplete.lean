module

public import CriticalCollapse.Proofs.B0ChainA.Ninth.ConvergenceSource
public import CriticalCollapse.Proofs.B0ChainA.Recovery.B0ChainA.ExteriorAssembly

@[expose] public section
namespace CriticalCollapse.B0ChainANinth
open CriticalCollapse.B0ChainARecovery
open CriticalCollapse.B0ChainA
open Set Filter Topology B0 Elem P51x289

/-- Graph node B0-IN51 (BRANCH-ZERO L.146-158), universal exterior source
form: for EVERY background satisfying the exact cone hypotheses, construct
E1/E1-prime/E3 from the complete classical convergence theorem. No exterior
root premise, transverse matching premise or extra regularity premise occurs.
The standing kappa and C_H precede every cutoff and every background. -/
theorem b0In51_on_any_background (n : ℕ) (hn : 4 ≤ n) (Λ κ C_H : ℝ)
    (hΛ : Λ < 0) (hκ : 0 < κ) (hCH : 1 ≤ C_H) :
    ∃ U Vstar C : ℝ, 0 < U ∧ 0 < Vstar ∧ 1 ≤ C ∧
    ∀ uIn V₀ : ℝ, |uIn| ≤ U → uIn < 0 → 0 < V₀ → V₀ ≤ Vstar →
    ∀ B : ExteriorBackground 3 n Λ κ C_H uIn,
    let c := Elem.b0c n
    let α := Elem.b0alpha n
        ∃ Ω2E rE φE : ℝ × ℝ → ℝ,
          let RExt := Set.Ico uIn 0 ×ˢ Set.Icc 0 V₀
          let lΩE : ℝ × ℝ → ℝ := fun q => Real.log (Ω2E q)
          -- (E1) C^3 extension on R_Ext (L.1845–1848)
          IsDoubleNullSolution 3 Λ RExt Ω2E rE φE ∧
          -- E1-prime is order-zero agreement only.
          (∀ u ∈ Set.Ico uIn 0,
            Ω2E (u, 0) = B.lapse (u, 0) ∧ rE (u, 0) = B.radius (u, 0) ∧ φE (u, 0) = B.scalar (u, 0)) ∧
          -- (E3) quantitative estimates `(phi on C0-)`–`(Omega on C0-)` on R_Ext (L.1849)
          (∀ p ∈ RExt,
            C⁻¹ * |Real.log (-p.1)| ≤ |φE p| ∧ |φE p| ≤ C * |Real.log (-p.1)| ∧
            C⁻¹ * |p.1|⁻¹ ≤ |partialU RExt φE p| ∧ |partialU RExt φE p| ≤ C * |p.1|⁻¹ ∧
            (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
              |((partialV RExt)^[j] φE) p| ≤ C * |p.1| ^ ((j : ℝ) * (c ^ 2 + 1))) ∧
            (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
              |((partialV RExt)^[j - 1] (partialU RExt (partialV RExt φE))) p| ≤
                C * |p.1| ^ ((j : ℝ) * (c ^ 2 + 1) - 1)) ∧
            |rE p - -p.1 / 2| ≤ C * |p.1| ^ (c ^ 2 + 2) ∧
            |partialU RExt rE p + 1 / 2| ≤ C * |p.1| ^ (c ^ 2 + 1) ∧
            |partialV RExt rE p - κ / 2 * |p.1| ^ (c ^ 2 + 2)| ≤
              C * (|κ / 2 * |p.1| ^ (c ^ 2 + 2)| * |p.1| ^ (2 - α)) ∧
            (∀ i : ℕ, i ≤ 3 + 1 →
              |((partialV RExt)^[i] rE) p| ≤ C * |p.1| ^ ((i : ℝ) * (c ^ 2 + 1) + 1)) ∧
            |partialU RExt rE p| ≤ C ∧
            (∀ i : ℕ, 1 ≤ i → i ≤ 3 + 1 →
              |((partialV RExt)^[i - 1] (partialU RExt (partialV RExt rE))) p| ≤
                C * |p.1| ^ ((i : ℝ) * (c ^ 2 + 1))) ∧
            C⁻¹ * |p.1| ^ (c ^ 2) ≤ Ω2E p ∧ Ω2E p ≤ C * |p.1| ^ (c ^ 2) ∧
            |partialU RExt Ω2E p| ≤ C * |p.1| ^ (c ^ 2 - 1) ∧
            (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
              |((partialV RExt)^[j] lΩE) p| ≤ C * |p.1| ^ ((j : ℝ) * (c ^ 2 + 1))) ∧
            (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
              |((partialV RExt)^[j - 1] (partialU RExt (partialV RExt lΩE))) p| ≤
                C * |p.1| ^ ((j : ℝ) * (c ^ 2 + 1) - 1))) := by
  let w := b0c n^2+1
  have hw : 0 < w := by dsimp [w]; positivity
  obtain ⟨UE,VE,C,hUE,hVE,hC,HE⟩ := b0In51_of_complete_convergence n hn Λ κ C_H hΛ hκ hCH
  obtain ⟨UC,VC,hUC,_,hVC,_,HC⟩ := B0ChainANinth.p53gConv_complete n 3 hn (by norm_num)
    Λ κ C_H (w/6) (w/3) (w/2) (w/6) (2*w/3) hΛ hκ hCH
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
  refine ⟨min UE UC,min VE VC,C,lt_min hUE hUC,lt_min hVE hVC,hC,?_⟩
  intro uIn V₀ hu huIn hV₀ hV B
  exact HE uIn V₀ (hu.trans (min_le_left _ _)) huIn hV₀ (hV.trans (min_le_left _ _)) B
    (HC uIn V₀ huIn (hu.trans (min_le_right _ _)) hV₀ (hV.trans (min_le_right _ _)) B)

end CriticalCollapse.B0ChainANinth
