module

public import CriticalCollapse.Proofs.B0ChainA.Recovery.Prio5.Rows
public import CriticalCollapse.Proofs.B0ChainA.Recovery.Prio5.AuxiliaryFamily
public import CriticalCollapse.Proofs.ExtOwnerC.ConvExport

@[expose] public section
namespace CriticalCollapse.B0ChainARecovery.Prio5
open Set P51x289

/-- Graph node B0-IN51: direct assembly of
E1, order-zero E1′ and all E3 rows from the complete transitive predecessor
P53G-CONV. Auxiliary families, BASE, all mixed rows and a common uniform
constant are constructed internally. Every clause C1–C4 remains in the
named predecessor, even though the proof only needs its classical-limit
consequences. No full exterior-root premise, transverse-matching premise,
intermediate regularity premise or extra continuity conclusion is used.
For the physical background, kappa and C_H are the n/Lambda-only choices
supplied by B0-HYP51. The conclusion uses the source u-slice convention
for the top mixed derivatives and the frozen exterior derivative domain. -/
theorem b0In51_of_full_conv
    (n : ℕ) (hn : 4 ≤ n) (Λ κ C_H : ℝ)
    (hΛ : Λ < 0) (hκ : 0 < κ) (hCH : 1 ≤ C_H) :
    ∃ U Vstar C : ℝ, 0 < U ∧ 0 < Vstar ∧ 1 ≤ C ∧
    ∀ uIn V₀ : ℝ, |uIn| ≤ U → uIn < 0 → 0 < V₀ → V₀ ≤ Vstar →
    ∀ B : ExteriorBackground 3 n Λ κ C_H uIn,
    let k : ℕ := 3
    let w := Elem.b0c n^2+1
    let χ := w/6
    let η₄ := 2*w/3
    (hP53GConv : ∀ F : ExteriorAuxiliaryFamily B V₀,
    (∀ ε₀ : ℝ, 0 < ε₀ → ε₀ < -uIn → ∃ M : ℝ, 0 < M ∧
      ∀ δ ε : ℝ, 0 < δ → δ < ε → ε ≤ ε₀ →
      let K := exteriorAux uIn ε₀ V₀
      ∀ j : ℕ, ∀ p ∈ K,
        (j ≤ k → ‖iteratedFDerivWithin ℝ j (F.lapse ε) K p‖ ≤ M ∧
          ‖iteratedFDerivWithin ℝ j (F.lapse δ) K p-iteratedFDerivWithin ℝ j (F.lapse ε) K p‖ ≤ M*ε^χ) ∧
        (j ≤ k+1 → ‖iteratedFDerivWithin ℝ j (F.radius ε) K p‖ ≤ M ∧
          ‖iteratedFDerivWithin ℝ j (F.radius δ) K p-iteratedFDerivWithin ℝ j (F.radius ε) K p‖ ≤ M*ε^χ) ∧
        (j ≤ k → ‖iteratedFDerivWithin ℝ j (F.scalar ε) K p‖ ≤ M ∧
          ‖iteratedFDerivWithin ℝ j (F.scalar δ) K p-iteratedFDerivWithin ℝ j (F.scalar ε) K p‖ ≤ M*ε^χ) ∧
        (j ≤ k → ‖iteratedFDerivWithin ℝ j (fun q => Real.log (F.lapse ε q)) K p‖ ≤ M ∧
          ‖iteratedFDerivWithin ℝ j (fun q => Real.log (F.lapse δ q)) K p-
            iteratedFDerivWithin ℝ j (fun q => Real.log (F.lapse ε q)) K p‖ ≤ M*ε^χ)) ∧
    (∃ ΩE rE φE : ℝ × ℝ → ℝ,
      IsDoubleNullSolution k Λ (exterior uIn V₀) ΩE rE φE ∧
      localCkLimit k uIn V₀ F.lapse ΩE ∧
      localCkLimit (k+1) uIn V₀ F.radius rE ∧
      localCkLimit k uIn V₀ F.scalar φE ∧
      localCkLimit k uIn V₀ (fun ε p => Real.log (F.lapse ε p)) (fun p => Real.log (ΩE p)) ∧
      (∀ p ∈ exterior uIn V₀, |p.1|/4 ≤ rE p) ∧
      (∀ u ∈ Ico uIn 0,
        ΩE (u,0) = B.lapse (u,0) ∧ rE (u,0) = B.radius (u,0) ∧ φE (u,0) = B.scalar (u,0) ∧
        (∀ j ≤ k, ((partialV (exterior uIn V₀))^[j] φE) (u,0) = ((partialV B.domain)^[j] B.scalar) (u,0)) ∧
        (∀ j ≤ k, ((partialV (exterior uIn V₀))^[j] (fun p => Real.log (ΩE p))) (u,0) =
          ((partialV B.domain)^[j] (fun p => Real.log (B.lapse p))) (u,0)) ∧
        (∀ i ≤ k+1, ((partialV (exterior uIn V₀))^[i] rE) (u,0) = ((partialV B.domain)^[i] B.radius) (u,0)))) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ δ ε : ℝ, 0 < δ → δ < ε → ε < -uIn →
      let D := exteriorAux uIn ε V₀
      let Φ := fun p => F.scalar δ p-F.scalar ε p
      let L := fun p => Real.log (F.lapse δ p)-Real.log (F.lapse ε p)
      let R := fun p => F.radius δ p-F.radius ε p
      ∀ p ∈ D,
        (∀ j m : ℕ, j ≤ k → m ≤ k+1 →
          |((partialV D)^[j] Φ) p|+|((partialV D)^[j] L) p|+
            |((partialV D)^[m] R) p| ≤ C*ε^χ) ∧
        (∀ j : ℕ, j+1 ≤ k →
          |Cm232.mixedV (Icc uIn (-ε)) D j Φ p| ≤ C*ε^χ*|p.1|^(η₄-1)))) →
    ∃ Ω2 r φ : ℝ × ℝ → ℝ,
    let D := exterior uIn V₀
    let I := Ico uIn 0
    IsDoubleNullSolution 3 Λ D Ω2 r φ ∧
    (∀ u ∈ Ico uIn 0, Ω2 (u,0) = B.lapse (u,0) ∧
      r (u,0) = B.radius (u,0) ∧ φ (u,0) = B.scalar (u,0)) ∧
    (∀ p ∈ D,
      (C⁻¹*|Real.log (-p.1)| ≤ |φ p| ∧ |φ p| ≤ C*|Real.log (-p.1)|) ∧
      (C⁻¹*|p.1|⁻¹ ≤ |partialU D φ p| ∧ |partialU D φ p| ≤ C*|p.1|⁻¹) ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ k → |((partialV D)^[j] φ) p| ≤ C*|p.1|^((j:ℝ)*w)) ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ k → |Cm232.mixedV I D j φ p| ≤ C*|p.1|^((j:ℝ)*w-1)) ∧
      |r p+p.1/2| ≤ C*|p.1|^(w+1) ∧
      |partialU D r p+1/2| ≤ C*|p.1|^w ∧
      |partialV D r p-(κ/2)*|p.1|^(w+1)| ≤ C*|p.1|^(w+1)*|p.1|^(2-Elem.b0alpha n) ∧
      (∀ i : ℕ, i ≤ k+1 → |((partialV D)^[i] r) p| ≤ C*|p.1|^((i:ℝ)*w+1)) ∧
      (∀ i : ℕ, i ≤ k+1 → |Cm232.mixedV I D i r p| ≤ C*|p.1|^((i:ℝ)*w)) ∧
      (C⁻¹*|p.1|^(w-1) ≤ Ω2 p ∧ Ω2 p ≤ C*|p.1|^(w-1)) ∧
      |partialU D Ω2 p| ≤ C*|p.1|^(w-2) ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ k → |((partialV D)^[j] (fun q => Real.log (Ω2 q))) p| ≤ C*|p.1|^((j:ℝ)*w)) ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ k → |Cm232.mixedV I D j (fun q => Real.log (Ω2 q)) p| ≤ C*|p.1|^((j:ℝ)*w-1))) := by
  obtain ⟨U_A,V_A,hUA,hVA,hfamily⟩ := exteriorAuxiliaryFamily_exists
    n 3 hn (by norm_num) Λ κ C_H hΛ hκ hCH
  obtain ⟨U_E,V_E,C,hUE,hVE,hC,hrows⟩ := p51e3_of_full_convergence
    n 3 hn (by norm_num) Λ κ C_H hΛ hκ hCH
  refine ⟨min U_A U_E,min V_A V_E,C,lt_min hUA hUE,lt_min hVA hVE,hC,?_⟩
  intro uIn V₀ huIn hu hV₀ hV B
  dsimp only
  intro hConv
  obtain ⟨F⟩ := hfamily uIn V₀ (huIn.trans (min_le_left _ _)) hu
    hV₀ (hV.trans (min_le_left _ _)) B
  obtain ⟨Ω2,r,φ,hlimit⟩ :=
    ExtOwnerC.mainPropositionExteriorRegion_convergenceAndLimitSolution_of_inputs
      3 Λ uIn V₀ ((Elem.b0c n^2+1)/6) (2*(Elem.b0c n^2+1)/3)
      B.domain B.lapse B.radius B.scalar F.lapse F.radius F.scalar (hConv F)
  exact ⟨Ω2,r,φ,hlimit.1,hlimit.2.2.2.2.2.2,
    (hrows uIn V₀ (huIn.trans (min_le_right _ _)) hu hV₀
      (hV.trans (min_le_right _ _)) B F Ω2 r φ hlimit).1⟩

end CriticalCollapse.B0ChainARecovery.Prio5
