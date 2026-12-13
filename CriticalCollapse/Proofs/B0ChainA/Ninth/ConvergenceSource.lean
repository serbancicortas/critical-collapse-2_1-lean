module

public import CriticalCollapse.Proofs.B0ChainA.Ninth.CompleteConv
public import CriticalCollapse.Proofs.B0ChainA.Recovery.B0ChainA.PhysicalExterior

@[expose] public section
namespace CriticalCollapse.B0ChainANinth
open CriticalCollapse.B0ChainA
open Set Filter Topology B0 Elem P51x289

/-- Graph predecessor P53G-CONV (P52-GAPS L.245-273): instantiate the
COMPLETE classical convergence theorem at k=3, the source kappa, and the
same parameter-only exponents used by all physical B0 consumers. Its four
clauses are stated directly, including all Frechet bounds and all jets.
The coefficient C_H is fixed before the cutoffs and every source family. -/
theorem b0_convergence_source (n : ℕ) (hn : 4 ≤ n) (Λ C_H : ℝ)
    (hΛ : Λ < 0) (hCH : 1 ≤ C_H) :
    let κ := kappaLN n (b0c n) Λ
    let k : ℕ := 3
    let w := b0c n^2+1
    let χ := w/6
    let η₄ := 2*w/3
    ∃ U > 0, ∃ Vstar > 0,
    ∀ uIn V₀ : ℝ, |uIn| ≤ U → uIn < 0 → 0 < V₀ → V₀ ≤ Vstar →
 ∀ B : ExteriorBackground 3 n Λ κ C_H uIn,
      ∀ F : ExteriorAuxiliaryFamily B V₀,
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
          |Cm232.mixedV (Icc uIn (-ε)) D j Φ p| ≤ C*ε^χ*|p.1|^(η₄-1))) := by
  intro κ k w χ η₄
  have hw : 0 < w := by dsimp [w]; positivity
  have hκ : 0 < κ := by
    have hn0 : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hL : 0 < |Λ| := abs_pos.mpr hΛ.ne
    dsimp [κ,kappaLN]
    positivity
  obtain ⟨U,Vstar,hU,_,hVstar,_,HC⟩ := B0ChainANinth.p53gConv_complete n k hn (by norm_num [k])
    Λ κ C_H χ (w/3) (w/2) (w/6) η₄ hΛ hκ hCH
    (by dsimp [χ]; linarith) (by linarith) (by linarith) (by linarith)
    (by dsimp [η₄]; linarith) (by dsimp [η₄,χ]; linarith)
  refine ⟨U,hU,Vstar,hVstar,?_⟩
  intro uIn V₀ hu huIn hV₀ hV
  exact HC uIn V₀ huIn hu hV₀ hV

end CriticalCollapse.B0ChainANinth
