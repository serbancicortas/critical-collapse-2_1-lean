module

public import CriticalCollapse.Proofs.GtCore148.HigherOne
public import CriticalCollapse.Proofs.GtCore148.HigherWords

@[expose] public section
namespace CriticalCollapse.Gt22Fp166
open Set GtCore148 GtMisc GGGou2

/-- Graph node GT-22#higher-order-induction (GENERAL-THEORY L.722–723,
L.738–741): all derivative words through a finite classical order have a
common positive bound on the two compact data edges. Transversal words
are included, with derivatives within the original development domain. -/
theorem gt22_edgeWords_bound {D S : Set (ℝ × ℝ)} {u₁ u₂ v₁ v₂ : ℝ}
    (H : RectanglePast D S u₁ u₂ v₁ v₂) (hD : UniqueDiffOn ℝ D)
    (n : ℕ) {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ n f D) :
    ∃ A > 0, ∀ w : List Bool, w.length ≤ n →
      ∀ p ∈ dataEdges u₁ u₂ v₁ v₂, |wordPartial D w f p| ≤ A := by
  induction n generalizing f with
  | zero =>
    obtain ⟨A,hA,hb⟩ := gt22_edgeBound H hf.continuousOn
    refine ⟨A,hA,?_⟩
    intro w hw p hp
    have he : w=[] := List.length_eq_zero_iff.mp (by omega)
    subst w
    exact hb p hp
  | succ n ih =>
    obtain ⟨A₀,hA₀,b₀⟩ := gt22_edgeBound H hf.continuousOn
    obtain ⟨Au,hAu,bu⟩ := ih (Calc.contDiffOn_partialU hD hf)
    obtain ⟨Av,hAv,bv⟩ := ih (Calc.contDiffOn_partialV hD hf)
    refine ⟨A₀+Au+Av,by positivity,?_⟩
    intro w hw p hp
    induction w using List.reverseRecOn with
    | nil => exact (b₀ p hp).trans (by linarith)
    | append_singleton w d _ =>
      have hw' : w.length ≤ n := by simpa using hw
      rw [gt22_word_append]
      cases d
      · exact (bv w hw' p hp).trans (by linarith)
      · exact (bu w hw' p hp).trans (by linarith)

end CriticalCollapse.Gt22Fp166
