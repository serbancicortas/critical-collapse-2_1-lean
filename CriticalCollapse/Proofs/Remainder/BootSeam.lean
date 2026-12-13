module

public import CriticalCollapse.Proofs.Remainder.SeamTrace
public import CriticalCollapse.Proofs.Gt36.BondiFields
public import CriticalCollapse.Model.IsDoubleNullSolution

@[expose] public section
namespace CriticalCollapse.Remainder
open Set

/-- EXT-BOOT, EXTE-CLOSE §3.2: transfer the incoming Bondi
scalar and radius estimates through the two matching traces.
Lapse values transfer by equality of traces. All derivatives
are computed on their own domains, including at the corner. -/
theorem exterior_boot_incoming_trace {a b W lo loB α η ε CD B0 Λ : ℝ}
    {Ω r φ ΩE rE φE ΩB rB φB ΩM rM φM : ℝ × ℝ → ℝ}
    (hab : a < b) (hW : 0 ≤ W) (hlo : lo ≤ 0) (hloB : loB ≤ 0) :
    let Q := Icc a b ×ˢ Icc 0 W
    let N := Icc a b ×ˢ Icc lo 0
    let NB := Icc a b ×ˢ Icc loB 0
    IsDoubleNullSolution 2 Λ Q Ω r φ → IsDoubleNullSolution 2 Λ Q ΩE rE φE →
    IsDoubleNullSolution 2 Λ NB ΩB rB φB → IsDoubleNullSolution 2 Λ N ΩM rM φM →
    (∀ u ∈ Icc a b, Ω (u,0) = ΩB (u,0) ∧ r (u,0) = rB (u,0) ∧ φ (u,0) = φB (u,0) ∧
      ΩE (u,0) = ΩM (u,0) ∧ rE (u,0) = rM (u,0) ∧ φE (u,0) = φM (u,0)) →
    (∀ u ∈ Icc a b,
      |partialU N φM (u,0)-(1-ε)*partialU NB φB (u,0)| ≤ CD*ε*|u|^(1-α-η) ∧
      |Gt36.bondiGammabar N rM (u,0)-Gt36.bondiGammabar NB rB (u,0)| ≤ CD*ε*|u|^(2-η) ∧
      |Real.log (ΩM (u,0))-Real.log (ΩB (u,0))| ≤ B0*ε*|u|^(-η)) →
    ∀ u ∈ Icc a b,
      |partialU Q φE (u,0)-(1-ε)*partialU Q φ (u,0)| ≤ CD*ε*|u|^(1-α-η) ∧
      |partialU Q rE (u,0)-partialU Q r (u,0)| ≤ CD*ε*|u|^(2-η) ∧
      |Real.log (ΩE (u,0))-Real.log (Ω (u,0))| ≤ B0*ε*|u|^(-η) := by
  intro Q N NB h he hb hm htrace hedge
  have transfer {J : Set ℝ} {f g : ℝ × ℝ → ℝ} (hj : (0:ℝ) ∈ J)
      (hf : ContDiffOn ℝ 1 f Q) (hg : ContDiffOn ℝ 1 g (Icc a b ×ˢ J))
      (hfg : ∀ u ∈ Icc a b, f (u,0) = g (u,0)) :
      ∀ u ∈ Icc a b, partialU Q f (u,0) = partialU (Icc a b ×ˢ J) g (u,0) :=
    seam_incoming_derivative hab (Subset.refl _) (Subset.refl _) ⟨le_rfl,hW⟩ hj hf hg hfg
  have hφB := transfer (J := Icc loB 0) ⟨hloB,le_rfl⟩
    (h.2.2.2.2.1.of_le (by norm_num)) (hb.2.2.2.2.1.of_le (by norm_num))
    (fun u hu => (htrace u hu).2.2.1)
  have hφM := transfer (J := Icc lo 0) ⟨hlo,le_rfl⟩
    (he.2.2.2.2.1.of_le (by norm_num)) (hm.2.2.2.2.1.of_le (by norm_num))
    (fun u hu => (htrace u hu).2.2.2.2.2)
  have hrB := transfer (J := Icc loB 0) ⟨hloB,le_rfl⟩
    (h.2.2.2.1.of_le (by norm_num)) (hb.2.2.2.1.of_le (by norm_num))
    (fun u hu => (htrace u hu).2.1)
  have hrM := transfer (J := Icc lo 0) ⟨hlo,le_rfl⟩
    (he.2.2.2.1.of_le (by norm_num)) (hm.2.2.2.1.of_le (by norm_num))
    (fun u hu => (htrace u hu).2.2.2.2.1)
  intro u hu
  obtain ⟨hphi,hr,hl⟩ := hedge u hu
  refine ⟨by rwa [hφM u hu,hφB u hu],?_,by
    rwa [(htrace u hu).2.2.2.1,(htrace u hu).1]⟩
  change |-2*partialU N rM (u,0)-(-2*partialU NB rB (u,0))| ≤ _ at hr
  rw [← hrM u hu,← hrB u hu,show ∀ x y : ℝ, -2*x-(-2*y) = -2*(x-y) by intros; ring,
    abs_mul] at hr
  norm_num at hr
  linarith only [hr,abs_nonneg (partialU Q rE (u,0)-partialU Q r (u,0))]

end CriticalCollapse.Remainder
