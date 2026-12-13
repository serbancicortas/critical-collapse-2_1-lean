module

public import CriticalCollapse.Proofs.BnChainB.IntegralJets
public import CriticalCollapse.Model.IsDoubleNullSolution

@[expose] public section
namespace CriticalCollapse.BnChainB
open Set

/-- Graph node BNCD-TU, prescribed outgoing data on moving closed
segments (BNCD-CLOSE §3.6, Data). Joint continuity of the prescribed
jets gives one bound before epsilon and the derivative order. Equality
of the three data traces identifies every jet of the actual solution,
including the one-sided endpoint jets. No solution-jet bound is assumed. -/
theorem bncdTU_compact_cone_data {E : Set ℝ} {Λ : ℝ}
    {u l X : ℝ → ℝ} {D : ℝ → Set (ℝ × ℝ)}
    {Ω r φ : ℝ → ℝ × ℝ → ℝ} {rd φd ωd : ℝ → ℝ → ℝ}
    (hE : IsCompact E) (hwidth : ∀ ε ∈ E, l ε < X ε)
    (hsol : ∀ ε ∈ E, IsDoubleNullSolution 3 Λ (D ε) (Ω ε) (r ε) (φ ε))
    (hcone : ∀ ε ∈ E, ∀ ξ ∈ Icc (l ε) (X ε), (u ε,ξ) ∈ D ε)
    (hdata : ∀ ε ∈ E, ∀ ξ ∈ Icc (l ε) (X ε),
      r ε (u ε,ξ) = rd ε ξ ∧ φ ε (u ε,ξ) = φd ε ξ ∧
      Real.log (Ω ε (u ε,ξ)) = ωd ε ξ)
    (hjets : ∀ j : ℕ, j ≤ 3 →
      ContinuousOn (fun p : ℝ × ℝ =>
        |iteratedDerivWithin j (rd p.1) (Icc (l p.1) (X p.1))
          ((1-p.2)*l p.1+p.2*X p.1)|+
        |iteratedDerivWithin j (φd p.1) (Icc (l p.1) (X p.1))
          ((1-p.2)*l p.1+p.2*X p.1)|+
        |iteratedDerivWithin j (ωd p.1) (Icc (l p.1) (X p.1))
          ((1-p.2)*l p.1+p.2*X p.1)|) (E ×ˢ Icc (0 : ℝ) 1)) :
    ∃ C > 0, ∀ ε ∈ E, ∀ ξ ∈ Icc (l ε) (X ε), ∀ j : ℕ, j ≤ 3 →
      |((partialV (D ε))^[j] (r ε)) (u ε,ξ)|+
      |((partialV (D ε))^[j] (φ ε)) (u ε,ξ)|+
      |((partialV (D ε))^[j] (fun q => Real.log (Ω ε q))) (u ε,ξ)| ≤ C := by
  let F : (ℝ × ℝ) → Fin 4 → ℝ := fun p j =>
    |iteratedDerivWithin (j : ℕ) (rd p.1) (Icc (l p.1) (X p.1))
      ((1-p.2)*l p.1+p.2*X p.1)|+
    |iteratedDerivWithin (j : ℕ) (φd p.1) (Icc (l p.1) (X p.1))
      ((1-p.2)*l p.1+p.2*X p.1)|+
    |iteratedDerivWithin (j : ℕ) (ωd p.1) (Icc (l p.1) (X p.1))
      ((1-p.2)*l p.1+p.2*X p.1)|
  have hF : ContinuousOn (fun p => ∑ j : Fin 4, F p j) (E ×ˢ Icc (0 : ℝ) 1) :=
    continuousOn_finsetSum _ (fun j _ => hjets j (by omega))
  obtain ⟨B,hB⟩ := (hE.prod isCompact_Icc).bddAbove_image hF
  refine ⟨max 1 B,zero_lt_one.trans_le (le_max_left _ _),?_⟩
  intro ε hε ξ hξ j hj
  let t := (ξ-l ε)/(X ε-l ε)
  have hden : 0 < X ε-l ε := sub_pos.mpr (hwidth ε hε)
  have ht : t ∈ Icc (0 : ℝ) 1 := by
    exact ⟨div_nonneg (sub_nonneg.mpr hξ.1) hden.le,
      (div_le_one hden).mpr (by linarith [hξ.2])⟩
  have he : (1-t)*l ε+t*X ε = ξ := by
    dsimp [t]
    field_simp
    ring
  have hsum := hB (mem_image_of_mem (fun p => ∑ j : Fin 4, F p j)
    (show (ε,t) ∈ E ×ˢ Icc (0 : ℝ) 1 from ⟨hε,ht⟩))
  have hsingle : F (ε,t) ⟨j,by omega⟩ ≤ ∑ k : Fin 4, F (ε,t) k :=
    Finset.single_le_sum (fun _ _ => by dsimp [F]; positivity) (Finset.mem_univ _)
  have hbound := hsingle.trans (hsum.trans (le_max_right 1 B))
  dsimp [F] at hbound
  rw [he] at hbound
  have hI := uniqueDiffOn_Icc (hwidth ε hε)
  have hs := hsol ε hε
  have hω : ContDiffOn ℝ 3 (fun q => Real.log (Ω ε q)) (D ε) :=
    hs.2.2.1.log (fun p hp => (hs.2.2.2.2.2.1 p hp).ne')
  have identify {f : ℝ × ℝ → ℝ} {fd : ℝ → ℝ}
      (hf : ContDiffOn ℝ 3 f (D ε))
      (heq : ∀ ξ ∈ Icc (l ε) (X ε), f (u ε,ξ) = fd ξ) :
      ((partialV (D ε))^[j] f) (u ε,ξ) =
        iteratedDerivWithin j fd (Icc (l ε) (X ε)) ξ := by
    rw [← bncdTU_slice_jet hs.2.1 hI (u ε) (hcone ε hε) j
      (hf.of_le (by exact_mod_cast hj)) ξ hξ]
    exact iteratedDerivWithin_congr (fun y hy => heq y hy) hξ
  rw [identify (hs.2.2.2.1.of_le (by norm_num)) (fun y hy => (hdata ε hε y hy).1),
    identify hs.2.2.2.2.1 (fun y hy => (hdata ε hε y hy).2.1),
    identify hω (fun y hy => (hdata ε hε y hy).2.2)]
  exact hbound

/-- Graph node BNCD-TU, literal logarithmic outgoing datum
(BNCD-CLOSE §3.6, Data; BNC-02(iii)). The real powers are positive;
the logarithmic trace is derived from the prescribed lapse trace. -/
theorem bncdTU_prescribed_log {ε γ p : ℝ} (hγ : 0 < γ) (hp : 0 < p) :
    Real.log ((2 : ℝ)^(ε*(2-ε))*γ^((1-ε)^2)*p) =
      ε*(2-ε)*Real.log 2+(1-ε)^2*Real.log γ+Real.log p := by
  rw [Real.log_mul (mul_pos (Real.rpow_pos_of_pos (by norm_num) _)
    (Real.rpow_pos_of_pos hγ _)).ne' hp.ne',
    Real.log_mul (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _).ne'
      (Real.rpow_pos_of_pos hγ _).ne',Real.log_rpow (by norm_num : (0 : ℝ) < 2),
    Real.log_rpow hγ]

/-- Graph node BNCD-TU, identification of all outgoing solution jets
from the prescribed data (BNCD-CLOSE §3.6, Data). A bound of the
prescribed profiles supplies the characteristic input. -/
theorem bncdTU_cone_jets_of_bound {E : Set ℝ} {Λ : ℝ}
    {u l X : ℝ → ℝ} {D : ℝ → Set (ℝ × ℝ)}
    {Ω r φ : ℝ → ℝ × ℝ → ℝ} {rd φd ωd : ℝ → ℝ → ℝ}
    (hwidth : ∀ ε ∈ E, l ε < X ε)
    (hsol : ∀ ε ∈ E, IsDoubleNullSolution 3 Λ (D ε) (Ω ε) (r ε) (φ ε))
    (hcone : ∀ ε ∈ E, ∀ ξ ∈ Icc (l ε) (X ε), (u ε,ξ) ∈ D ε)
    (hdata : ∀ ε ∈ E, ∀ ξ ∈ Icc (l ε) (X ε),
      r ε (u ε,ξ) = rd ε ξ ∧ φ ε (u ε,ξ) = φd ε ξ ∧
      Real.log (Ω ε (u ε,ξ)) = ωd ε ξ)
    (hbound : ∃ C > 0, ∀ ε ∈ E, ∀ j : ℕ, j ≤ 3 → ∀ ξ ∈ Icc (l ε) (X ε),
      |iteratedDerivWithin j (rd ε) (Icc (l ε) (X ε)) ξ|+
      |iteratedDerivWithin j (φd ε) (Icc (l ε) (X ε)) ξ|+
      |iteratedDerivWithin j (ωd ε) (Icc (l ε) (X ε)) ξ| ≤ C) :
    ∃ C > 0, ∀ ε ∈ E, ∀ ξ ∈ Icc (l ε) (X ε), ∀ j : ℕ, j ≤ 3 →
      |((partialV (D ε))^[j] (r ε)) (u ε,ξ)|+
      |((partialV (D ε))^[j] (φ ε)) (u ε,ξ)|+
      |((partialV (D ε))^[j] (fun q => Real.log (Ω ε q))) (u ε,ξ)| ≤ C := by
  obtain ⟨C,hC,hB⟩ := hbound
  refine ⟨C,hC,?_⟩
  intro ε hε ξ hξ j hj
  have hI := uniqueDiffOn_Icc (hwidth ε hε)
  have hs := hsol ε hε
  have identify {f : ℝ × ℝ → ℝ} {fd : ℝ → ℝ}
      (hf : ContDiffOn ℝ 3 f (D ε))
      (heq : ∀ y ∈ Icc (l ε) (X ε), f (u ε,y) = fd y) :
      ((partialV (D ε))^[j] f) (u ε,ξ) =
        iteratedDerivWithin j fd (Icc (l ε) (X ε)) ξ := by
    rw [← bncdTU_slice_jet hs.2.1 hI (u ε) (hcone ε hε) j
      (hf.of_le (by exact_mod_cast hj)) ξ hξ]
    exact iteratedDerivWithin_congr (fun y hy => heq y hy) hξ
  have hω : ContDiffOn ℝ 3 (fun q => Real.log (Ω ε q)) (D ε) :=
    hs.2.2.1.log (fun p hp => (hs.2.2.2.2.2.1 p hp).ne')
  rw [identify (hs.2.2.2.1.of_le (by norm_num)) (fun y hy => (hdata ε hε y hy).1),
    identify hs.2.2.2.2.1 (fun y hy => (hdata ε hε y hy).2.1),
    identify hω (fun y hy => (hdata ε hε y hy).2.2)]
  exact hB ε hε j hj ξ hξ

end CriticalCollapse.BnChainB
