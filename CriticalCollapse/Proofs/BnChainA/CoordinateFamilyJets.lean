module

public import CriticalCollapse.Proofs.BnChainA.CoordinatePolygon
public import CriticalCollapse.Proofs.Prio9.NullJets

@[expose] public section
namespace CriticalCollapse.BnChainA
open Set Filter Topology

/-- Graph node BNC-01, uniform compact-family Ck bounds
. Joint regularity bounds all slice jets
before the parameter or any smaller closed interval is selected. -/
theorem bnc01_uniform_slice_jets {D : Set (ℝ × ℝ)} {J : Set ℝ}
    {A B : ℝ} (hAB : A < B) (hD : UniqueDiffOn ℝ D)
    (hK : IsCompact (J ×ˢ Icc A B)) (hm : J ×ˢ Icc A B ⊆ D)
    {m : ℕ} {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ m f D) :
    ∃ C > 0, ∀ ε ∈ J, ∀ j : ℕ, j ≤ m → ∀ x ∈ Icc A B,
      |iteratedDerivWithin j (fun v => f (ε,v)) (Icc A B) x| ≤ C := by
  have hone (j : ℕ) (hj : j ≤ m) : ∃ C > 0, ∀ ε ∈ J, ∀ x ∈ Icc A B,
      |iteratedDerivWithin j (fun v => f (ε,v)) (Icc A B) x| ≤ C := by
    have hc : ContinuousOn ((partialV D)^[j] f) D :=
      (Calc.contDiffOn_iterate_partialV hD j 0
        (hf.of_le (by exact_mod_cast (show 0+j ≤ m by omega)))).continuousOn
    obtain ⟨C,hC⟩ := hK.exists_bound_of_continuousOn (hc.mono hm)
    refine ⟨max 1 C,lt_of_lt_of_le zero_lt_one (le_max_left _ _),?_⟩
    intro ε hε x hx
    rw [Prio9.bn06_null_line_jets hD (uniqueDiffOn_Icc hAB) ε
      (fun v hv => hm ⟨hε,hv⟩) j (hf.of_le (by exact_mod_cast hj)) x hx]
    exact (show |((partialV D)^[j] f) (ε,x)| ≤ C by
      simpa only [Real.norm_eq_abs] using hC (ε,x) ⟨hε,hx⟩).trans (le_max_right _ _)
  have key : ∀ k : ℕ, k ≤ m → ∃ C > 0, ∀ ε ∈ J, ∀ j : ℕ,
      j ≤ k → ∀ x ∈ Icc A B,
      |iteratedDerivWithin j (fun v => f (ε,v)) (Icc A B) x| ≤ C := by
    intro k
    induction k with
    | zero =>
      intro hk
      obtain ⟨C,hC,hbound⟩ := hone 0 hk
      refine ⟨C,hC,?_⟩
      intro ε hε j hj x hx
      have he : j=0 := by omega
      simpa only [he] using hbound ε hε x hx
    | succ k ih =>
      intro hk
      obtain ⟨C,hC,hbound⟩ := ih (by omega)
      obtain ⟨B,hB,hBb⟩ := hone (k+1) hk
      refine ⟨max C B,hC.trans_le (le_max_left _ _),?_⟩
      intro ε hε j hj x hx
      by_cases hle : j ≤ k
      · exact (hbound ε hε j hle x hx).trans (le_max_left _ _)
      · have he : j=k+1 := by omega
        subst j
        exact (hBb ε hε x hx).trans (le_max_right _ _)
  exact key m le_rfl

/-- Graph node BNC-01, restriction of compact chart bounds
. A smooth ambient chart has the same jets
within every nondegenerate closed subinterval, including its endpoints. -/
theorem bnc01_interval_jets_restrict {A B a b : ℝ} (hAB : A < B) (hab : a < b)
    (hsub : Icc a b ⊆ Icc A B) {m j : ℕ} (hj : j ≤ m)
    {f : ℝ → ℝ} (hf : ∀ x ∈ Icc A B, ContDiffAt ℝ m f x) :
    ∀ x ∈ Icc a b, iteratedDerivWithin j f (Icc a b) x =
      iteratedDerivWithin j f (Icc A B) x := by
  intro x hx
  have hc : ContDiffAt ℝ j f x := (hf x (hsub hx)).of_le (by exact_mod_cast hj)
  rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hab) hc hx,
    iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hAB) hc (hsub hx)]

/-- Graph node BNC-01, composition of the actual two one-dimensional
chart changes. All inverse identities and
closed-domain regularity are preserved. -/
theorem bnc01_diffeomorphism_comp {m : ℕ} {f fi g gi : ℝ → ℝ} {I J K : Set ℝ}
    (hf : DoubleNull.IsIncrDiffeoOn m f fi I J)
    (hg : DoubleNull.IsIncrDiffeoOn m g gi J K) :
    DoubleNull.IsIncrDiffeoOn m (g ∘ f) (fi ∘ gi) I K := by
  exact {
    ordConnected := hf.ordConnected
    ordConnected' := hg.ordConnected'
    nontrivial := hf.nontrivial
    mapsTo := hg.mapsTo.comp hf.mapsTo
    mapsTo_inv := hf.mapsTo_inv.comp hg.mapsTo_inv
    leftInvOn := fun x hx => by
      change fi (gi (g (f x)))=x
      rw [hg.leftInvOn (hf.mapsTo hx),hf.leftInvOn hx]
    rightInvOn := fun y hy => by
      change g (f (fi (gi y)))=y
      rw [hf.rightInvOn (hg.mapsTo_inv hy),hg.rightInvOn hy]
    contDiffOn := hg.contDiffOn.comp hf.contDiffOn hf.mapsTo
    contDiffOn_inv := hf.contDiffOn_inv.comp hg.contDiffOn_inv hg.mapsTo_inv
    strictMonoOn := fun x hx y hy hxy => hg.strictMonoOn
      (hf.mapsTo hx) (hf.mapsTo hy) (hf.strictMonoOn hx hy hxy) }

end CriticalCollapse.BnChainA
