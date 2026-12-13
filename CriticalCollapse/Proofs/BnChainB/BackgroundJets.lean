module

public import CriticalCollapse.Proofs.BnChainB.Chart
public import CriticalCollapse.Proofs.BnChainB.IntegralJets
public import CriticalCollapse.Model.IsDoubleNullSolution

@[expose] public section
namespace CriticalCollapse.BnChainB
open Set Function

/-- Graph node BNCD-TU, compact background data jets (BNCD-CLOSE
§3.6, Data). A finite list of C3 background profiles has a common
bound for every within-domain outgoing derivative through order three
on a fixed compact subset of the background domain. -/
theorem bncdTU_compact_field_jets {D S : Set (ℝ × ℝ)}
    {F : Fin 4 → ℝ × ℝ → ℝ} (hD : UniqueDiffOn ℝ D)
    (hS : IsCompact S) (hsub : S ⊆ D)
    (hF : ∀ i, ContDiffOn ℝ 3 (F i) D) :
    ∃ M > 0, ∀ i : Fin 4, ∀ j : ℕ, j ≤ 3 → ∀ p ∈ S,
      |((partialV D)^[j] (F i)) p| ≤ M := by
  have hbound (i j : Fin 4) : ∃ M > 0, ∀ p ∈ S,
      |((partialV D)^[j.val] (F i)) p| ≤ M := by
    have hc := (Calc.contDiffOn_iterate_partialV hD j.val 0
      ((hF i).of_le (by exact_mod_cast (show 0+j.val ≤ 3 by omega)))).continuousOn
    obtain ⟨B,hB⟩ := hS.bddAbove_image ((hc.mono hsub).abs)
    refine ⟨max 1 B,zero_lt_one.trans_le (le_max_left _ _),?_⟩
    intro p hp
    exact (hB (mem_image_of_mem _ hp)).trans (le_max_right _ _)
  choose M hM hMB using hbound
  refine ⟨∑ i, ∑ j, M i j,Finset.sum_pos (fun i _ =>
    Finset.sum_pos (fun j _ => hM i j) Finset.univ_nonempty) Finset.univ_nonempty,?_⟩
  intro i j hj p hp
  let k : Fin 4 := ⟨j,by omega⟩
  exact (hMB i k p hp).trans ((Finset.single_le_sum (fun l _ => (hM i l).le)
    (Finset.mem_univ k)).trans (Finset.single_le_sum (fun l _ =>
      Finset.sum_nonneg (fun n _ => (hM l n).le)) (Finset.mem_univ i)))

/-- Graph node BNCD-TU, background and chart suppliers for the
prescribed cone data (BNCD-CLOSE §3.6, Data). The four profiles are
radius, scalar, log gamma and log radial slope. Their C3 regularity
and uniform chart-pulled-back jets follow from C4 radius, C3 lapse/
scalar, positive background slope, a compact background set and the
given C4 chart bounds. No prescribed-data jet continuity or bound is
assumed. Logarithmic Jacobian jets are included through order three. -/
theorem bncdTU_background_profiles {D S : Set (ℝ × ℝ)} {E : Set ℝ}
    {Λ K : ℝ} {Ω r φ : ℝ × ℝ → ℝ}
    {u l X : ℝ → ℝ} {t : ℝ → Set ℝ} {x : ℝ → ℝ → ℝ}
    (hK : 1 ≤ K) (hs : IsDoubleNullSolution 3 Λ D Ω r φ)
    (hS : IsCompact S) (hsub : S ⊆ D)
    (hp : ∀ p ∈ D, 0 < partialV D r p)
    (hwidth : ∀ ε ∈ E, l ε < X ε)
    (ht : ∀ ε ∈ E, UniqueDiffOn ℝ (t ε))
    (hline : ∀ ε ∈ E, ∀ y ∈ t ε, (u ε,y) ∈ S)
    (hx : ∀ ε ∈ E, ContDiffOn ℝ 4 (x ε) (Icc (l ε) (X ε)))
    (hmap : ∀ ε ∈ E, MapsTo (x ε) (Icc (l ε) (X ε)) (t ε))
    (hxB : ∀ ε ∈ E, ∀ j : ℕ, 1 ≤ j → j ≤ 4 → ∀ z ∈ Icc (l ε) (X ε),
      |iteratedDerivWithin j (x ε) (Icc (l ε) (X ε)) z| ≤ K)
    (hlo : ∀ ε ∈ E, ∀ z ∈ Icc (l ε) (X ε),
      K⁻¹ ≤ derivWithin (x ε) (Icc (l ε) (X ε)) z) :
    let F : Fin 4 → ℝ × ℝ → ℝ := ![r,φ,
      (fun p => Real.log (Ω p/partialV D r p)),(fun p => Real.log (partialV D r p))]
    ∃ A > 0, ∀ ε ∈ E,
      (∀ i : Fin 4, ContDiffOn ℝ 3 (fun z => F i (u ε,x ε z)) (Icc (l ε) (X ε))) ∧
      ContDiffOn ℝ 3 (fun z => Real.log (derivWithin (x ε) (Icc (l ε) (X ε)) z))
        (Icc (l ε) (X ε)) ∧
      (∀ j : ℕ, j ≤ 3 → ∀ z ∈ Icc (l ε) (X ε),
        (∀ i : Fin 4, |iteratedDerivWithin j (fun y => F i (u ε,x ε y))
          (Icc (l ε) (X ε)) z| ≤ A) ∧
        |iteratedDerivWithin j
          (fun y => Real.log (derivWithin (x ε) (Icc (l ε) (X ε)) y))
          (Icc (l ε) (X ε)) z| ≤ A) := by
  intro F
  have hD := hs.2.1
  have hp3 : ContDiffOn ℝ 3 (partialV D r) D := Calc.contDiffOn_partialV hD hs.2.2.2.1
  have hF : ∀ i : Fin 4, ContDiffOn ℝ 3 (F i) D := by
    intro i
    fin_cases i
    · exact hs.2.2.2.1.of_le (by norm_num)
    · exact hs.2.2.2.2.1
    · exact (hs.2.2.1.div hp3 (fun p hq => (hp p hq).ne')).log
        (fun p hq => (div_pos (hs.2.2.2.2.2.1 p hq) (hp p hq)).ne')
    · exact hp3.log (fun p hq => (hp p hq).ne')
  obtain ⟨M,hM,hMB⟩ := bncdTU_compact_field_jets hD hS hsub hF
  obtain ⟨B,hB,hJB⟩ := bncdCH_log_jacobian K hK
  let A := 5*M*(K+1)^3+B
  have hA : 0 < A := by dsimp [A]; positivity
  refine ⟨A,hA,?_⟩
  intro ε hε
  have hI := uniqueDiffOn_Icc (hwidth ε hε)
  have hslice (i : Fin 4) : ContDiffOn ℝ 3 (fun y => F i (u ε,y)) (t ε) :=
    (hF i).comp (contDiffOn_const.prodMk contDiffOn_id)
      (fun y hy => hsub (hline ε hε y hy))
  have hsource (i : Fin 4) : ∀ j : ℕ, j ≤ 3 → ∀ y ∈ t ε,
      |iteratedDerivWithin j (fun z => F i (u ε,z)) (t ε) y| ≤ M := by
    intro j hj y hy
    rw [bncdTU_slice_jet hD (ht ε hε) (u ε)
      (fun z hz => hsub (hline ε hε z hz)) j ((hF i).of_le (by exact_mod_cast hj)) y hy]
    exact hMB i j hj (u ε,y) (hline ε hε y hy)
  have hcompose (i : Fin 4) := bncdCH_composition_bound K M (by linarith) hM.le
    hI (ht ε hε) ((hx ε hε).of_le (by norm_num)) (hslice i) (hmap ε hε)
    (fun j hj1 hj3 z hz => hxB ε hε j hj1 (by omega) z hz) (hsource i)
  have hlog := hJB (Icc (l ε) (X ε)) hI (x ε) (hx ε hε) (hxB ε hε) (hlo ε hε)
  refine ⟨fun i => (hcompose i).1,hlog.1,?_⟩
  intro j hj z hz
  have hterm : 0 ≤ 5*M*(K+1)^3 := by positivity
  exact ⟨fun i => ((hcompose i).2 j hj z hz).trans (by dsimp [A]; linarith),
    (hlog.2 j hj z hz).trans (by dsimp [A]; linarith)⟩

end CriticalCollapse.BnChainB
