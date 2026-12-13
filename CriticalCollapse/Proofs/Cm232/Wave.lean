module

public import CriticalCollapse.Proofs.Cm232.Commutation

@[expose] public section
namespace CriticalCollapse.Cm232
open Set

/-- Source main-2026-12-04.tex L2191–2193: the forcing for the difference
of the delta and epsilon auxiliary scalar fields, with delta coefficients
on the left side of the equation. -/
noncomputable def differenceForcing (D : Set (ℝ × ℝ))
    (rδ rε φε : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  partialV D φε p * (partialU D rε p / rε p - partialU D rδ p / rδ p) +
    partialU D φε p * (partialV D rε p / rε p - partialV D rδ p / rδ p)

/-- Graph nodes P:renormalized-phi-lemma#commuted-equation-identity and
P:main-proposition-exterior-region#difference-system (L2019, L2185):
the logarithmic wave coefficients equal the source ratios. -/
theorem log_coefficients {D : Set (ℝ × ℝ)} (hD : UniqueDiffOn ℝ D)
    {r : ℝ × ℝ → ℝ} (hr : DifferentiableOn ℝ r D)
    (hrpos : ∀ p ∈ D, 0 < r p) {p : ℝ × ℝ} (hp : p ∈ D) :
    partialU D (fun q => Real.log (r q)) p = partialU D r p / r p ∧
    partialV D (fun q => Real.log (r q)) p = partialV D r p / r p := by
  rw [GT03.partialU_log (hD p hp) (hr p hp) (hrpos p hp).ne',
    GT03.partialV_log (hD p hp) (hr p hp) (hrpos p hp).ne']
  constructor <;> ring

/-- Graph node P:renormalized-phi-lemma#commuted-equation-identity
(L2019–2022): the normalized undifferentiated scalar equation. -/
theorem scalar_normalized {k : ℕ} {Λ : ℝ} {D : Set (ℝ × ℝ)}
    {Ω r φ : ℝ × ℝ → ℝ} (hs : IsDoubleNullSolution k Λ D Ω r φ)
    (hr : ∀ p ∈ D, 0 < r p) {p : ℝ × ℝ} (hp : p ∈ D) :
    2 * Ode4.bn08PhiSource D r φ p +
      partialU D (fun q => Real.log (r q)) p * partialV D φ p +
      partialV D (fun q => Real.log (r q)) p * partialU D φ p = 0 := by
  obtain ⟨hU,hV⟩ := log_coefficients hs.2.1
    (hs.2.2.2.1.differentiableOn (by exact_mod_cast (show k+1 ≠ 0 by omega))) hr hp
  rw [hU,hV]
  unfold Ode4.bn08PhiSource
  field_simp
  ring

/-- Graph node P:renormalized-phi-lemma#commuted-equation-identity
(L2019–2022): the actual all-order auxiliary scalar wave equation, including
the highest PDE-supplied mixed derivative, before Taylor subtraction. -/
theorem scalar_commuted {I J : Set ℝ}
    (hI : I.OrdConnected) (hJ : J.OrdConnected)
    (hIn : I.Nontrivial) (hJn : J.Nontrivial) {k i : ℕ} {Λ : ℝ}
    {Ω r φ : ℝ × ℝ → ℝ}
    (hs : IsDoubleNullSolution k Λ (I ×ˢ J) Ω r φ)
    (hr : ∀ p ∈ I ×ˢ J, 0 < r p) (hi : i+1 ≤ k)
    {p : ℝ × ℝ} (hp : p ∈ I ×ˢ J) :
    2 * mixedV I (I ×ˢ J) (i+1) φ p +
      partialU (I ×ˢ J) r p / r p * ((partialV (I ×ˢ J))^[i+1] φ) p +
      partialV (I ×ˢ J) r p / r p * mixedV I (I ×ˢ J) i φ p =
      -waveCommutator I (I ×ˢ J) r φ i p := by
  let D := I ×ˢ J
  have hsrc := Bnc04b.auxiliarySources hs hr
  have hφ : ContDiffOn ℝ (i+1 : ℕ) φ D := hs.2.2.2.2.1.of_le (by exact_mod_cast hi)
  have hF : ContDiffOn ℝ i (Ode4.bn08PhiSource D r φ) D :=
    hsrc.1.of_le (by exact_mod_cast (show i ≤ k-1 by omega))
  have hbase : ∀ q ∈ D, HasDerivWithinAt (fun u => partialV D φ (u,q.2))
      (Ode4.bn08PhiSource D r φ q) I q.1 := by
    intro q hq
    have hh := Calc.hasDerivWithinAt_slice_partialU hq.2
      ((Calc.contDiffOn_partialV hs.2.1
        (hs.2.2.2.2.1.of_le (by exact_mod_cast hs.1))).differentiableOn one_ne_zero q hq)
    rw [hsrc.2.2.2.1 hq] at hh
    exact hh
  have he := commute_wave hI hJ hIn hJn hs.2.1
    (hs.2.2.2.1.of_le (by exact_mod_cast (show i+2 ≤ k+1 by omega))) hr
    hφ hF hbase (fun q hq => scalar_normalized hs hr hq) hp
  have hz : ∀ n : ℕ, ((partialV D)^[n] (fun _ : ℝ × ℝ => (0 : ℝ))) = fun _ => 0 := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih]
      funext q
      simp [partialV]
  rw [hz i] at he
  obtain ⟨hU,hV⟩ := log_coefficients hs.2.1
    (hs.2.2.2.1.differentiableOn (by exact_mod_cast (show k+1 ≠ 0 by omega))) hr hp
  rw [hU,hV] at he
  simpa only [Pi.zero_apply, zero_sub] using he

/-- Graph node P:main-proposition-exterior-region#difference-system
(L2185–2193): the commuted equation for the difference of two genuine
solutions. No differentiated equation is assumed. -/
theorem difference_commuted {I J : Set ℝ}
    (hI : I.OrdConnected) (hJ : J.OrdConnected)
    (hIn : I.Nontrivial) (hJn : J.Nontrivial) {k i : ℕ} {Λ : ℝ}
    {Ωδ rδ φδ Ωε rε φε : ℝ × ℝ → ℝ}
    (hδ : IsDoubleNullSolution k Λ (I ×ˢ J) Ωδ rδ φδ)
    (hε : IsDoubleNullSolution k Λ (I ×ˢ J) Ωε rε φε)
    (hrδ : ∀ p ∈ I ×ˢ J, 0 < rδ p) (hrε : ∀ p ∈ I ×ˢ J, 0 < rε p)
    (hi : i+1 ≤ k) {p : ℝ × ℝ} (hp : p ∈ I ×ˢ J) :
    let Φ := fun q => φδ q - φε q
    2 * mixedV I (I ×ˢ J) (i+1) Φ p +
      partialU (I ×ˢ J) rδ p / rδ p * ((partialV (I ×ˢ J))^[i+1] Φ) p +
      partialV (I ×ˢ J) rδ p / rδ p * mixedV I (I ×ˢ J) i Φ p =
      ((partialV (I ×ˢ J))^[i] (differenceForcing (I ×ˢ J) rδ rε φε)) p -
        waveCommutator I (I ×ˢ J) rδ Φ i p := by
  let D := I ×ˢ J
  let Hδ := Ode4.bn08PhiSource D rδ φδ
  let Hε := Ode4.bn08PhiSource D rε φε
  have sδ := Bnc04b.auxiliarySources hδ hrδ
  have sε := Bnc04b.auxiliarySources hε hrε
  have fδ : ContDiffOn ℝ (i+1 : ℕ) φδ D := hδ.2.2.2.2.1.of_le (by exact_mod_cast hi)
  have fε : ContDiffOn ℝ (i+1 : ℕ) φε D := hε.2.2.2.2.1.of_le (by exact_mod_cast hi)
  have hhδ : ContDiffOn ℝ i Hδ D := sδ.1.of_le (by exact_mod_cast (show i ≤ k-1 by omega))
  have hhε : ContDiffOn ℝ i Hε D := sε.1.of_le (by exact_mod_cast (show i ≤ k-1 by omega))
  have base {Ω r φ : ℝ × ℝ → ℝ} (hs : IsDoubleNullSolution k Λ D Ω r φ)
      (hr : ∀ q ∈ D, 0 < r q) : ∀ q ∈ D, HasDerivWithinAt
        (fun u => partialV D φ (u,q.2)) (Ode4.bn08PhiSource D r φ q) I q.1 := by
    intro q hq
    have hh := Calc.hasDerivWithinAt_slice_partialU hq.2
      ((Calc.contDiffOn_partialV hs.2.1
        (hs.2.2.2.2.1.of_le (by exact_mod_cast hs.1))).differentiableOn one_ne_zero q hq)
    rw [(Bnc04b.auxiliarySources hs hr).2.2.2.1 hq] at hh
    exact hh
  have hb : ∀ q ∈ D, HasDerivWithinAt
      (fun u => partialV D (fun x => φδ x - φε x) (u,q.2)) (Hδ q-Hε q) I q.1 := by
    intro q hq
    apply ((base hδ hrδ q hq).sub (base hε hrε q hq)).congr
    · intro u hu
      exact DoubleNull.partialV_sub (hδ.2.1 (u,q.2) ⟨hu,hq.2⟩)
        (fδ.differentiableOn (by simp) (u,q.2) ⟨hu,hq.2⟩)
        (fε.differentiableOn (by simp) (u,q.2) ⟨hu,hq.2⟩)
    · exact DoubleNull.partialV_sub (hδ.2.1 q hq)
        (fδ.differentiableOn (by simp) q hq) (fε.differentiableOn (by simp) q hq)
  have heq : EqOn (fun q => 2*(Hδ q-Hε q) +
      partialU D (fun x => Real.log (rδ x)) q * partialV D (fun x => φδ x-φε x) q +
      partialV D (fun x => Real.log (rδ x)) q * partialU D (fun x => φδ x-φε x) q)
      (differenceForcing D rδ rε φε) D := by
    intro q hq
    dsimp only
    have eδ := scalar_normalized hδ hrδ hq
    have eε := scalar_normalized hε hrε hq
    obtain ⟨aδ,bδ⟩ := log_coefficients hδ.2.1
      (hδ.2.2.2.1.differentiableOn (by exact_mod_cast (show k+1 ≠ 0 by omega))) hrδ hq
    obtain ⟨aε,bε⟩ := log_coefficients hε.2.1
      (hε.2.2.2.1.differentiableOn (by exact_mod_cast (show k+1 ≠ 0 by omega))) hrε hq
    rw [aδ,bδ] at eδ
    rw [aε,bε] at eε
    rw [aδ,bδ, DoubleNull.partialV_sub (hδ.2.1 q hq)
        (fδ.differentiableOn (by simp) q hq) (fε.differentiableOn (by simp) q hq),
      DoubleNull.partialU_sub (hδ.2.1 q hq)
        (fδ.differentiableOn (by simp) q hq) (fε.differentiableOn (by simp) q hq)]
    unfold differenceForcing
    dsimp only [Hδ,Hε]
    linear_combination eδ - eε
  have he := commute_wave hI hJ hIn hJn hδ.2.1
    (hδ.2.2.2.1.of_le (by exact_mod_cast (show i+2 ≤ k+1 by omega))) hrδ
    (fδ.sub fε) (hhδ.sub hhε) hb heq hp
  obtain ⟨aδ,bδ⟩ := log_coefficients hδ.2.1
    (hδ.2.2.2.1.differentiableOn (by exact_mod_cast (show k+1 ≠ 0 by omega))) hrδ hp
  rw [aδ,bδ] at he
  exact he

end CriticalCollapse.Cm232
