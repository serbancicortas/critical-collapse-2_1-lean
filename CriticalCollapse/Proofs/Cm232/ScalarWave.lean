module

public import CriticalCollapse.Proofs.Cm232.Wave

@[expose] public section
namespace CriticalCollapse.Cm232.ScalarOnly
open Set

/-- Graph node P:renormalized-phi-lemma#commuted-equation-identity
(main-2026-12-04.tex L2019–2024): the scalar PDE source has C(k-1)
regularity and equals the mixed derivative. Only the scalar wave equation
and the source radius/scalar regularity are used. -/
theorem scalar_source {k : ℕ} (hk : 2 ≤ k) {D : Set (ℝ × ℝ)}
    {r φ : ℝ × ℝ → ℝ} (hD : UniqueDiffOn ℝ D)
    (hR : ContDiffOn ℝ (k+1 : ℕ) r D) (hPhi : ContDiffOn ℝ k φ D)
    (hWave : ∀ p ∈ D, 2*r p*partialU D (partialV D φ) p =
      -(partialU D r p*partialV D φ p) - partialV D r p*partialU D φ p)
    (hr : ∀ p ∈ D, 0 < r p) :
    ContDiffOn ℝ (k-1 : ℕ) (Ode4.bn08PhiSource D r φ) D ∧
      EqOn (partialU D (partialV D φ)) (Ode4.bn08PhiSource D r φ) D := by
  have hφ' : ContDiffOn ℝ (k-1+1 : ℕ) φ D := hPhi.of_le (by norm_cast; omega)
  have hr' : ContDiffOn ℝ (k-1+1 : ℕ) r D := hR.of_le (by norm_cast; omega)
  have hP := Calc.contDiffOn_partialU hD hφ'
  have hQ := Calc.contDiffOn_partialV hD hφ'
  have hA := Calc.contDiffOn_partialU hD hr'
  have hB := Calc.contDiffOn_partialV hD hr'
  have hr₀ : ContDiffOn ℝ (k-1 : ℕ) r D := hR.of_le (by norm_cast; omega)
  constructor
  · exact ((hA.mul hQ).add (hB.mul hP)).neg.div (contDiffOn_const.mul hr₀)
      (fun p hp => mul_ne_zero (by norm_num) (hr p hp).ne')
  · intro p hp
    have hw := hWave p hp
    dsimp [Ode4.bn08PhiSource]
    apply (eq_div_iff (mul_ne_zero (by norm_num) (hr p hp).ne')).mpr
    linear_combination hw

/-- Graph node P:renormalized-phi-lemma#commuted-equation-identity
(main-2026-12-04.tex L2019–2022): normalize the scalar source using the
positive radius, without any lapse or Einstein-equation premises. -/
theorem scalar_normalized {k : ℕ} {D : Set (ℝ × ℝ)}
    {r φ : ℝ × ℝ → ℝ} (hD : UniqueDiffOn ℝ D)
    (hR : ContDiffOn ℝ (k+1 : ℕ) r D)
    (hr : ∀ p ∈ D, 0 < r p) {p : ℝ × ℝ} (hp : p ∈ D) :
    2 * Ode4.bn08PhiSource D r φ p +
      partialU D (fun q => Real.log (r q)) p * partialV D φ p +
      partialV D (fun q => Real.log (r q)) p * partialU D φ p = 0 := by
  obtain ⟨hU,hV⟩ := log_coefficients hD
    (hR.differentiableOn (by exact_mod_cast (show k+1 ≠ 0 by omega))) hr hp
  rw [hU,hV]
  unfold Ode4.bn08PhiSource
  field_simp
  ring

/-- Graph node P:renormalized-phi-lemma#commuted-equation-identity
(L2019–2022): the actual all-order auxiliary scalar wave equation, including
the highest PDE-supplied mixed derivative, before Taylor subtraction. -/
theorem scalar_commuted {I J : Set ℝ}
    (hI : I.OrdConnected) (hJ : J.OrdConnected)
    (hIn : I.Nontrivial) (hJn : J.Nontrivial) {k i : ℕ} (hk : 2 ≤ k)
    {r φ : ℝ × ℝ → ℝ}
    (hD : UniqueDiffOn ℝ (I ×ˢ J))
    (hR : ContDiffOn ℝ (k+1 : ℕ) r (I ×ˢ J))
    (hPhi : ContDiffOn ℝ k φ (I ×ˢ J))
    (hWave : ∀ p ∈ I ×ˢ J, 2*r p*partialU (I ×ˢ J) (partialV (I ×ˢ J) φ) p =
      -(partialU (I ×ˢ J) r p*partialV (I ×ˢ J) φ p) -
        partialV (I ×ˢ J) r p*partialU (I ×ˢ J) φ p)
    (hr : ∀ p ∈ I ×ˢ J, 0 < r p) (hi : i+1 ≤ k)
    {p : ℝ × ℝ} (hp : p ∈ I ×ˢ J) :
    2 * mixedV I (I ×ˢ J) (i+1) φ p +
      partialU (I ×ˢ J) r p / r p * ((partialV (I ×ˢ J))^[i+1] φ) p +
      partialV (I ×ˢ J) r p / r p * mixedV I (I ×ˢ J) i φ p =
      -waveCommutator I (I ×ˢ J) r φ i p := by
  let D := I ×ˢ J
  have hsrc := scalar_source hk hD hR hPhi hWave hr
  have hφ : ContDiffOn ℝ (i+1 : ℕ) φ D := hPhi.of_le (by exact_mod_cast hi)
  have hF : ContDiffOn ℝ i (Ode4.bn08PhiSource D r φ) D :=
    hsrc.1.of_le (by exact_mod_cast (show i ≤ k-1 by omega))
  have hbase : ∀ q ∈ D, HasDerivWithinAt (fun u => partialV D φ (u,q.2))
      (Ode4.bn08PhiSource D r φ q) I q.1 := by
    intro q hq
    have hh := Calc.hasDerivWithinAt_slice_partialU hq.2
      ((Calc.contDiffOn_partialV hD
        (hPhi.of_le (by exact_mod_cast hk))).differentiableOn one_ne_zero q hq)
    rw [hsrc.2 hq] at hh
    exact hh
  have he := commute_wave hI hJ hIn hJn hD
    (hR.of_le (by exact_mod_cast (show i+2 ≤ k+1 by omega))) hr
    hφ hF hbase (fun q hq => scalar_normalized hD hR hr hq) hp
  have hz : ∀ n : ℕ, ((partialV D)^[n] (fun _ : ℝ × ℝ => (0 : ℝ))) = fun _ => 0 := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih]
      funext q
      simp [partialV]
  rw [hz i] at he
  obtain ⟨hU,hV⟩ := log_coefficients hD
    (hR.differentiableOn (by exact_mod_cast (show k+1 ≠ 0 by omega))) hr hp
  rw [hU,hV] at he
  simpa only [Pi.zero_apply, zero_sub] using he

/-- Graph node P:renormalized-phi-lemma#commuted-equation-identity
(main-2026-12-04.tex L2024): the scalar PDE supplies the u derivative
of every normal jet, including the highest jet allowed by Ck regularity. -/
theorem scalar_jet_hasDeriv {I J : Set ℝ}
    (hI : I.OrdConnected) (hJ : J.OrdConnected) (hJn : J.Nontrivial)
    {k n : ℕ} (hk : 2 ≤ k) {r φ : ℝ × ℝ → ℝ}
    (hD : UniqueDiffOn ℝ (I ×ˢ J))
    (hR : ContDiffOn ℝ (k+1 : ℕ) r (I ×ˢ J))
    (hPhi : ContDiffOn ℝ k φ (I ×ˢ J))
    (hWave : ∀ p ∈ I ×ˢ J, 2*r p*partialU (I ×ˢ J) (partialV (I ×ˢ J) φ) p =
      -(partialU (I ×ˢ J) r p*partialV (I ×ˢ J) φ p) -
        partialV (I ×ˢ J) r p*partialU (I ×ˢ J) φ p)
    (hr : ∀ p ∈ I ×ˢ J, 0 < r p) (hn : n+1 ≤ k)
    {p : ℝ × ℝ} (hp : p ∈ I ×ˢ J) :
    HasDerivWithinAt (fun u => ((partialV (I ×ˢ J))^[n+1] φ) (u,p.2))
      (((partialV (I ×ˢ J))^[n] (Ode4.bn08PhiSource (I ×ˢ J) r φ)) p) I p.1 := by
  obtain ⟨hF,he⟩ := scalar_source hk hD hR hPhi hWave hr
  have hbase : ∀ q ∈ I ×ˢ J, HasDerivWithinAt
      (fun u => partialV (I ×ˢ J) φ (u,q.2))
        (Ode4.bn08PhiSource (I ×ˢ J) r φ q) I q.1 := by
    intro q hq
    have hh := Calc.hasDerivWithinAt_slice_partialU hq.2
      ((Calc.contDiffOn_partialV hD
        (hPhi.of_le (by exact_mod_cast hk))).differentiableOn one_ne_zero q hq)
    rw [he hq] at hh
    exact hh
  exact GGGou2.pureV_mixed_derivative hI hJ hJn hD n
    (hPhi.of_le (by exact_mod_cast hn))
    (hF.of_le (by exact_mod_cast (show n ≤ k-1 by omega))) hbase p hp

end CriticalCollapse.Cm232.ScalarOnly
