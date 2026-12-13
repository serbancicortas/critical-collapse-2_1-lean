module

public import CriticalCollapse.Proofs.Bpx292.Bar
public import CriticalCollapse.Proofs.BpChainB.Constants

@[expose] public section
namespace CriticalCollapse.BpChainB
open Set Filter Topology

/--: the source region P_λ, for arbitrary integer p.
Here b, γ and s are the background cone quantities from L.480-483. -/
noncomputable def perturbationRegion (p : ℕ) (u0 lam epsPrime v0Prime : ℝ)
    (b gamma s : ℝ → ℝ) : Set (ℝ × ℝ) :=
  {q | q.1 ∈ Ico u0 0 ∧ 0 ≤ q.2 ∧
    q.2 ≤ min v0Prime (min (lam ^ 4) (|q.1| ^ (1 / p : ℝ))) ∧
    |lam| * q.2 ^ (p + 1 / 4 : ℝ) ≤
      Real.exp (-b q.1) * |q.1| ^ (1 / 2 + 1 / (10 * p) : ℝ) * Real.sqrt (gamma q.1) ∧
    q.2 ^ (1 / (10 * p) : ℝ) * s q.1 ≤ epsPrime}

/--: the source background region P. -/
noncomputable def backgroundRegion (u0 v0 eps5 : ℝ) (s : ℝ → ℝ) : Set (ℝ × ℝ) :=
  {q | q.1 ∈ Ico u0 0 ∧ q.2 ∈ Icc 0 v0 ∧ q.2 ^ (1 / 2 : ℝ) * s q.1 ≤ eps5}

/--: b in a bar-coordinate solution. -/
noncomputable def coneB (L u0 : ℝ) (E : Set (ℝ × ℝ)) (O r : ℝ × ℝ → ℝ)
    (q : ℝ × ℝ) : ℝ :=
  ∫ t in u0..q.1, (L / 2) * r (t, q.2) * Model2.renormLapse E O r (t, q.2)

/--: s on the incoming cone. -/
noncomputable def coneS (L u0 : ℝ) (E : Set (ℝ × ℝ)) (O r : ℝ × ℝ → ℝ)
    (u : ℝ) : ℝ :=
  ∫ t in u0..u, (L / 4) * r (t, 0) ^ 2 * Model2.renormLapse E O r (t, 0)

/--: x on the incoming cone. -/
noncomputable def coneX (u0 : ℝ) (E : Set (ℝ × ℝ)) (O r : ℝ × ℝ → ℝ)
    (u : ℝ) : ℝ :=
  ∫ t in u0..u, (|t| * Model2.renormLapse E O r (t, 0)) ^ (3 / 2 : ℝ)

/-- The square-root factorization used in BP-PLAM's past-set proof, L.555. -/
theorem exp_mul_sqrt_factor (b g : ℝ) :
    Real.exp (-b) * Real.sqrt g =
      Real.sqrt (Real.exp (-b)) * Real.sqrt (Real.exp (-b) * g) := by
  rw [Real.sqrt_mul (Real.exp_pos _).le]
  rw [← mul_assoc, ← Real.sqrt_mul (Real.exp_pos _).le,
    Real.sqrt_mul_self (Real.exp_pos _).le]

/-- BP-PLAM, L.555-556: the two monotonicity clauses of BP-BS(d,f)
make the λ-weighted right side antitone on the incoming cone. -/
theorem region_weight_antitone {p : ℕ} (hp : 2 ≤ p) {u0 : ℝ} {b gamma : ℝ → ℝ}
    (hb : MonotoneOn b (Ico u0 0))
    (hg : AntitoneOn (fun u => Real.exp (-b u) * gamma u) (Ico u0 0)) :
    AntitoneOn (fun u => Real.exp (-b u) *
      |u| ^ (1 / 2 + 1 / (10 * p) : ℝ) * Real.sqrt (gamma u)) (Ico u0 0) := by
  intro u hu t ht hut
  have hexp : Real.exp (-b t) ≤ Real.exp (-b u) := Real.exp_le_exp.mpr (neg_le_neg (hb hu ht hut))
  have habs : |t| ≤ |u| := by rw [abs_of_neg ht.2, abs_of_neg hu.2]; linarith
  have hpow := Real.rpow_le_rpow (abs_nonneg t) habs
    (show (0 : ℝ) ≤ 1 / 2 + 1 / (10 * p) by positivity)
  have hf := mul_le_mul (Real.sqrt_le_sqrt hexp) (Real.sqrt_le_sqrt (hg hu ht hut))
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  rw [← exp_mul_sqrt_factor, ← exp_mul_sqrt_factor] at hf
  calc
    Real.exp (-b t) * |t| ^ (1 / 2 + 1 / (10 * p) : ℝ) * Real.sqrt (gamma t) =
      |t| ^ (1 / 2 + 1 / (10 * p) : ℝ) *
        (Real.exp (-b t) * Real.sqrt (gamma t)) := by ring
    _ ≤ |u| ^ (1 / 2 + 1 / (10 * p) : ℝ) *
        (Real.exp (-b u) * Real.sqrt (gamma u)) :=
      mul_le_mul hpow hf (by positivity) (by positivity)
    _ = _ := by ring

/-- BP-PLAM (L.555-556), analytic past-set calculation. The full predecessor
wrapper below supplies these monotonicities from all clauses of BP-BS. -/
theorem perturbationRegion_past {p : ℕ} (hp : 2 ≤ p) {u0 lam epsPrime v0Prime : ℝ}
    {b gamma s : ℝ → ℝ} (hb : MonotoneOn b (Ico u0 0))
    (hg : AntitoneOn (fun u => Real.exp (-b u) * gamma u) (Ico u0 0))
    (hs : MonotoneOn s (Ico u0 0)) (heps : 0 ≤ epsPrime) {q : ℝ × ℝ}
    (hq : q ∈ perturbationRegion p u0 lam epsPrime v0Prime b gamma s)
    {t : ℝ × ℝ} (htu : u0 ≤ t.1) (htu' : t.1 ≤ q.1)
    (htv : 0 ≤ t.2) (htv' : t.2 ≤ q.2) :
    t ∈ perturbationRegion p u0 lam epsPrime v0Prime b gamma s := by
  rcases hq with ⟨hqu, hqv, hqv', hqweight, hqs⟩
  have htuI : t.1 ∈ Ico u0 0 := ⟨htu, htu'.trans_lt hqu.2⟩
  have ha : |q.1| ≤ |t.1| := by rw [abs_of_neg hqu.2, abs_of_neg htuI.2]; linarith
  have hpow := Real.rpow_le_rpow (abs_nonneg q.1) ha
    (show (0 : ℝ) ≤ 1 / p by positivity)
  have hw := region_weight_antitone hp hb hg htuI hqu htu'
  have hvpow := Real.rpow_le_rpow htv htv'
    (show (0 : ℝ) ≤ p + 1 / 4 by positivity)
  refine ⟨htuI, htv, ?_, (mul_le_mul_of_nonneg_left hvpow (abs_nonneg lam)).trans (hqweight.trans hw), ?_⟩
  · exact htv'.trans (hqv'.trans (min_le_min le_rfl (min_le_min le_rfl hpow)))
  · have htspow : t.2 ^ (1 / (10 * p) : ℝ) ≤ q.2 ^ (1 / (10 * p) : ℝ) :=
      Real.rpow_le_rpow htv htv' (by positivity)
    by_cases hs0 : 0 ≤ s q.1
    · exact (mul_le_mul_of_nonneg_left (hs htuI hqu htu') (Real.rpow_nonneg htv _)).trans
        ((mul_le_mul_of_nonneg_right htspow hs0).trans hqs)
    · have hsp : s t.1 ≤ 0 := (hs htuI hqu htu').trans (le_of_not_ge hs0)
      exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) hsp).trans heps


/-- BP-PLAM, L.557: the source perturbation region lies in the background region. -/
theorem perturbationRegion_subset {p : ℕ} (hp : 2 ≤ p) {u0 lam epsPrime v0Prime v0 eps5 : ℝ}
    {b gamma s : ℝ → ℝ} (hv0 : v0Prime ≤ v0) (hv01 : v0 ≤ 1)
    (heps : epsPrime ≤ eps5) (heps0 : 0 ≤ eps5) :
    perturbationRegion p u0 lam epsPrime v0Prime b gamma s ⊆ backgroundRegion u0 v0 eps5 s := by
  intro q hq
  rcases hq with ⟨hqu, hqv, hqv', _, hqs⟩
  have hv : q.2 ≤ v0 := (hqv'.trans (min_le_left _ _)).trans hv0
  have hpR : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hden : (0 : ℝ) < 10 * p := by positivity
  have hpow : q.2 ^ (1 / 2 : ℝ) ≤ q.2 ^ (1 / (10 * p) : ℝ) := by
    apply Real.rpow_le_rpow_of_exponent_ge' hqv (hv.trans hv01) (by positivity)
    apply (div_le_iff₀ hden).mpr
    linarith
  refine ⟨hqu, ⟨hqv, hv⟩, ?_⟩
  by_cases hs0 : 0 ≤ s q.1
  · exact (mul_le_mul_of_nonneg_right hpow hs0).trans (hqs.trans heps)
  · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) (le_of_not_ge hs0)).trans heps0

/-- Graph node BP-PLAM (L.548-558), conditional on the full source conclusion
of BP-BS. All background fields use the frozen within-domain derivatives.
Both region properties are asserted directly; P_λ has no D_λ argument. -/
theorem bpPlam_of_inputs {p : ℕ} (hp : 2 ≤ p)
    {L u0 v1 A lam epsPrime eps5 v0Prime v0 : ℝ}
    (_hlam : lam ≠ 0) (heps0 : 0 < epsPrime) (heps : epsPrime ≤ eps5)
    (_hv0p : 0 < v0Prime) (hv0 : v0Prime ≤ v0) (hv01 : v0 ≤ 1)
    (O r : ℝ × ℝ → ℝ) :
    let E := Ico u0 0 ×ˢ Icc 0 v1
    let gamma := fun u => Model2.renormLapse E O r (u, 0)
    let b := fun u => coneB L u0 E O r (u, 0)
    let s := coneS L u0 E O r
    ∀ (hBPBs : (∀ q ∈ E, 1 ≤ hawkingMass (-L) E O r q ∧ hawkingMass (-L) E O r q ≤ 1 + L * r q ^ 2) ∧
      (∀ u ∈ Ico u0 0, 8 / (L * u ^ 2) ≤ gamma u) ∧
      (∀ q ∈ E, partialV E r q = (1 / 2 : ℝ) * Real.exp (-coneB L u0 E O r q)) ∧
      AntitoneOn (fun u => O (u, 0)) (Ico u0 0) ∧
      (∀ u ∈ Ico u0 0, Real.exp (-b u) * gamma u = 2 * O (u, 0) ∧
        Real.exp (-b u) * gamma u ≤ 2 * A) ∧
      (∀ u ∈ Ico u0 0, 2 * Real.log (u0 / u) ≤ b u ∧ Real.exp (-b u) ≤ (u / u0) ^ 2) ∧
      Tendsto b (𝓝[<] 0) atTop ∧
      (∀ u ∈ Ico u0 0, s u ≤ (|u0| / 4) * b u) ∧
      MonotoneOn s (Ico u0 0) ∧ MonotoneOn b (Ico u0 0) ∧
      (∀ u ∈ Ico u0 0, (∫ t in u0..u, |t| * gamma t * Real.exp (b t)) =
        (4 / L) * (Real.exp (b u) - 1))),
    (∀ q ∈ perturbationRegion p u0 lam epsPrime v0Prime b gamma s,
      ∀ t : ℝ × ℝ, u0 ≤ t.1 → t.1 ≤ q.1 → 0 ≤ t.2 → t.2 ≤ q.2 →
        t ∈ perturbationRegion p u0 lam epsPrime v0Prime b gamma s) ∧
    perturbationRegion p u0 lam epsPrime v0Prime b gamma s ⊆ backgroundRegion u0 v0 eps5 s := by
  dsimp only
  intro hBPBs
  obtain ⟨_, _, _, hO, hOg, _, _, _, hs, hb, _⟩ := hBPBs
  have hg : AntitoneOn (fun u => Real.exp (-coneB L u0 (Ico u0 0 ×ˢ Icc 0 v1) O r (u, 0)) *
      Model2.renormLapse (Ico u0 0 ×ˢ Icc 0 v1) O r (u, 0)) (Ico u0 0) := by
    intro u hu t ht hut
    dsimp only
    rw [(hOg u hu).1, (hOg t ht).1]
    exact mul_le_mul_of_nonneg_left (hO hu ht hut) (by norm_num)
  exact ⟨fun _ hq _ htu htu' htv htv' => perturbationRegion_past hp hb hg hs heps0.le hq htu htu' htv htv',
    perturbationRegion_subset hp hv0 hv01 heps (heps0.le.trans heps)⟩

end CriticalCollapse.BpChainB
