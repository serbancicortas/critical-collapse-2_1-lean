module

public import CriticalCollapse.Proofs.Gc229.ThirdTools

@[expose] public section

/-!
# CTX-GC(b), second bullet: the third-order diagonal chain rule

Source: L.698 (proof step 1, `r = r̄∘(Ψ×Ψ)`). With
`∂_b(f∘Φ) = coef(σ_b)g_ρ + coef(−σ_b)g_t`, `g_j = (∂_jf)∘Φ`, the product rule gives
`∂_c∂_a(coef_s·g_j) = coef_s·∂_c∂_ag_j + ∂_ag_j·dcoef_{s,c} + (g_j·ddcoef_{s,a,c} + dcoef_{s,a}·∂_cg_j)`,
`ddcoef` carrying `Ψ‴`. All derivatives are within their closed domains.
-/

namespace CriticalCollapse.Gc229

open Set ZClass Loc4b Gc226
open scoped ENNReal

/-- Graph node CTX-GC(b), third-order chain rule for a diagonal gauge
pullback: for `Ψ` with `Ψ′, Ψ″` differentiable on `I` (derivatives `Ψ″`, `p₃`), a `(ρ,t)` set
`S` with unique within-derivatives whose null coordinates lie in `I`, `Φ(S) ⊆ T`, and `f`, `∂f`,
`∂²f` differentiable on `T`: the first partials of `g_j = (∂_jf)∘Φ`, the second partials of
`coef_s·g_j`, and the third partial of `f∘Φ` are given by the displayed formulas on `S`. -/
theorem diagonal_pd3_comp {Ψ p3 : ℝ → ℝ} {I : Set ℝ} {S T : Set (ℝ × ℝ)}
    (hS : UniqueDiffOn ℝ S) (hΨ1 : DifferentiableOn ℝ Ψ I)
    (hΨ1d : ∀ t ∈ I, HasDerivWithinAt (derivWithin Ψ I) (derivWithin (derivWithin Ψ I) I t) I t)
    (hΨ2d : ∀ t ∈ I, HasDerivWithinAt (derivWithin (derivWithin Ψ I) I) (p3 t) I t)
    (hcoord : ∀ q ∈ S, q.2 - q.1 ∈ I ∧ q.2 + q.1 ∈ I)
    (hmap : MapsTo (diagonalGaugeRhoT Ψ) S T) {f : ℝ × ℝ → ℝ}
    (hf : DifferentiableOn ℝ f T) (hf1 : ∀ j, DifferentiableOn ℝ (pd T j f) T)
    (hf2 : ∀ i j, DifferentiableOn ℝ (pd T i (pd T j f)) T) (cc aa bb : Bool) :
    let coef : ℝ → ℝ × ℝ → ℝ := fun s q =>
      (derivWithin Ψ I (q.2 + q.1) + s * derivWithin Ψ I (q.2 - q.1)) / 2
    let dcoef : ℝ → Bool → ℝ × ℝ → ℝ := fun s b q =>
      (derivWithin (derivWithin Ψ I) I (q.2 + q.1) +
        s * ((if b then -1 else 1) * derivWithin (derivWithin Ψ I) I (q.2 - q.1))) / 2
    let ddcoef : ℝ → Bool → Bool → ℝ × ℝ → ℝ := fun s b b' q =>
      (p3 (q.2 + q.1) + (s * (if b then -1 else 1)) * ((if b' then -1 else 1) * p3 (q.2 - q.1))) / 2
    let g : Bool → ℝ × ℝ → ℝ := fun j => pd T j f ∘ diagonalGaugeRhoT Ψ
    (∀ a' j, EqOn (pd S a' (g j))
      (fun q => coef (if a' then 1 else -1) q * (pd T true (pd T j f) ∘ diagonalGaugeRhoT Ψ) q +
        coef (-(if a' then 1 else -1)) q * (pd T false (pd T j f) ∘ diagonalGaugeRhoT Ψ) q) S) ∧
    (∀ s j a' c', EqOn (pd S c' (pd S a' (fun q => coef s q * g j q)))
      (fun q => coef s q * pd S c' (pd S a' (g j)) q + pd S a' (g j) q * dcoef s c' q +
        (g j q * ddcoef s a' c' q + dcoef s a' q * pd S c' (g j) q)) S) ∧
    EqOn (pd S cc (pd S aa (pd S bb (f ∘ diagonalGaugeRhoT Ψ))))
      (fun q => pd S cc (pd S aa (fun q => coef (if bb then 1 else -1) q * g true q)) q +
        pd S cc (pd S aa (fun q => coef (-(if bb then 1 else -1)) q * g false q)) q) S := by
  intro coef dcoef ddcoef g
  have hmP' : ∀ q ∈ S, q.2 + q.1 ∈ I := fun q hq => (hcoord q hq).2
  have hp1d0 : DifferentiableOn ℝ (derivWithin Ψ I) I := fun t ht => (hΨ1d t ht).differentiableWithinAt
  have hlP : DifferentiableOn ℝ (fun q : ℝ × ℝ => q.2 + q.1) S :=
    (((contDiff_snd.add contDiff_fst : ContDiff ℝ 1 (fun q : ℝ × ℝ => q.2 + q.1))).differentiable
      (by norm_num)).differentiableOn
  have hlM : DifferentiableOn ℝ (fun q : ℝ × ℝ => q.2 - q.1) S :=
    (((contDiff_snd.sub contDiff_fst : ContDiff ℝ 1 (fun q : ℝ × ℝ => q.2 - q.1))).differentiable
      (by norm_num)).differentiableOn
  have hmP : MapsTo (fun q : ℝ × ℝ => q.2 + q.1) S I := fun q hq => (hcoord q hq).2
  have hmM : MapsTo (fun q : ℝ × ℝ => q.2 - q.1) S I := fun q hq => (hcoord q hq).1
  have hdΦ : DifferentiableOn ℝ (diagonalGaugeRhoT Ψ) S := by
    have hP : DifferentiableOn ℝ (fun q : ℝ × ℝ => Ψ (q.2 + q.1)) S := hΨ1.comp hlP hmP
    have hM : DifferentiableOn ℝ (fun q : ℝ × ℝ => Ψ (q.2 - q.1)) S := hΨ1.comp hlM hmM
    have h1 : DifferentiableOn ℝ (fun q : ℝ × ℝ => (Ψ (q.2 + q.1) - Ψ (q.2 - q.1)) / 2) S := by
      simpa only [div_eq_mul_inv, Pi.sub_apply, Pi.add_apply] using (hP.sub hM).mul_const (2:ℝ)⁻¹
    have h2 : DifferentiableOn ℝ (fun q : ℝ × ℝ => (Ψ (q.2 + q.1) + Ψ (q.2 - q.1)) / 2) S := by
      simpa only [div_eq_mul_inv, Pi.sub_apply, Pi.add_apply] using (hP.add hM).mul_const (2:ℝ)⁻¹
    exact h1.prodMk h2
  have hp1d : DifferentiableOn ℝ (derivWithin Ψ I) I := fun t ht => (hΨ1d t ht).differentiableWithinAt
  have hp2d : DifferentiableOn ℝ (derivWithin (derivWithin Ψ I) I) I := fun t ht =>
    (hΨ2d t ht).differentiableWithinAt
  have hcoefd : ∀ s : ℝ, DifferentiableOn ℝ (coef s) S := by
    intro s
    have hP : DifferentiableOn ℝ (fun q : ℝ × ℝ => derivWithin Ψ I (q.2 + q.1)) S := hp1d.comp hlP hmP
    have hM : DifferentiableOn ℝ (fun q : ℝ × ℝ => derivWithin Ψ I (q.2 - q.1)) S := hp1d.comp hlM hmM
    have h1 : DifferentiableOn ℝ (fun q : ℝ × ℝ =>
        (derivWithin Ψ I (q.2 + q.1) + s * derivWithin Ψ I (q.2 - q.1)) / 2) S := by
      simpa only [div_eq_mul_inv, Pi.sub_apply, Pi.add_apply] using
        (hP.add (hM.const_mul s)).mul_const (2:ℝ)⁻¹
    exact h1
  have hdcoefd : ∀ s : ℝ, ∀ b : Bool, DifferentiableOn ℝ (dcoef s b) S := by
    intro s b
    have hP : DifferentiableOn ℝ (fun q : ℝ × ℝ => derivWithin (derivWithin Ψ I) I (q.2 + q.1)) S :=
      hp2d.comp hlP hmP
    have hM : DifferentiableOn ℝ (fun q : ℝ × ℝ => derivWithin (derivWithin Ψ I) I (q.2 - q.1)) S :=
      hp2d.comp hlM hmM
    have h1 : DifferentiableOn ℝ (fun q : ℝ × ℝ => (derivWithin (derivWithin Ψ I) I (q.2 + q.1) +
        s * ((if b then -1 else 1) * derivWithin (derivWithin Ψ I) I (q.2 - q.1))) / 2) S := by
      simpa only [div_eq_mul_inv, Pi.sub_apply, Pi.add_apply] using
        (hP.add ((hM.const_mul (if b then -1 else 1)).const_mul s)).mul_const (2:ℝ)⁻¹
    exact h1
  have hpdcoef : ∀ s : ℝ, ∀ b : Bool, EqOn (pd S b (coef s)) (dcoef s b) S :=
    fun s b => pd_coef hS hΨ1d hcoord s b
  have hpddcoef : ∀ s : ℝ, ∀ b b' : Bool, EqOn (pd S b' (dcoef s b)) (ddcoef s b b') S := by
    intro s b b' q hq
    have he : dcoef s b = fun q => (derivWithin (derivWithin Ψ I) I (q.2 + q.1) +
        (s * (if b then -1 else 1)) * derivWithin (derivWithin Ψ I) I (q.2 - q.1)) / 2 := by
      funext q; simp only [dcoef]; ring
    rw [he]
    exact pd_coef hS hΨ2d hcoord (s * (if b then -1 else 1)) b' hq
  have hgd : ∀ j, DifferentiableOn ℝ (g j) S := fun j => (hf1 j).comp hdΦ hmap
  have hg1 : ∀ a' j, EqOn (pd S a' (g j))
      (fun q => coef (if a' then 1 else -1) q * (pd T true (pd T j f) ∘ diagonalGaugeRhoT Ψ) q +
        coef (-(if a' then 1 else -1)) q * (pd T false (pd T j f) ∘ diagonalGaugeRhoT Ψ) q) S := by
    intro a' j q hq
    rw [diagonal_pd_comp hS hΨ1 hcoord hmap (hf1 j) a' hq]
    simp only [coef, Function.comp_apply]
    cases a' <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> ring
  have hg1d : ∀ a' j, DifferentiableOn ℝ (pd S a' (g j)) S := by
    intro a' j
    refine DifferentiableOn.congr ?_ (hg1 a' j)
    exact ((hcoefd _).mul ((hf2 true j).comp hdΦ hmap)).add
      ((hcoefd _).mul ((hf2 false j).comp hdΦ hmap))
  have hfirst : EqOn (pd S bb (f ∘ diagonalGaugeRhoT Ψ))
      (fun q => coef (if bb then 1 else -1) q * g true q +
        coef (-(if bb then 1 else -1)) q * g false q) S := by
    intro q hq
    rw [diagonal_pd_comp hS hΨ1 hcoord hmap hf bb hq]
    simp only [coef, g, Function.comp_apply]
    cases bb <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> ring
  -- product rule, twice
  have hP1 : ∀ s j a', EqOn (pd S a' (fun q => coef s q * g j q))
      (fun q => coef s q * pd S a' (g j) q + g j q * dcoef s a' q) S := by
    intro s j a' q hq
    have m := GC3.pd_mul hS (hcoefd s) (hgd j) a' hq
    simp only [Pi.add_apply, Pi.mul_apply] at m
    change pd S a' (coef s * g j) q = _
    rw [m, hpdcoef s a' hq]
  have hP2 : ∀ s j a' c', EqOn (pd S c' (pd S a' (fun q => coef s q * g j q)))
      (fun q => coef s q * pd S c' (pd S a' (g j)) q + pd S a' (g j) q * dcoef s c' q +
        (g j q * ddcoef s a' c' q + dcoef s a' q * pd S c' (g j) q)) S := by
    intro s j a' c' q hq
    rw [GC3.pd_congr (hP1 s j a') c' hq]
    have d1 : DifferentiableOn ℝ (fun q => coef s q * pd S a' (g j) q) S := (hcoefd s).mul (hg1d a' j)
    have d2 : DifferentiableOn ℝ (fun q => g j q * dcoef s a' q) S := (hgd j).mul (hdcoefd s a')
    have e1 := GC3.pd_add hS d1 d2 c' hq
    simp only [Pi.add_apply] at e1
    change pd S c' ((fun q => coef s q * pd S a' (g j) q) + (fun q => g j q * dcoef s a' q)) q = _
    rw [e1]
    have m1 := GC3.pd_mul hS (hcoefd s) (hg1d a' j) c' hq
    have m2 := GC3.pd_mul hS (hgd j) (hdcoefd s a') c' hq
    simp only [Pi.add_apply, Pi.mul_apply] at m1 m2
    change pd S c' (coef s * pd S a' (g j)) q + pd S c' (g j * dcoef s a') q = _
    rw [m1, m2, hpdcoef s c' hq, hpddcoef s a' c' hq]
  have hP1d : ∀ s j a', DifferentiableOn ℝ (pd S a' (fun q => coef s q * g j q)) S := by
    intro s j a'
    exact DifferentiableOn.congr (((hcoefd s).mul (hg1d a' j)).add ((hgd j).mul (hdcoefd s a')))
      (hP1 s j a')
  have hform : EqOn (pd S cc (pd S aa (pd S bb (f ∘ diagonalGaugeRhoT Ψ))))
      (fun q => pd S cc (pd S aa (fun q => coef (if bb then 1 else -1) q * g true q)) q +
        pd S cc (pd S aa (fun q => coef (-(if bb then 1 else -1)) q * g false q)) q) S := by
    intro q hq
    rw [GC3.pd_congr (GC3.pd_congr hfirst aa) cc hq]
    have dA : DifferentiableOn ℝ (fun q => coef (if bb then 1 else -1) q * g true q) S :=
      (hcoefd _).mul (hgd true)
    have dB : DifferentiableOn ℝ (fun q => coef (-(if bb then 1 else -1)) q * g false q) S :=
      (hcoefd _).mul (hgd false)
    have e1 := GC3.pd_add hS dA dB aa
    have e1' : EqOn (pd S aa (fun q => coef (if bb then 1 else -1) q * g true q +
        coef (-(if bb then 1 else -1)) q * g false q))
        (fun q => pd S aa (fun q => coef (if bb then 1 else -1) q * g true q) q +
          pd S aa (fun q => coef (-(if bb then 1 else -1)) q * g false q) q) S := fun q hq => e1 hq
    rw [GC3.pd_congr e1' cc hq]
    have e2 := GC3.pd_add hS (hP1d (if bb then 1 else -1) true aa) (hP1d (-(if bb then 1 else -1)) false aa) cc hq
    exact e2
  exact ⟨hg1, hP2, hform⟩

end CriticalCollapse.Gc229
