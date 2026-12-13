module

public import CriticalCollapse.Proofs.SmallSet2.Uniqueness
public import CriticalCollapse.Proofs.Gt14p2.ConstraintsAndRC

/-!
# GT-CT-14, step 6: (Ray u/v), RC and `m = 0` on `Γ`

"Constraints, RC and m = 0 on Γ: GT-14 Step 1 verbatim" (L.365), i.e. the landed
GT-14p#constraints-and-rc, applied to a `classUJ` solution transported to the double-null
coordinates `(u,v) = (t−ρ, t+ρ)` with `Ω² = e^ω`.
-/

@[expose] public section

namespace CriticalCollapse.GtCt14

open Set Abel Loc4 Loc4b CentreExt SmallSet2.Unique

theorem rhoTMap_diag (t : ℝ) : rhoTMap (t, t) = (0, t) := by
  simp only [rhoTMap]
  ext <;> simp

/-- with arXiv v1 L.892: a `classUJ` solution, written in
double-null coordinates with `Ω² = e^ω`, is a double-null wave system (the three wave equations
of GT-03) on the closed null triangle, including the centre. -/
theorem gtCt14_waveSystem {Λ t₀ δ : ℝ} {F : ℝ → ℝ} (hΛ : Λ < 0) (hδ : 0 < δ)
    {X : (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ)} (hX : X ∈ classUJ Λ F t₀ δ) :
    GT03.IsDoubleNullWaveSystem Λ (centreTriangle t₀ (t₀+δ))
      (fun p => Real.exp (toNullField X.2.1 p)) (toNullField X.1) (toNullField X.2.2) := by
  rcases hX with ⟨hr, hω, hφ, hrpos, hφeq, hreq, hωeq, hc⟩
  have hr2 : ContDiffOn ℝ 2 X.1 (deltaJ t₀ δ) := hr.of_le (by norm_num)
  have habs : |Λ| = -Λ := abs_of_neg hΛ
  have hlog : (fun q => Real.log (Real.exp (toNullField X.2.1 q))) = toNullField X.2.1 := by
    funext q; exact Real.log_exp _
  refine ⟨uniqueDiffOn_centreTriangle (by linarith), gtCt14Uniqueness_nullRegular hr,
    (gtCt14Uniqueness_nullRegular hω).exp, fun p _ => Real.exp_pos _,
    gtCt14Uniqueness_nullRegular hφ, ?_⟩
  intro p hp
  rw [hlog]
  have hq := gtCt14Uniqueness_nullMaps hp
  obtain ⟨hrU, hrV⟩ := gtCt14Uniqueness_nullFirst hδ (hr.of_le (by norm_num)) hp
  obtain ⟨hfU, hfV⟩ := gtCt14Uniqueness_nullFirst hδ (hφ.of_le (by norm_num)) hp
  have hrW := gtCt14Uniqueness_nullMixed hδ hr2 hp
  have hwW := gtCt14Uniqueness_nullMixed hδ hω hp
  have hfW := gtCt14Uniqueness_nullMixed hδ hφ hp
  have e1 : toNullField X.1 p = X.1 (rhoTMap p) := rfl
  have e2 : toNullField X.2.1 p = X.2.1 (rhoTMap p) := rfl
  rw [e1, e2]
  set q := rhoTMap p with hqd
  have her := hreq q hq
  have hew := hωeq q hq
  rw [habs] at her hew
  refine ⟨?_, ?_, ?_⟩
  · rw [hrU, hrV, hfU, hfV]
    by_cases hlt : p.1 < p.2
    · have hq' : q ∈ deltaJ t₀ δ \ centreGamma :=
        ⟨hq, by change q.1 ≠ 0; rw [hqd]; dsimp only [rhoTMap]; linarith⟩
      have hRp : X.1 q ≠ 0 := (hrpos q hq').ne'
      have hef := hφeq q hq'
      have hm : X.1 q * (partialU (deltaJ t₀ δ) (partialU (deltaJ t₀ δ) X.2.2) q -
          partialV (deltaJ t₀ δ) (partialV (deltaJ t₀ δ) X.2.2) q) +
          partialU (deltaJ t₀ δ) X.1 q * partialU (deltaJ t₀ δ) X.2.2 q =
          partialV (deltaJ t₀ δ) X.1 q * partialV (deltaJ t₀ δ) X.2.2 q := by
        field_simp at hef
        linear_combination hef
      linear_combination (-1/2 : ℝ) * hm + (X.1 q / 2) * hfW
    · have hpe : p.1 = p.2 := le_antisymm hp.2.1 (not_lt.mp hlt)
      have hq0 : q = (0, p.2) := by
        rw [hqd]; dsimp only [rhoTMap]; ext <;> simp [hpe]
      have hqG : q ∈ deltaJ t₀ δ ∩ centreGamma := ⟨hq, by rw [hq0]; rfl⟩
      obtain ⟨hr0, hr1, -, -, -, hf1⟩ := hc q hqG
      have ht : ((0 : ℝ), p.2) ∈ sideTriangle t₀ δ := hq0 ▸ hq
      have hrt : partialV (deltaJ t₀ δ) X.1 q = 0 := by
        rw [hq0]
        exact gtCt14Uniqueness_centreConstant hδ (hr.of_le (by norm_num))
          (fun t ht' => (hc (0, t) ⟨ht', rfl⟩).1) ht
      rw [hr0, hr1, hf1, hrt]
      ring
  · linear_combination (hrW - her) / 2
  · rw [hfU, hfV]
    linear_combination (hwW - hew) / 2

/-- Graph node GT-CT-14 ( and step 6, L.365): every `C³ × C² × C²`
solution of (ρt 1)–(ρt 3) with the centre data, `Λ < 0`, satisfies both constraint equations
(Ray u) and (Ray v) on the whole closed null triangle `{t₀ ≤ u ≤ v ≤ t₀+δ}`, has zero Hawking
mass on `Γ`, and (RC, GT-14p#constraints-and-rc) positive radius off `Γ`; here
`(u,v) = (t−ρ, t+ρ)` and `Ω² = e^ω`. -/
theorem gtCt14_constraints {Λ t₀ δ : ℝ} {F : ℝ → ℝ} (hΛ : Λ < 0) (hδ : 0 < δ)
    {X : (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ)} (hX : X ∈ classUJ Λ F t₀ δ) :
    let T := centreTriangle t₀ (t₀+δ)
    let Ω2 := fun p => Real.exp (toNullField X.2.1 p)
    (∀ p ∈ T, GT03.constraintU T Ω2 (toNullField X.1) (toNullField X.2.2) p = 0 ∧
      GT03.constraintV T Ω2 (toNullField X.1) (toNullField X.2.2) p = 0) ∧
    (∀ t ∈ Icc t₀ (t₀+δ), hawkingMass Λ T Ω2 (toNullField X.1) (t, t) = 0) ∧
    (∀ p ∈ T, p.1 < p.2 → 0 < toNullField X.1 p) := by
  intro T Ω2
  have hW := gtCt14_waveSystem hΛ hδ hX
  have hX' := hX
  rcases hX' with ⟨hr, hω, hφ, hrpos, -, -, -, hc⟩
  have hdata : ∀ t ∈ Icc t₀ (t₀+δ),
      toNullField X.1 (t,t) = 0 ∧
      partialV T (toNullField X.1) (t,t) - partialU T (toNullField X.1) (t,t) = 1 ∧
      Real.log (Ω2 (t,t)) = 0 ∧
      partialV T (fun q => Real.log (Ω2 q)) (t,t) -
        partialU T (fun q => Real.log (Ω2 q)) (t,t) = 0 ∧
      toNullField X.2.2 (t,t) = F t ∧
      partialV T (toNullField X.2.2) (t,t) - partialU T (toNullField X.2.2) (t,t) = 0 := by
    intro t ht
    have hpT : (t, t) ∈ T := ⟨ht.1, le_rfl, ht.2⟩
    have hq : ((0 : ℝ), t) ∈ deltaJ t₀ δ := by
      refine ⟨le_rfl, by linarith, by linarith [ht.1], by linarith [ht.2]⟩
    obtain ⟨c1, c2, c3, c4, c5, c6⟩ := hc (0, t) ⟨hq, rfl⟩
    have hlog : (fun q => Real.log (Ω2 q)) = toNullField X.2.1 := by
      funext q; exact Real.log_exp _
    obtain ⟨hrU, hrV⟩ := gtCt14Uniqueness_nullFirst hδ (hr.of_le (by norm_num)) hpT
    obtain ⟨hwU, hwV⟩ := gtCt14Uniqueness_nullFirst hδ (hω.of_le (by norm_num)) hpT
    obtain ⟨hfU, hfV⟩ := gtCt14Uniqueness_nullFirst hδ (hφ.of_le (by norm_num)) hpT
    have hm : rhoTMap (t, t) = (0, t) := rhoTMap_diag t
    rw [hm] at hrU hrV hwU hwV hfU hfV
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · change X.1 (rhoTMap (t, t)) = 0; rw [hm, c1]
    · rw [hrU, hrV, c2]; ring
    · change Real.log (Real.exp (X.2.1 (rhoTMap (t, t)))) = 0
      rw [Real.log_exp, hm, c3]
    · rw [hlog, hwU, hwV, c4]; ring
    · change X.2.2 (rhoTMap (t, t)) = F t; rw [hm, c5]
    · rw [hfU, hfV, c6]; ring
  obtain ⟨hcon, hmass, -⟩ := GT14p2.gt14p_constraintsAndRC hδ hW hdata
  refine ⟨hcon, hmass, ?_⟩
  intro p hp hlt
  exact hrpos (rhoTMap p) ⟨gtCt14Uniqueness_nullMaps hp,
    by change (rhoTMap p).1 ≠ 0; dsimp only [rhoTMap]; linarith⟩

end CriticalCollapse.GtCt14
