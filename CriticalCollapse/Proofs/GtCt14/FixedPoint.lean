module

public import CriticalCollapse.Proofs.SmallSet2.Uniqueness
public import CriticalCollapse.Proofs.GtCt14.CentreA

/-!
# GT-CT-14, steps 2 and 6: the map `Φ` and "a regular fixed point solves (ρt 1)–(ρt 3)"

 (the map) and L.364–366 (step 6). The sources are the landed
carriers of `SmallSet2.Unique H_r = 2|Λ|e^ω r`,
`H_ω = φ_t² − φ_ρ² + 2|Λ|e^ω`, `N = R⁻¹(−R_ρ φ_ρ + R_t φ_t)` with `R = loc4R r` (`r = ρR`).
-/

@[expose] public section

namespace CriticalCollapse.GtCt14

open Set Filter Topology Abel Loc4 Loc4b SideS3 S0R Flat SmallSet2.Unique

/-- Triples `X = (r, ω, φ)` of fields on the `(ρ,t)` plane. -/
abbrev Triple := (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ)

/-- The GT-CT-14 map `Φ(X) = (ρ + D[H_r], D[H_ω], A[F] + S[N])`. -/
noncomputable def gtCt14Map (Λ t₀ δ : ℝ) (F : ℝ → ℝ) (X : Triple) : Triple :=
  (fun p => p.1 + sideD (radiusSource Λ X) p, sideD (lapseSource Λ t₀ δ X),
    fun p => centreA F p + sideS (scalarSource t₀ δ X) p)

theorem partialU_fst {D : Set (ℝ × ℝ)} (hu : UniqueDiffOn ℝ D) {p : ℝ × ℝ} (hp : p ∈ D) :
    partialU D (fun q => q.1) p = 1 := by
  have h := ((hasFDerivAt_fst (𝕜 := ℝ) (p := p) (E := ℝ) (F := ℝ)).hasFDerivWithinAt
    (s := D)).fderivWithin (hu p hp)
  simp only [partialU]
  change fderivWithin ℝ Prod.fst D p (1, 0) = 1
  rw [h]
  rfl

theorem partialV_fst {D : Set (ℝ × ℝ)} (hu : UniqueDiffOn ℝ D) {p : ℝ × ℝ} (hp : p ∈ D) :
    partialV D (fun q => q.1) p = 0 := by
  have h := ((hasFDerivAt_fst (𝕜 := ℝ) (p := p) (E := ℝ) (F := ℝ)).hasFDerivWithinAt
    (s := D)).fderivWithin (hu p hp)
  simp only [partialV]
  change fderivWithin ℝ Prod.fst D p (0, 1) = 0
  rw [h]
  rfl

theorem partialU_const_add {D : Set (ℝ × ℝ)} (c : ℝ) (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    partialU D (fun q => c + u q) p = partialU D u p := by
  simp only [partialU, fderivWithin_const_add]

theorem partialV_const_add {D : Set (ℝ × ℝ)} (c : ℝ) (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    partialV D (fun q => c + u q) p = partialV D u p := by
  simp only [partialV, fderivWithin_const_add]

/-- The radial shift `ρ + g` has the same wave operator as `g`, and `∂_ρ(ρ + g) = 1 + ∂_ρ g`. -/
theorem shift_partials {D : Set (ℝ × ℝ)} (hu : UniqueDiffOn ℝ D) {g : ℝ × ℝ → ℝ}
    (hg : ContDiffOn ℝ 2 g D) {p : ℝ × ℝ} (hp : p ∈ D) :
    partialU D (fun q => q.1 + g q) p = 1 + partialU D g p ∧
    partialU D (partialU D (fun q => q.1 + g q)) p -
        partialV D (partialV D (fun q => q.1 + g q)) p =
      partialU D (partialU D g) p - partialV D (partialV D g) p := by
  have hfst : DifferentiableOn ℝ (fun q : ℝ × ℝ => q.1) D :=
    differentiable_fst.differentiableOn
  have hgd : DifferentiableOn ℝ g D := hg.differentiableOn two_ne_zero
  have hU : EqOn (partialU D (fun q => q.1 + g q)) (fun q => 1 + partialU D g q) D := by
    intro q hq
    rw [partialU_add hu hfst hgd hq]
    simp only [partialU_fst hu hq]
  have hV : EqOn (partialV D (fun q => q.1 + g q)) (fun q => 0 + partialV D g q) D := by
    intro q hq
    rw [partialV_add hu hfst hgd hq]
    simp only [partialV_fst hu hq]
  refine ⟨hU hp, ?_⟩
  rw [Calc.partialU_congr hU hp, Calc.partialV_congr hV hp, partialU_const_add,
    partialV_const_add]

/-- Graph node GT-CT-14, step 6 (with steps 3 and 6 for the
centre data, L.349–352): a fixed point `X = Φ(X)` on `Δ_J` with `r ∈ C³`, `ω, φ ∈ C²`,
`F ∈ C²(J)` and positive radial average `R = r/ρ` (a property of the ball `𝔅`, step 1, L.343)
solves (ρt 1)–(ρt 3) with the centre data, i.e. lies in `classUJ`. -/
theorem gtCt14_fixedPoint_mem_classUJ {Λ t₀ δ : ℝ} {F : ℝ → ℝ} (hδ : 0 < δ)
    (hF : ContDiffOn ℝ 2 F (Icc t₀ (t₀ + δ))) {X : Triple}
    (hr : ContDiffOn ℝ 3 X.1 (deltaJ t₀ δ)) (hω : ContDiffOn ℝ 2 X.2.1 (deltaJ t₀ δ))
    (hφ : ContDiffOn ℝ 2 X.2.2 (deltaJ t₀ δ))
    (hRpos : ∀ p ∈ deltaJ t₀ δ, 0 < loc4R t₀ δ X.1 p)
    (hfix : EqOn X.1 (gtCt14Map Λ t₀ δ F X).1 (deltaJ t₀ δ) ∧
      EqOn X.2.1 (gtCt14Map Λ t₀ δ F X).2.1 (deltaJ t₀ δ) ∧
      EqOn X.2.2 (gtCt14Map Λ t₀ δ F X).2.2 (deltaJ t₀ δ)) :
    X ∈ classUJ Λ F t₀ δ := by
  obtain ⟨h1, h2, h3⟩ := hfix
  simp only [gtCt14Map] at h1 h2 h3
  set D := deltaJ t₀ δ with hD
  have hu : UniqueDiffOn ℝ D := uniqueDiffOn_deltaJ t₀ hδ
  set Hr := radiusSource Λ X with hHrdef
  set Hw := lapseSource Λ t₀ δ X with hHwdef
  set N := scalarSource t₀ δ X with hNdef
  -- regularity of the sources
  have hr1 : ContDiffOn ℝ 1 X.1 D := hr.of_le (by norm_num)
  have hw1 : ContDiffOn ℝ 1 X.2.1 D := hω.of_le (by norm_num)
  have hfU : ContDiffOn ℝ 1 (partialU D X.2.2) D := contDiffOn_dirD hu hφ
  have hfV : ContDiffOn ℝ 1 (partialV D X.2.2) D := contDiffOn_dirD hu hφ
  have hHr : ContDiffOn ℝ 1 Hr D := (contDiffOn_const.mul hw1.exp).mul hr1
  have hHw : ContDiffOn ℝ 1 Hw D :=
    ((hfV.pow 2).sub (hfU.pow 2)).add (contDiffOn_const.mul hw1.exp)
  have hR : ContDiffOn ℝ 2 (loc4R t₀ δ X.1) D := (loc4Prod_R t₀ hδ 2 hr).1
  have hR1 : ContDiffOn ℝ 1 (loc4R t₀ δ X.1) D := hR.of_le (by norm_num)
  have hRU : ContDiffOn ℝ 1 (partialU D (loc4R t₀ δ X.1)) D := contDiffOn_dirD hu hR
  have hRV : ContDiffOn ℝ 1 (partialV D (loc4R t₀ δ X.1)) D := contDiffOn_dirD hu hR
  have hN : ContDiffOn ℝ 1 N D :=
    (hR1.inv (fun p hp => (hRpos p hp).ne')).mul
      (((hRU.neg).mul hfU).add (hRV.mul hfV))
  -- the three operators
  obtain ⟨dRc, dRw0, dR00, -, -⟩ := gtCtD1_kge1 t₀ hδ 0 (by exact_mod_cast hHr)
  obtain ⟨dWc, dWw0, dW00, -, -⟩ := gtCtD1_kge1 t₀ hδ 0 (by exact_mod_cast hHw)
  obtain ⟨sC, sEq0, s00⟩ := gtCtS0_epd_positiveWidth hδ hN
  obtain ⟨aC, a00, aL⟩ := centreA_props hδ hF
  have dRc2 : ContDiffOn ℝ 2 (sideD Hr) D := by exact_mod_cast dRc
  have dWc2 : ContDiffOn ℝ 2 (sideD Hw) D := by exact_mod_cast dWc
  have sCD : ContDiffOn ℝ 2 (sideS N) D := sC
  have dRw : ∀ p ∈ D, partialU D (partialU D (sideD Hr)) p -
      partialV D (partialV D (sideD Hr)) p = Hr p := dRw0
  have dWw : ∀ p ∈ D, partialU D (partialU D (sideD Hw)) p -
      partialV D (partialV D (sideD Hw)) p = Hw p := dWw0
  have dR0 : ∀ t : ℝ, ((0 : ℝ), t) ∈ D →
      sideD Hr (0, t) = 0 ∧ partialU D (sideD Hr) (0, t) = 0 := dR00
  have dW0 : ∀ t : ℝ, ((0 : ℝ), t) ∈ D →
      sideD Hw (0, t) = 0 ∧ partialU D (sideD Hw) (0, t) = 0 := dW00
  have sEq : ∀ p ∈ D, 0 < p.1 → partialU D (partialU D (sideS N)) p +
      partialU D (sideS N) p / p.1 - partialV D (partialV D (sideS N)) p = N p := sEq0
  have s0 : ∀ t : ℝ, ((0 : ℝ), t) ∈ D →
      sideS N (0, t) = 0 ∧ partialU D (sideS N) (0, t) = 0 := fun t ht =>
    ⟨(s00 t ht).1, (s00 t ht).2.1⟩
  have a0 : ∀ t : ℝ, ((0 : ℝ), t) ∈ D →
      centreA F (0, t) = F t ∧ partialU D (centreA F) (0, t) = 0 := a00
  -- the centre value of the radius, and the factorisation r = ρ R
  have hr0 : ∀ t, ((0 : ℝ), t) ∈ D → X.1 (0, t) = 0 := by
    intro t ht
    rw [h1 ht]
    dsimp only
    rw [(dR0 t ht).1]
    simp
  have hfac : EqOn X.1 (fun p => p.1 * loc4R t₀ δ X.1 p) D := by
    intro p hp
    rw [loc4R_eq_avgI]
    exact radial_primitive hδ hr1 hr0 hp
  -- partials of φ = A + S
  have hAd : DifferentiableOn ℝ (centreA F) D := aC.differentiableOn two_ne_zero
  have hSd : DifferentiableOn ℝ (sideS N) D := sCD.differentiableOn two_ne_zero
  have hφU : EqOn (partialU D X.2.2) (fun q => partialU D (centreA F) q + partialU D (sideS N) q) D :=
    fun q hq => (Calc.partialU_congr h3 hq).trans (partialU_add hu hAd hSd hq)
  have hφV : EqOn (partialV D X.2.2) (fun q => partialV D (centreA F) q + partialV D (sideS N) q) D :=
    fun q hq => (Calc.partialV_congr h3 hq).trans (partialV_add hu hAd hSd hq)
  have hAU1 : DifferentiableOn ℝ (partialU D (centreA F)) D :=
    (contDiffOn_dirD hu aC : ContDiffOn ℝ 1 _ D).differentiableOn one_ne_zero
  have hAV1 : DifferentiableOn ℝ (partialV D (centreA F)) D :=
    (contDiffOn_dirD hu aC : ContDiffOn ℝ 1 _ D).differentiableOn one_ne_zero
  have hSU1 : DifferentiableOn ℝ (partialU D (sideS N)) D :=
    (contDiffOn_dirD hu sCD : ContDiffOn ℝ 1 _ D).differentiableOn one_ne_zero
  have hSV1 : DifferentiableOn ℝ (partialV D (sideS N)) D :=
    (contDiffOn_dirD hu sCD : ContDiffOn ℝ 1 _ D).differentiableOn one_ne_zero
  have hφUU : ∀ q ∈ D, partialU D (partialU D X.2.2) q =
      partialU D (partialU D (centreA F)) q + partialU D (partialU D (sideS N)) q :=
    fun q hq => (Calc.partialU_congr hφU hq).trans (partialU_add hu hAU1 hSU1 hq)
  have hφVV : ∀ q ∈ D, partialV D (partialV D X.2.2) q =
      partialV D (partialV D (centreA F)) q + partialV D (partialV D (sideS N)) q :=
    fun q hq => (Calc.partialV_congr hφV hq).trans (partialV_add hu hAV1 hSV1 hq)
  simp only [classUJ, mem_ofPred_eq]
  refine ⟨hr, hω, hφ, ?_, ?_, ?_, ?_, ?_⟩
  · -- r > 0 off Γ
    intro p hp
    have hρ : 0 < p.1 := lt_of_le_of_ne hp.1.1 (Ne.symm hp.2)
    rw [hfac hp.1]
    exact mul_pos hρ (hRpos p hp.1)
  · -- (ρt 1)
    intro p hp
    have hpD := hp.1
    have hρ : 0 < p.1 := lt_of_le_of_ne hpD.1 (Ne.symm hp.2)
    have hAL := aL hpD
    simp only [flatL0, hρ.ne', ↓reduceIte] at hAL
    have hSL := sEq p hpD hρ
    obtain ⟨hrU, hrV⟩ := Gt05b.gt05_factorisation_derivatives hfac hpD (hu p hpD)
      (hR1.differentiableOn one_ne_zero p hpD)
    have hRp := hRpos p hpD
    rw [hfac hpD, hrU, hrV, hφUU p hpD, hφVV p hpD, hφU hpD, hφV hpD]
    have hNp : N p = (loc4R t₀ δ X.1 p)⁻¹ *
        (-partialU D (loc4R t₀ δ X.1) p * partialU D X.2.2 p +
          partialV D (loc4R t₀ δ X.1) p * partialV D X.2.2 p) := rfl
    rw [hφU hpD, hφV hpD] at hNp
    rw [hNp] at hSL
    have hρ0 : p.1 ≠ 0 := hρ.ne'
    have hR0 : loc4R t₀ δ X.1 p ≠ 0 := hRp.ne'
    have e1 : (loc4R t₀ δ X.1 p + p.1 * partialU D (loc4R t₀ δ X.1) p) /
        (p.1 * loc4R t₀ δ X.1 p) = p.1⁻¹ + partialU D (loc4R t₀ δ X.1) p * (loc4R t₀ δ X.1 p)⁻¹ := by
      field_simp
    have e2 : (p.1 * partialV D (loc4R t₀ δ X.1) p) / (p.1 * loc4R t₀ δ X.1 p) =
        partialV D (loc4R t₀ δ X.1) p * (loc4R t₀ δ X.1 p)⁻¹ := by
      field_simp
    rw [e1, e2]
    linear_combination hAL + hSL
  · -- (ρt 2)
    intro p hp
    have hw : partialU D (partialU D X.1) p =
        partialU D (partialU D (fun q => q.1 + sideD Hr q)) p :=
      Calc.partialU_congr (fun q hq => Calc.partialU_congr h1 hq) hp
    have hv : partialV D (partialV D X.1) p =
        partialV D (partialV D (fun q => q.1 + sideD Hr q)) p :=
      Calc.partialV_congr (fun q hq => Calc.partialV_congr h1 hq) hp
    rw [hw, hv, (shift_partials hu dRc2 hp).2, dRw p hp]
    rfl
  · -- (ρt 3)
    intro p hp
    have hw : partialU D (partialU D X.2.1) p = partialU D (partialU D (sideD Hw)) p :=
      Calc.partialU_congr (fun q hq => Calc.partialU_congr h2 hq) hp
    have hv : partialV D (partialV D X.2.1) p = partialV D (partialV D (sideD Hw)) p :=
      Calc.partialV_congr (fun q hq => Calc.partialV_congr h2 hq) hp
    rw [hw, hv, dWw p hp]
    rfl
  · -- centre data
    intro p hp
    have ep : p = (0, p.2) := Prod.ext hp.2 rfl
    have ht : ((0 : ℝ), p.2) ∈ D := ep ▸ hp.1
    rw [ep]
    refine ⟨hr0 p.2 ht, ?_, ?_, ?_, ?_, ?_⟩
    · rw [Calc.partialU_congr h1 ht, (shift_partials hu dRc2 ht).1, (dR0 p.2 ht).2]
      ring
    · rw [h2 ht, (dW0 p.2 ht).1]
    · rw [Calc.partialU_congr h2 ht, (dW0 p.2 ht).2]
    · rw [h3 ht]
      dsimp only
      rw [(a0 p.2 ht).1, (s0 p.2 ht).1]
      ring
    · rw [hφU ht]
      dsimp only
      rw [(a0 p.2 ht).2, (s0 p.2 ht).2]
      ring

end CriticalCollapse.GtCt14
