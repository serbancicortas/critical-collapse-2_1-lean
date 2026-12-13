module

public import CriticalCollapse.Proofs.GtCt14c.Norm

/-!
# GT-CT-14: the starting point `X⁽⁰⁾ ∈ 𝔅(M̄)` (LOCEX-CLOSE C3)

 §§1.4, 2.4 ( C3): before Banach, the ball is nonempty, with the
explicit element `X⁽⁰⁾ = (ρ + |Λ|ρ³/3, D[(∂_t A[F])² + 2|Λ|], A[F])`. Its radius is `C³`, its
lapse and scalar components are `C²`, it has the Γ-values of the ball, and it obeys the ball
bounds as soon as `M̄ ≥ 4(1 + |Λ| + ‖F‖²_{C²})` and `δ ≤ 1`.
-/

@[expose] public section

namespace CriticalCollapse.GtCt14

open Set Filter Topology Abel Loc4 Loc4b S0R Flat

/-- Partials of a function of `ρ` alone. -/
theorem pd_radial {D : Set (ℝ × ℝ)} (hu : UniqueDiffOn ℝ D) {c c' : ℝ → ℝ}
    (hc : ∀ x, HasDerivAt c (c' x) x) (d : Bool) :
    EqOn (pd D d (fun q => c q.1)) (fun q => if d then c' q.1 else 0) D := by
  intro p hp
  have hF : HasFDerivAt (fun q : ℝ × ℝ => c q.1)
      ((c' p.1) • ContinuousLinearMap.fst ℝ ℝ ℝ) p := by
    simpa [ContinuousLinearMap.smulRight, Function.comp_def] using
      (hc p.1).comp_hasFDerivAt p (hasFDerivAt_fst (p := p))
  have h := hF.hasFDerivWithinAt.fderivWithin (hu p hp)
  cases d <;> simp [pd, partialU, partialV, h]

theorem hasDerivAt_ite (d : Bool) {c c' : ℝ → ℝ} (hc : ∀ x, HasDerivAt c (c' x) x) :
    ∀ x, HasDerivAt (fun x => if d then c x else 0) (if d then c' x else 0) x := by
  intro x
  cases d
  · simpa using hasDerivAt_const x (0 : ℝ)
  · simpa using hc x

/-- The radius of `X⁽⁰⁾`: `ρ + |Λ|ρ³/3`. -/
noncomputable def startRadius (Λ : ℝ) (p : ℝ × ℝ) : ℝ := p.1 + |Λ| * p.1 ^ 3 / 3

/-- The lapse source of `X⁽⁰⁾`: `(∂_t A[F])² + 2|Λ|`. -/
noncomputable def startLapseSource (Λ t₀ δ : ℝ) (F : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  partialV (deltaJ t₀ δ) (centreA F) p ^ 2 + 2 * |Λ|

/-- The starting point `X⁽⁰⁾ = (ρ + |Λ|ρ³/3, D[(∂_t A[F])² + 2|Λ|], A[F])` of LOCEX-CLOSE C3. -/
noncomputable def startTriple (Λ t₀ δ : ℝ) (F : ℝ → ℝ) : Triple :=
  (startRadius Λ, sideD (startLapseSource Λ t₀ δ F), centreA F)

theorem startRadius_pd3 {Λ : ℝ} {D : Set (ℝ × ℝ)} (hu : UniqueDiffOn ℝ D) {p : ℝ × ℝ}
    (hp : p ∈ D) (d₁ d₂ d₃ : Bool) :
    pd D d₁ (pd D d₂ (pd D d₃ (startRadius Λ))) p =
      if d₁ then (if d₂ then (if d₃ then 2 * |Λ| else 0) else 0) else 0 := by
  have h0 : ∀ x, HasDerivAt (fun x : ℝ => x + |Λ| * x ^ 3 / 3) (1 + |Λ| * x ^ 2) x := by
    intro x
    exact ((hasDerivAt_id' x).add (((hasDerivAt_pow 3 x).const_mul |Λ|).div_const 3)).congr_deriv
      (by push_cast; ring)
  have h1 : ∀ x, HasDerivAt (fun x : ℝ => 1 + |Λ| * x ^ 2) (2 * |Λ| * x) x := by
    intro x
    exact (((hasDerivAt_pow 2 x).const_mul |Λ|).const_add 1).congr_deriv (by push_cast; ring)
  have h2 : ∀ x, HasDerivAt (fun x : ℝ => 2 * |Λ| * x) (2 * |Λ|) x := by
    intro x
    simpa using (hasDerivAt_id x).const_mul (2 * |Λ|)
  have h3 : ∀ x, HasDerivAt (fun _ : ℝ => 2 * |Λ|) 0 x := fun x => hasDerivAt_const x _
  have e1 := pd_radial hu h0 d₃
  have e2 : EqOn (pd D d₂ (pd D d₃ (startRadius Λ)))
      (fun q => if d₂ then (if d₃ then 2 * |Λ| * q.1 else 0) else 0) D := by
    refine (pd_congr d₂ e1).trans ?_
    have := pd_radial hu (hasDerivAt_ite d₃ h1) d₂
    exact this
  have e3 : EqOn (pd D d₁ (pd D d₂ (pd D d₃ (startRadius Λ))))
      (fun q => if d₁ then (if d₂ then (if d₃ then 2 * |Λ| else 0) else 0) else 0) D := by
    refine (pd_congr d₁ e2).trans ?_
    have h := pd_radial (D := D) hu (hasDerivAt_ite d₂ (hasDerivAt_ite d₃ h2)) d₁
    exact h
  exact e3 hp

theorem startRadius_jets {Λ : ℝ} {D : Set (ℝ × ℝ)} (hu : UniqueDiffOn ℝ D) {p : ℝ × ℝ}
    (hp : p ∈ D) :
    partialU D (startRadius Λ) p = 1 + |Λ| * p.1 ^ 2 ∧
    partialU D (partialU D (startRadius Λ)) p = 2 * |Λ| * p.1 := by
  have h0 : ∀ x, HasDerivAt (fun x : ℝ => x + |Λ| * x ^ 3 / 3) (1 + |Λ| * x ^ 2) x := by
    intro x
    exact ((hasDerivAt_id' x).add (((hasDerivAt_pow 3 x).const_mul |Λ|).div_const 3)).congr_deriv
      (by push_cast; ring)
  have h1 : ∀ x, HasDerivAt (fun x : ℝ => 1 + |Λ| * x ^ 2) (2 * |Λ| * x) x := by
    intro x
    exact (((hasDerivAt_pow 2 x).const_mul |Λ|).const_add 1).congr_deriv (by push_cast; ring)
  have e1 : EqOn (pd D true (startRadius Λ)) (fun q => if true then 1 + |Λ| * q.1 ^ 2 else 0) D :=
    pd_radial hu h0 true
  refine ⟨by simpa [pd] using e1 hp, ?_⟩
  have e2 : EqOn (pd D true (pd D true (startRadius Λ)))
      (fun q => if true then (if true then 2 * |Λ| * q.1 else 0) else 0) D :=
    (pd_congr (D := D) true e1).trans (pd_radial hu (hasDerivAt_ite true h1) true)
  simpa [pd] using e2 hp

/-- `∂(f² + c) = 2 f ∂f` within `D`. -/
theorem pd_sq_add_const {D : Set (ℝ × ℝ)} (hu : UniqueDiffOn ℝ D) {f : ℝ × ℝ → ℝ}
    (hf : DifferentiableOn ℝ f D) (c : ℝ) (d : Bool) {p : ℝ × ℝ} (hp : p ∈ D) :
    pd D d (fun q => f q ^ 2 + c) p = 2 * f p * pd D d f p := by
  have h := ((hf p hp).hasFDerivWithinAt.pow 2).add_const c
  have h' := h.fderivWithin (hu p hp)
  have hf' := (hf p hp).hasFDerivWithinAt.fderivWithin (hu p hp)
  cases d <;> simp [pd, partialU, partialV, h']

/-- LOCEX-CLOSE C3: `X⁽⁰⁾ ∈ 𝔅(M̄)` for `M̄ ≥ 4(1 + |Λ| + ‖F‖²_{C²})` and `0 < δ ≤ 1`. -/
theorem startTriple_mem {Λ t₀ δ M : ℝ} {F : ℝ → ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hF : ContDiffOn ℝ 2 F (Icc t₀ (t₀ + δ)))
    (hM : 4 * (1 + |Λ| + fC2Norm t₀ δ F ^ 2) ≤ M) :
    startTriple Λ t₀ δ F ∈ gtCt14Ball Λ t₀ δ F M := by
  set D := deltaJ t₀ δ with hD
  have hu : UniqueDiffOn ℝ D := uniqueDiffOn_deltaJ t₀ hδ
  obtain ⟨hA, hA0, -⟩ := centreA_props hδ hF
  set K := fC2Norm t₀ δ F with hK
  have hK0 : 0 ≤ K := fC2Norm_nonneg t₀ δ F
  have hΛ := abs_nonneg Λ
  -- the lapse source
  set H := startLapseSource Λ t₀ δ F with hHdef
  have hV1 : ContDiffOn ℝ 1 (partialV D (centreA F)) D := Calc.contDiffOn_partialV hu hA
  have hH : ContDiffOn ℝ 1 H D := (hV1.pow 2).add contDiffOn_const
  obtain ⟨dC, -, d0, -, d2⟩ := gtCtD1_kge1 t₀ hδ 0 (H := H) (by exact_mod_cast hH)
  have hVb : ∀ q ∈ D, |partialV D (centreA F) q| ≤ K := fun q hq =>
    centreA_pd_le hδ hF false hq
  have hHb : ∀ q ∈ D, |H q| ≤ K ^ 2 + 2 * |Λ| := by
    intro q hq
    have h1 := hVb q hq
    have h2 : partialV D (centreA F) q ^ 2 ≤ K ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    have h3 : 0 ≤ H q := by simp only [hHdef, startLapseSource]; positivity
    rw [abs_of_nonneg h3]
    simp only [hHdef, startLapseSource]
    linarith
  have hH1b : ∀ q ∈ D, |partialU D H q| ≤ 2 * K ^ 2 ∧ |partialV D H q| ≤ 2 * K ^ 2 := by
    intro q hq
    have hd : DifferentiableOn ℝ (partialV D (centreA F)) D :=
      hV1.differentiableOn one_ne_zero
    have key : ∀ d : Bool, |pd D d H q| ≤ 2 * K ^ 2 := by
      intro d
      have e := pd_sq_add_const hu hd (2 * |Λ|) d hq
      change |pd D d (fun q => partialV D (centreA F) q ^ 2 + 2 * |Λ|) q| ≤ _
      rw [e, abs_mul, abs_mul]
      have h1 := hVb q hq
      have h2 : |pd D d (partialV D (centreA F)) q| ≤ K := centreA_pd2_le hδ hF d false hq
      have : |(2 : ℝ)| = 2 := abs_two
      rw [this]
      calc 2 * |partialV D (centreA F) q| * |pd D d (partialV D (centreA F)) q|
          ≤ 2 * K * K := by gcongr
        _ = 2 * K ^ 2 := by ring
    exact ⟨key true, key false⟩
  simp only [gtCt14Ball, mem_ofPred_eq, startTriple]
  refine ⟨⟨?_, by exact_mod_cast dC, hA⟩, ?_, ?_, ?_, ?_⟩
  · -- the radius is a polynomial
    have : ContDiff ℝ 3 (startRadius Λ) := by
      unfold startRadius; fun_prop
    exact this.contDiffOn
  · intro t ht
    obtain ⟨r1, r2⟩ := startRadius_jets (Λ := Λ) hu ht
    have r3 := startRadius_pd3 (Λ := Λ) hu ht true true true
    simp only [pd, ite_true] at r3
    refine ⟨by simp [startRadius], by simpa using r1, by simpa using r2, r3, (d0 t ht).1,
      (d0 t ht).2, ?_, (hA0 t ht).1, (hA0 t ht).2, rfl⟩
    exact d2 t ht
  · intro p hp d₁ d₂ d₃
    rw [startRadius_pd3 hu hp]
    have : 2 * |Λ| ≤ M := by nlinarith
    cases d₁ <;> cases d₂ <;> cases d₃ <;> simp <;> linarith
  · intro p hp d₁ d₂
    have h2 := gtCtD1_secondOrderBound t₀ hδ 0 (H := H) (by exact_mod_cast hH) hHb hH1b hp
    have hρ : p.1 * (2 * K ^ 2) ≤ K ^ 2 := by
      have : p.1 ≤ 1 / 2 := by linarith [hp.2.1]
      nlinarith [hp.1, sq_nonneg K]
    have hfin : K ^ 2 + 2 * |Λ| + p.1 * (2 * K ^ 2) ≤ M := by nlinarith
    cases d₁ <;> cases d₂ <;> simp only [pd, Bool.false_eq_true, ite_true, ite_false]
    · exact h2.2.2.2.trans hfin
    · exact h2.2.1.trans hfin
    · exact h2.2.2.1.trans hfin
    · exact h2.1.trans hfin
  · intro p hp d₁ d₂
    simp

end CriticalCollapse.GtCt14
