module

public import CriticalCollapse.Proofs.BondiS210.Main

@[expose] public section

namespace CriticalCollapse.Mgw281

open Set Mg155 Cont180 BondiS210

/-- Graph node MG-W3V, clause (iii) (MASS-GAP L1107, L1126): gamma-bar
is C² within the Bondi image of the positive past set. -/
theorem mgW3vGammaBarC2 {k : ℕ} {Λ R : ℝ} {φd : ℝ → ℝ}
    {D P : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (h : IsDevelopment k Λ R φd D Ω2 r φ)
    (hP : P ⊆ D)
    (hpast : ∀ p ∈ P, ∀ q ∈ domainOfDependence R, q.1 ≤ p.1 → q.2 ≤ p.2 → q ∈ P)
    (hv : ∀ q ∈ P, 0 < partialV D r q)
    (hSU : UniqueDiffOn ℝ (P \ centerLine)) :
    ContDiffOn ℝ 2 (bondiGamBar D r (P \ centerLine))
      (bondiImage D r (P \ centerLine)) := by
  obtain ⟨_, _, _, _, hcd, _, _⟩ := bondi_ctx hΛ h hSU hP hpast hv
  have hs := h.2.2.2.2.2.1
  have hk2 : (2 : WithTop ℕ∞) ≤ k := by exact_mod_cast hs.1
  have hr3 : ContDiffOn ℝ 3 r D := hs.2.2.2.1.of_le
    (by exact_mod_cast (show 3 ≤ k + 1 by have := hs.1; omega))
  have hUD := (DoubleNull.contDiffOn_partialU (n := 2) hr3 hs.2.1).mono
    (show P \ centerLine ⊆ D from fun q hq => hP hq.1)
  have hc2 : ContDiffOn ℝ 2 (bondiC D r) (P \ centerLine) :=
    (bondiC_contDiffOn h hP hpast).of_le hk2
  have hγb : ContDiffOn ℝ 2 (bondiGammabarB D r) (P \ centerLine) :=
    (contDiffOn_const.mul hUD).div hc2 (fun q hq => (hcd q hq).2.ne')
  exact bondiPullback_contDiffOn (n := 2) hΛ h hP hpast hv
    (by have := hs.1; omega) hγb

/-- Graph node MG-W3V, clause (iii) (MASS-GAP L1048, L1115): the two
radial derivatives of `Y = w - γ̄ X / 2` exist and the second is continuous.
This is the parent clause beyond the landed Bondi step's continuity of Y.
 supplies unique derivatives; all derivatives use the Bondi image. -/
theorem mgW3vBondiSecondY {k : ℕ} {Λ R : ℝ} {φd : ℝ → ℝ}
    {D P : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (h : IsDevelopment k Λ R φd D Ω2 r φ)
    (hf : ContDiffOn ℝ 3 φd (Icc 0 R)) (hP : P ⊆ D)
    (hpast : ∀ p ∈ P, ∀ q ∈ domainOfDependence R, q.1 ≤ p.1 → q.2 ≤ p.2 → q ∈ P)
    (hv : ∀ q ∈ P, 0 < partialV D r q)
    (hSU : UniqueDiffOn ℝ (P \ centerLine)) :
    let U := bondiImage D r (P \ centerLine)
    let Y := bondiY D r φ (P \ centerLine)
    DifferentiableOn ℝ Y U ∧ DifferentiableOn ℝ (partialV U Y) U ∧
      ContinuousOn (partialV U (partialV U Y)) U := by
  let U := bondiImage D r (P \ centerLine)
  let X := bondiX D r φ (P \ centerLine)
  let w := bondiW D r φ (P \ centerLine)
  let g := bondiGamBar D r (P \ centerLine)
  let Y := bondiY D r φ (P \ centerLine)
  have hu : UniqueDiffOn ℝ U := bondiImage_uniqueDiffOn hΛ h hSU hP hpast hv
  obtain ⟨_, _, hXr, _, _, hwr, _, hXu, hwu, _, _, _⟩ :=
    mgW3vBondiForms hΛ h hf hP hpast hv hSU
  have hXrd : DifferentiableOn ℝ (partialV U X) U := hXr.1
  have hwrd : DifferentiableOn ℝ (partialV U w) U := hwr.1
  have hXr1 : ContDiffOn ℝ 1 (partialV U X) U := by
    simpa using SmallSet2.loc4S_contDiffOn_of_partials hu hXrd 0
      (contDiffOn_zero.2 hXu) (contDiffOn_zero.2 hXr.2)
  have hwr1 : ContDiffOn ℝ 1 (partialV U w) U := by
    simpa using SmallSet2.loc4S_contDiffOn_of_partials hu hwrd 0
      (contDiffOn_zero.2 hwu) (contDiffOn_zero.2 hwr.2)
  have hs := h.2.2.2.2.2.1
  have hφ2 : ContDiffOn ℝ 2 φ D := hs.2.2.2.2.1.of_le (by exact_mod_cast hs.1)
  have hB2 : ContDiffOn ℝ 2 (bondiPullback D r (P \ centerLine) φ) U :=
    bondiPullback_contDiffOn (n := 2) hΛ h hP hpast hv
      (by have := hs.1; omega) (hφ2.mono (fun q hq => hP hq.1))
  have hX1 : ContDiffOn ℝ 1 X U := DoubleNull.contDiffOn_partialV (n := 1) hB2 hu
  have hw1 : ContDiffOn ℝ 1 w U := DoubleNull.contDiffOn_partialU (n := 1) hB2 hu
  have hg2 : ContDiffOn ℝ 2 g U := mgW3vGammaBarC2 hΛ h hP hpast hv hSU
  have hg1 : ContDiffOn ℝ 1 g U := hg2.of_le (by norm_num)
  have hgr1 : ContDiffOn ℝ 1 (partialV U g) U :=
    DoubleNull.contDiffOn_partialV (n := 1) hg2 hu
  have hY1 : ContDiffOn ℝ 1 Y U :=
    hw1.sub ((contDiffOn_const.mul hg1).mul hX1)
  let F : ℝ × ℝ → ℝ := fun q => partialV U w q -
    (1 / 2 * partialV U g q * X q + 1 / 2 * g q * partialV U X q)
  have hF1 : ContDiffOn ℝ 1 F U :=
    hwr1.sub (((contDiffOn_const.mul hgr1).mul hX1).add
      ((contDiffOn_const.mul hg1).mul hXr1))
  have hYF : EqOn (partialV U Y) F U := by
    intro q hq
    have dw := hw1.differentiableOn (by norm_num) q hq
    have dg := hg1.differentiableOn (by norm_num) q hq
    have dX := hX1.differentiableOn (by norm_num) q hq
    change partialV U (fun q => w q - 1 / 2 * g q * X q) q = F q
    rw [DoubleNull.partialV_sub (f := w) (g := fun q => 1 / 2 * g q * X q)
        (hu q hq) dw ((dg.const_mul (1 / 2 : ℝ)).mul dX),
      DoubleNull.partialV_mul (f := fun q => 1 / 2 * g q) (g := X)
        (hu q hq) (dg.const_mul (1 / 2 : ℝ)) dX,
      Mixed204.partialV_const_mul' (hu q hq) dg]
  have hYr1 : ContDiffOn ℝ 1 (partialV U Y) U := hF1.congr hYF
  exact ⟨hY1.differentiableOn (by norm_num), hYr1.differentiableOn (by norm_num),
    (DoubleNull.contDiffOn_partialV (n := 0) (by simpa using hYr1) hu).continuousOn⟩

end CriticalCollapse.Mgw281
