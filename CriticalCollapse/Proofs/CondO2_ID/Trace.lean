module

public import CriticalCollapse.Proofs.O2Chain.PrintedSources
public import CriticalCollapse.Proofs.Riixi300.RiiXi
import CriticalCollapse.Proofs.Model2.Displays

@[expose] public section

namespace CriticalCollapse.Cond

open Set MeasureTheory Filter DoubleNull O2Chain

set_option autoImplicit false

theorem o2Id_characteristicRegion_eq_regionIIBootXi {c Λ a v : ℝ}
    (hb : uCurve c Λ v < 0) (hv : v < 0) :
    characteristicRegion c Λ a v = Riixi300.regionIIBootXi c Λ a a v := by
  ext p
  change (_ ∧ _ ∧ _ ∧ _) ↔ ((_ ∧ _ ∧ _ ∧ _) ∧ _ ∧ _ ∧ _)
  constructor
  · rintro ⟨h₁, h₂, h₃, h₄⟩
    exact ⟨⟨h₁, h₂.trans_lt hb, h₃, h₄.trans_lt hv⟩, h₁, h₂, h₄⟩
  · rintro ⟨⟨_, _, h₃, _⟩, h₁, h₂, h₄⟩
    exact ⟨h₁, h₂, h₃, h₄⟩

private theorem o2Id_logLapse_partialU {D : Set (ℝ × ℝ)} {O R Φ : ℝ × ℝ → ℝ}
    {Λ : ℝ} (hSol : IsDoubleNullSolution 2 Λ D O R Φ)
    {p : ℝ × ℝ} (hp : p ∈ D) (hR : 0 < partialV D R p) :
    partialU D (fun z => Real.log (Model2.renormLapse D O R z)) p =
      partialU D (fun z => Real.log (O z)) p -
        Λ / 2 * Model2.renormLapse D O R p * R p := by
  have hO := hSol.2.2.2.2.2.1 p hp
  have hOd := hSol.2.2.1.differentiableOn (by norm_num) p hp
  have hVreg : ContDiffOn ℝ 2 (partialV D R) D :=
    contDiffOn_partialV hSol.2.2.2.1 hSol.2.1
  have hVd := hVreg.differentiableOn (by norm_num) p hp
  have hEq : (fun z => Real.log (Model2.renormLapse D O R z)) =ᶠ[nhdsWithin p D]
      (fun z => Real.log (O z) - Real.log (partialV D R z)) := by
    filter_upwards [hOd.continuousWithinAt.eventually (Ioi_mem_nhds hO),
      hVd.continuousWithinAt.eventually (Ioi_mem_nhds hR)] with z hzO hzR
    exact Real.log_div hzO.ne' hzR.ne'
  have hLogV := partialU_eq_of_hasFDerivWithinAt
    ((Real.hasDerivAt_log hR.ne').comp_hasFDerivWithinAt p hVd.hasFDerivWithinAt)
    (hSol.2.1 p hp)
  change partialU D (fun z => Real.log (partialV D R z)) p =
    (partialV D R p)⁻¹ * partialU D (partialV D R) p at hLogV
  have hWave := ((Model2.pDoubleNullSystem_iff.mp hSol).2.2.2.2.2.2 p hp).2.1
  have hWave' : partialU D (partialV D R) p = Λ * O p * R p / 2 := by linarith
  have hPartial := congrArg (fun L : (ℝ × ℝ) →L[ℝ] ℝ => L (1, 0))
    (hEq.fderivWithin_eq_of_mem (𝕜 := ℝ) hp)
  change partialU D (fun z => Real.log (Model2.renormLapse D O R z)) p =
    partialU D (fun z => Real.log (O z) - Real.log (partialV D R z)) p at hPartial
  rw [hPartial]
  rw [partialU_sub (hSol.2.1 p hp) (hOd.log hO.ne') (hVd.log hR.ne'), hLogV, hWave']
  unfold Model2.renormLapse
  ring

/-- The printed Riccati equation for the horizontal trace of the normalized
lapse on the closed characteristic interval in RR-O2 §2. -/
theorem o2Id_traceRiccati {D : Set (ℝ × ℝ)} {O R Φ : ℝ × ℝ → ℝ}
    {c d Λ a v : ℝ} (hSol : IsDoubleNullSolution 2 Λ D O R Φ)
    (hc : 0 < c ^ 2) (hΛ : Λ < 0) (ha : a < 0) (hv : v < 0)
    (hstart : vCurve c Λ a ≤ v) (hsub : characteristicRegion c Λ a v ⊆ D)
    (hR : ∀ p ∈ characteristicRegion c Λ a v, 0 < partialV D R p) :
    let b := uCurve c Λ v
    let γ := Model2.renormLapse D O R
    let γC := fun s => γ (s, vCurve c Λ s)
    let ξ := fun s => γ (s, v) / γC s
    let q := fun s => |Λ| / 4 * |s| * γC s
    ∀ s ∈ Icc a b, HasDerivWithinAt ξ
      (ξ s * (-(d ^ 2 * (c ^ 2 + 2)) / |s| + q s * (ξ s - 1) +
        printedIPrime D O R Φ d c Λ (s, v))) (Icc a b) s := by
  intro b γ γC ξ q
  have hc' : c ≠ 0 := fun h => by simp [h] at hc
  have hb : b < 0 := Riixi300.xi_uCurve_neg_of_neg hc' hΛ hv
  have hab : a ≤ b := (o2Mj_curveOrder hc hΛ ha hv).mp hstart
  rcases eq_or_lt_of_le hab with hab | hab
  · intro s _
    rw [hab, Icc_self, hasDerivWithinAt_iff_hasFDerivWithinAt]
    exact HasFDerivWithinAt.singleton
  let T := characteristicRegion c Λ a v
  have hboot : T = Riixi300.regionIIBootXi c Λ a a v :=
    o2Id_characteristicRegion_eq_regionIIBootXi hb hv
  have hcorner : (a, v) ∈ regionII c Λ a := ⟨le_rfl, ha, hstart, hv⟩
  have hclosure : T ⊆ closure (interior D) := by
    have ht := (Riixi300.regionIIBootXi_calculus hc' hΛ hcorner hab).2
    rw [← hboot] at ht
    exact ht.trans (closure_mono (interior_mono hsub))
  have hOpos := hSol.2.2.2.2.2.1
  have hlogO : ContDiffOn ℝ 2 (fun z => Real.log (O z)) D :=
    hSol.2.2.1.log (fun z hz => (hOpos z hz).ne')
  have hlogOu := contDiffOn_partialU (n := 1) hlogO hSol.2.1
  have hVreg : ContDiffOn ℝ 2 (partialV D R) D :=
    contDiffOn_partialV hSol.2.2.2.1 hSol.2.1
  have hγ (p : ℝ × ℝ) (hp : p ∈ T) : 0 < γ p :=
    div_pos (hOpos p (hsub hp)) (hR p hp)
  let F := fun z => Real.log (γ z)
  have hF (p : ℝ × ℝ) (hp : p ∈ T) : DifferentiableWithinAt ℝ F D p := by
    have hO : DifferentiableWithinAt ℝ O D p :=
      hSol.2.2.1.differentiableOn (by norm_num) p (hsub hp)
    have hV := hVreg.differentiableOn (by norm_num) p (hsub hp)
    have hΓ : DifferentiableWithinAt ℝ γ D p := by
      change DifferentiableWithinAt ℝ (fun z => O z / partialV D R z) D p
      simp only [div_eq_mul_inv]
      exact hO.mul (hV.inv (hR p hp).ne')
    exact hΓ.log (hγ p hp).ne'
  have hvcLe (s : ℝ) (hs : s ∈ Icc a b) : vCurve c Λ s ≤ v :=
    (o2Mj_curveOrder hc hΛ (hs.2.trans_lt hb) hv).mpr hs.2
  have hline (s : ℝ) (hs : s ∈ Icc a b) : (s, v) ∈ T :=
    ⟨hs.1, hs.2, hvcLe s hs, le_rfl⟩
  have hcurve (s : ℝ) (hs : s ∈ Icc a b) : (s, vCurve c Λ s) ∈ T :=
    ⟨hs.1, hs.2, le_rfl, hvcLe s hs⟩
  intro s hs
  let p : ℝ × ℝ := (s, v)
  let cp : ℝ × ℝ := (s, vCurve c Λ s)
  let slope := (c ^ 2 + 2) * (|vCurve c Λ s| / |s|)
  have hsNeg : s < 0 := hs.2.trans_lt hb
  have hvcNeg : vCurve c Λ s < 0 := Riixi300.xi_vCurve_neg_of_neg hc' hΛ hsNeg
  have hvcDeriv : HasDerivAt (vCurve c Λ) slope s := by
    have h := Riixi300.vCurve_hasDerivAt (Λ := Λ) hc' hsNeg
    convert h using 1
    dsimp [slope]
    rw [abs_of_neg hvcNeg, Riid288.vCurve_eq hc, neg_neg,
      show c ^ 2 + 2 = (c ^ 2 + 1) + 1 by ring,
      Real.rpow_add (abs_pos.mpr hsNeg.ne), Real.rpow_one]
    field_simp [abs_ne_zero.mpr hsNeg.ne]
  have h1 : HasDerivWithinAt (fun t => F (t, v)) (partialU D F p) (Icc a b) s := by
    have h := (hF p (hline s hs)).hasFDerivWithinAt.comp_hasDerivWithinAt s
      ((hasDerivWithinAt_id s (Icc a b)).prodMk (hasDerivWithinAt_const s (Icc a b) v))
      (fun t ht => hsub (hline t ht))
    exact h
  have h2 : HasDerivWithinAt (fun t => F (t, vCurve c Λ t))
      (partialU D F cp + slope * partialV D F cp) (Icc a b) s := by
    have h := (hF cp (hcurve s hs)).hasFDerivWithinAt.comp_hasDerivWithinAt s
      ((hasDerivWithinAt_id s (Icc a b)).prodMk hvcDeriv.hasDerivWithinAt)
      (fun t ht => hsub (hcurve t ht))
    change HasDerivWithinAt _ (fderivWithin ℝ F D cp (1, slope)) _ _ at h
    rw [show ((1, slope) : ℝ × ℝ) = (1, 0) + slope • (0, 1) by simp,
      map_add, map_smul, smul_eq_mul] at h
    exact h
  have hseg (t : ℝ) (ht : t ∈ Icc (vCurve c Λ s) v) : (s, t) ∈ T :=
    ⟨hs.1, hs.2, ht.1, ht.2⟩
  have hI : printedJ3 D O Φ c Λ p =
      partialU D (fun z => Real.log (O z)) p -
        partialU D (fun z => Real.log (O z)) cp := by
    rw [← XiOde.integrate_partialV (hvcLe s hs) hSol.2.1 hlogOu
      (fun t ht => hsub (hseg t ht))]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le (hvcLe s hs)] at ht
    have hz := hseg t ht
    have hw := ((Model2.pDoubleNullSystem_iff.mp hSol).2.2.2.2.2.2 (s, t) (hsub hz)).2.2.1
    change printedSourceDensity D O Φ Λ (s, t) =
      partialV D (partialU D (fun z => Real.log (O z))) (s, t)
    rw [← partialU_partialV_comm hlogO hSol.2.1 (hsub hz) (hclosure hz)]
    unfold printedSourceDensity
    linarith only [hw]
  have hξEq : EqOn (fun t => Real.exp (F (t, v) - F (t, vCurve c Λ t))) ξ (Icc a b) := by
    intro t ht
    change Real.exp (Real.log (γ (t, v)) - Real.log (γ (t, vCurve c Λ t))) = ξ t
    rw [← Real.log_div (hγ _ (hline t ht)).ne' (hγ _ (hcurve t ht)).ne',
      Real.exp_log (div_pos (hγ _ (hline t ht)) (hγ _ (hcurve t ht)))]
  have hξD := ((h1.sub h2).exp).congr (fun t ht => (hξEq ht).symm) (hξEq hs).symm
  change HasDerivWithinAt ξ (Real.exp (F (s, v) - F (s, vCurve c Λ s)) *
    (partialU D F p - (partialU D F cp + slope * partialV D F cp))) (Icc a b) s at hξD
  have hξAt : Real.exp (F (s, v) - F (s, vCurve c Λ s)) = ξ s := hξEq hs
  rw [hξAt] at hξD
  have hU : partialU D F p - (partialU D F cp + slope * partialV D F cp) =
      -(d ^ 2 * (c ^ 2 + 2)) / |s| + q s * (ξ s - 1) + printedIPrime D O R Φ d c Λ p := by
    rw [o2Id_logLapse_partialU hSol (hsub (hline s hs)) (hR _ (hline s hs)),
      o2Id_logLapse_partialU hSol (hsub (hcurve s hs)) (hR _ (hcurve s hs))]
    unfold printedIPrime printedJ1 boundaryJ2
    rw [hI]
    dsimp [p, cp, slope, q, ξ, γC, γ, F]
    rw [abs_of_neg hΛ]
    have hγCne : Model2.renormLapse D O R (s, vCurve c Λ s) ≠ 0 :=
      (hγ _ (hcurve s hs)).ne'
    field_simp [hγCne, abs_ne_zero.mpr hsNeg.ne, abs_ne_zero.mpr hvcNeg.ne]
    ring
  rw [hU] at hξD
  exact hξD

end CriticalCollapse.Cond
