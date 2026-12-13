module

public import Mathlib
public import CriticalCollapse.Model.IsDoubleNullSolution
public import CriticalCollapse.Section2.HasCenterData
public import CriticalCollapse.Section3.PhiCenterLog
public import CriticalCollapse.Section3.RegionI
public import CriticalCollapse.Section4.RegionII
public import CriticalCollapse.Section4.RegionIIV
public import CriticalCollapse.Section4.RegionIIRect
public import CriticalCollapse.Section4.CoordV
public import CriticalCollapse.Section4.CurveC
public import CriticalCollapse.Section4.VCurve
public import CriticalCollapse.Section4.UCurve
public import CriticalCollapse.Section4.PhiA
public import CriticalCollapse.Section4.HasCurveCData
public import CriticalCollapse.Proofs.DoubleNull.Calculus
public import CriticalCollapse.Proofs.Energy2.UCVC
public import CriticalCollapse.Proofs.SmallB151.RegionIICurves
public import CriticalCollapse.Proofs.SmallB151.RegionIIGeom
public import CriticalCollapse.Proofs.SmallB151.RegionIIInst
public import CriticalCollapse.Proofs.SmallB151.RegionIIEnergy
public import CriticalCollapse.Proofs.Riid288.Main

@[expose] public section

namespace CriticalCollapse.Eiib299

open Set

/-!
# Boundary terms on `𝒞` for `∂_V ψ` and `∂_u ψ` in Region II

Graph nodes:
* `P:energy-estimates-ii-proposition#boundary-term-dV-psi-on-C` (`main-2026-12-04.tex` L.1512–1519)
* `P:energy-estimates-ii-proposition#boundary-term-du-psi-on-C` (`main-2026-12-04.tex` L.1522–1528)
-/

section Exponents

/-- Exponent bookkeeping for `|∂_V ψ|(u_𝒞(V), V)` (`main-2026-12-04.tex` L.1513–1516):
`(2n - 1) + 2n ((3/2 - α)/(c² + 2) - 1/2) = n (4n - 1) / (6n - 1)`. -/
lemma dV_psi_curveC_exponent {n : ℕ} (hn : 4 ≤ n) {c : ℝ}
    (hcn : c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n)) :
    (2 * (n : ℝ) - 1) +
        2 * (n : ℝ) * ((3 / 2 - alphaC c) / (c ^ 2 + 2) - 1 / 2) =
      (n : ℝ) * (4 * (n : ℝ) - 1) / (6 * (n : ℝ) - 1) := by
  have hn4 : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (n : ℝ) ≠ 0 := by linarith
  have h6 : 6 * (n : ℝ) - 1 ≠ 0 := by linarith
  have hden : c ^ 2 + 2 = (6 * (n : ℝ) - 1) / (2 * n) := by
    rw [hcn]
    field_simp [hn0]
    ring
  have hnum : 3 / 2 - alphaC c = (-2 * (n : ℝ) ^ 2 + 6 * n - 1) / (4 * (n : ℝ) ^ 2) := by
    unfold alphaC
    rw [hcn]
    field_simp [hn0]
    ring
  have hrat : (3 / 2 - alphaC c) / (c ^ 2 + 2) =
      (-2 * (n : ℝ) ^ 2 + 6 * n - 1) / (2 * n * (6 * n - 1)) := by
    rw [hnum, hden, div_div]
    congr 1
    field_simp [hn0]
    ring
  have hmul : 2 * (n : ℝ) * ((3 / 2 - alphaC c) / (c ^ 2 + 2)) =
      (-2 * (n : ℝ) ^ 2 + 6 * n - 1) / (6 * n - 1) := by
    rw [hrat, eq_div_iff h6]
    have h2n6 : (2 * (n : ℝ) * (6 * (n : ℝ) - 1)) ≠ 0 := mul_ne_zero (by linarith) h6
    calc 2 * (n : ℝ) * ((-2 * (n : ℝ) ^ 2 + 6 * (n : ℝ) - 1) / (2 * (n : ℝ) * (6 * (n : ℝ) - 1))) * (6 * (n : ℝ) - 1)
        = (-2 * (n : ℝ) ^ 2 + 6 * (n : ℝ) - 1) * ((2 * (n : ℝ) * (6 * (n : ℝ) - 1)) / (2 * (n : ℝ) * (6 * (n : ℝ) - 1))) := by ring
      _ = -2 * (n : ℝ) ^ 2 + 6 * (n : ℝ) - 1 := by rw [div_self h2n6, mul_one]
  have hlin : (2 * (n : ℝ) - 1) + 2 * (n : ℝ) * ((3 / 2 - alphaC c) / (c ^ 2 + 2) - 1 / 2) =
      ((n : ℝ) - 1) + 2 * (n : ℝ) * ((3 / 2 - alphaC c) / (c ^ 2 + 2)) := by ring
  rw [hlin, hmul, add_div' _ _ _ h6]
  congr 1
  ring

/-- Exponent bookkeeping for `∫_{V_𝒞(u)}^V (∂_V ψ)²(u_𝒞(V'), V') dV'` (`main-2026-12-04.tex`
L.1516–1519): `(2 * n(4n - 1)/(6n - 1) + 1) * (2 - α) = 2 + (4n - 1)/(4n²)`. -/
lemma dV_psi_integral_exponent {n : ℕ} (hn : 4 ≤ n) {c : ℝ}
    (hcn : c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n)) :
    (2 * ((n : ℝ) * (4 * (n : ℝ) - 1) / (6 * (n : ℝ) - 1)) + 1) * (2 - alphaC c) =
      2 + (4 * (n : ℝ) - 1) / (4 * (n : ℝ) ^ 2) := by
  have hn4 : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (n : ℝ) ≠ 0 := by linarith
  have h6 : 6 * (n : ℝ) - 1 ≠ 0 := by linarith
  have hα : 2 - alphaC c = (6 * (n : ℝ) - 1) / (4 * (n : ℝ) ^ 2) := by
    unfold alphaC
    exact Energy2.two_sub_alpha_eq n (by omega) c hcn
  have hsum : 2 * ((n : ℝ) * (4 * (n : ℝ) - 1) / (6 * (n : ℝ) - 1)) + 1 =
      (8 * (n : ℝ) ^ 2 + 4 * n - 1) / (6 * (n : ℝ) - 1) := by
    rw [eq_div_iff h6]
    calc (2 * ((n : ℝ) * (4 * (n : ℝ) - 1) / (6 * (n : ℝ) - 1)) + 1) * (6 * (n : ℝ) - 1)
        = 2 * (n : ℝ) * (4 * (n : ℝ) - 1) * ((6 * (n : ℝ) - 1) / (6 * (n : ℝ) - 1)) + (6 * (n : ℝ) - 1) := by ring
      _ = 2 * (n : ℝ) * (4 * (n : ℝ) - 1) + (6 * (n : ℝ) - 1) := by rw [div_self h6, mul_one]
      _ = 8 * (n : ℝ) ^ 2 + 4 * n - 1 := by ring
  rw [hα, hsum, div_mul_div_cancel₀ h6]
  rw [eq_comm, add_div' _ _ _ (by positivity)]
  congr 1
  ring

/-- Exponent bookkeeping for `∫_u^{u_𝒞(V)} |u'|^{c²} (∂_u ψ)²(u', V_𝒞(u')) du'`
(`main-2026-12-04.tex` L.1528): `3 + c² - 2α = (5n - 1)/(2n²)`. -/
lemma du_psi_integral_exponent {n : ℕ} (hn : 4 ≤ n) {c : ℝ}
    (hcn : c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n)) :
    3 + c ^ 2 - 2 * alphaC c = (5 * (n : ℝ) - 1) / (2 * (n : ℝ) ^ 2) := by
  have hn4 : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (n : ℝ) ≠ 0 := by linarith
  unfold alphaC
  rw [hcn]
  field_simp [hn0]
  ring

/-- Positivity of the `∂_V ψ` curve exponent `n (4n - 1) / (6n - 1)` for `n ≥ 4`. -/
lemma dV_psi_curveC_exponent_pos {n : ℕ} (hn : 4 ≤ n) :
    0 < (n : ℝ) * (4 * (n : ℝ) - 1) / (6 * (n : ℝ) - 1) := by
  have hn4 : (4 : ℝ) ≤ n := by exact_mod_cast hn
  exact div_pos (mul_pos (by linarith) (by linarith)) (by linarith)

/-- Positivity of the `∂_u ψ` integral exponent `(5n - 1)/(2n²)` for `n ≥ 4`. -/
lemma du_psi_integral_exponent_pos {n : ℕ} (hn : 4 ≤ n) :
    0 < (5 * (n : ℝ) - 1) / (2 * (n : ℝ) ^ 2) := by
  have hn4 : (4 : ℝ) ≤ n := by exact_mod_cast hn
  exact div_pos (by linarith) (by positivity)

/-- Comparison of exponents on `𝒞`: `-(c² + 3)/2 ≤ 1 - α` when `3/4 ≤ c² < 1`. -/
lemma neg_half_csq_add_three_le_one_sub_alpha {c : ℝ} (hc1 : 3 / 4 ≤ c ^ 2) (hc2 : c ^ 2 < 1) :
    -(c ^ 2 + 3) / 2 ≤ 1 - alphaC c := by
  unfold alphaC
  nlinarith

/-- Canonical parameter range `3/4 ≤ c² < 1` from `c² = (2n - 1)/(2n)` and `n ≥ 4`. -/
lemma csq_bounds_of_eq {n : ℕ} (hn : 4 ≤ n) {c : ℝ}
    (hcn : c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n)) :
    3 / 4 ≤ c ^ 2 ∧ c ^ 2 < 1 ∧ 0 < c ^ 2 ∧ |c| ≤ 1 := by
  have hn4 : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hc1 : 3 / 4 ≤ c ^ 2 := by
    rw [hcn, le_div_iff₀ (by positivity)]
    linarith
  have hc2 : c ^ 2 < 1 := by
    rw [hcn, div_lt_one (by positivity)]
    linarith
  have hc0 : 0 < c ^ 2 := by linarith
  have hcabs : |c| ≤ 1 := by
    rw [← sq_abs] at hc2
    nlinarith [abs_nonneg c]
  exact ⟨hc1, hc2, hc0, hcabs⟩

end Exponents

section GeometryAndChainRule

/-- Coordinate transformation `(u, V) ↦ (u, -|V|^{2n})` between `(u, V)` and `(u, v)` charts
(`main-2026-12-04.tex` L.1411, L.1488). -/
noncomputable def chartW (n : ℕ) (q : ℝ × ℝ) : ℝ × ℝ :=
  (q.1, -|q.2| ^ (2 * n))

lemma chartW_mapsTo_regionII {n : ℕ} (hn : 1 ≤ n) (c Λ uIn u V : ℝ) :
    MapsTo (chartW n) (regionIIRect n c Λ uIn u V) (regionII c Λ uIn) := by
  intro q hq
  have hqV : q ∈ regionIIV n c Λ uIn := hq.1
  rcases hqV with ⟨p, hp, rfl⟩
  have hp2 : p.2 ≤ 0 := hp.2.2.2.le
  simpa [chartW, SmallB151.negPow_coordV hn hp2] using hp

lemma mem_curveC_of_V_interval {n : ℕ} (hn : 4 ≤ n) {c : ℝ}
    (hcn : c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n)) {Λ : ℝ} (hΛ : Λ < 0)
    {uIn u V V' : ℝ} (hp : (u, V) ∈ regionIIV n c Λ uIn)
    (hV'1 : coordV n (vCurve c Λ u) ≤ V') (hV'2 : V' ≤ V) :
    (uCurve c Λ (-|V'| ^ (2 * n)), -|V'| ^ (2 * n)) ∈ curveC c Λ uIn := by
  have hn1 : 1 ≤ n := by omega
  have hc0 : 0 < c ^ 2 := (csq_bounds_of_eq hn hcn).2.2.1
  obtain ⟨huIn, hu0, _, hV0⟩ := (SmallB151.regionIIV_iff hn1 c Λ uIn (u, V)).1 hp
  have hV'0 : V' < 0 := lt_of_le_of_lt hV'2 hV0
  have hv'0 : -|V'| ^ (2 * n) < 0 := neg_neg_of_pos (pow_pos (abs_pos.mpr hV'0.ne) _)
  have hVCuC : coordV n (vCurve c Λ (uCurve c Λ (-|V'| ^ (2 * n)))) = V' :=
    SmallB151.VC_uC n hn1 hc0.ne' hΛ.ne hV'0.le
  have hsm := SmallB151.VC_strictMonoOn hn hcn hΛ
  have huCnonpos : uCurve c Λ (-|V'| ^ (2 * n)) ≤ 0 := SmallB151.uCurve_nonpos c Λ _
  have huCneg : uCurve c Λ (-|V'| ^ (2 * n)) < 0 := SmallB151.uCurve_neg hΛ.ne hv'0.ne
  have hle : u ≤ uCurve c Λ (-|V'| ^ (2 * n)) := by
    rw [← hsm.le_iff_le hu0.le huCnonpos, hVCuC]
    exact hV'1
  refine Riid288.mem_curveC_iff_vCurve.2 ⟨⟨huIn.trans hle, huCneg⟩, ?_⟩
  exact (SmallB151.vCurve_uCurve hc0.ne' hΛ.ne hv'0.le).symm

lemma mem_curveC_of_u_interval {n : ℕ} (hn : 4 ≤ n) {c Λ uIn u V u' : ℝ} (hΛ : Λ < 0)
    (hp : (u, V) ∈ regionIIV n c Λ uIn)
    (hu'1 : u ≤ u') (hu'2 : u' ≤ uCurve c Λ (-|V| ^ (2 * n))) :
    (u', vCurve c Λ u') ∈ curveC c Λ uIn := by
  have hn1 : 1 ≤ n := by omega
  obtain ⟨huIn, _, _, hV0⟩ := (SmallB151.regionIIV_iff hn1 c Λ uIn (u, V)).1 hp
  have hv0 : -|V| ^ (2 * n) < 0 := neg_neg_of_pos (pow_pos (abs_pos.mpr hV0.ne) _)
  have huCneg : uCurve c Λ (-|V| ^ (2 * n)) < 0 := SmallB151.uCurve_neg hΛ.ne hv0.ne
  exact Riid288.mem_curveC_iff_vCurve.2 ⟨⟨huIn.trans hu'1, lt_of_le_of_lt hu'2 huCneg⟩, rfl⟩

lemma chartW_on_curveC_VC {n : ℕ} (hn : 1 ≤ n) (c Λ u' : ℝ) :
    chartW n (u', coordV n (vCurve c Λ u')) = (u', vCurve c Λ u') := by
  simp [chartW, SmallB151.negPow_coordV hn (SmallB151.vCurve_nonpos c Λ u')]

lemma partialU_union_eq_regionI {RI Dv : Set (ℝ × ℝ)} {φ : ℝ × ℝ → ℝ} {q : ℝ × ℝ}
    (hRI : UniqueDiffOn ℝ RI) (hφ : DifferentiableOn ℝ φ (RI ∪ Dv)) (hq : q ∈ RI) :
    partialU (RI ∪ Dv) φ q = partialU RI φ q := by
  have hd : HasFDerivWithinAt φ (fderivWithin ℝ φ (RI ∪ Dv) q) (RI ∪ Dv) q :=
    (hφ q (Or.inl hq)).hasFDerivWithinAt
  have hd' : HasFDerivWithinAt φ (fderivWithin ℝ φ (RI ∪ Dv) q) RI q :=
    hd.mono subset_union_left
  simp only [partialU, hd'.fderivWithin (hRI.uniqueDiffWithinAt hq)]

lemma partialV_union_eq_regionI {RI Dv : Set (ℝ × ℝ)} {φ : ℝ × ℝ → ℝ} {q : ℝ × ℝ}
    (hRI : UniqueDiffOn ℝ RI) (hφ : DifferentiableOn ℝ φ (RI ∪ Dv)) (hq : q ∈ RI) :
    partialV (RI ∪ Dv) φ q = partialV RI φ q := by
  have hd : HasFDerivWithinAt φ (fderivWithin ℝ φ (RI ∪ Dv) q) (RI ∪ Dv) q :=
    (hφ q (Or.inl hq)).hasFDerivWithinAt
  have hd' : HasFDerivWithinAt φ (fderivWithin ℝ φ (RI ∪ Dv) q) RI q :=
    hd.mono subset_union_left
  simp only [partialV, hd'.fderivWithin (hRI.uniqueDiffWithinAt hq)]

/-- Explicit Fréchet derivative of `chartW n` at `q` with `q.2 < 0`. -/
lemma chartW_hasFDerivAt {n : ℕ} {q : ℝ × ℝ} (hq2 : q.2 < 0) :
    HasFDerivAt (chartW n)
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
        ((2 * (n : ℝ) * |q.2| ^ (2 * n - 1)) • ContinuousLinearMap.snd ℝ ℝ ℝ)) q := by
  have h1 : HasFDerivAt (fun x : ℝ × ℝ => x.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) q :=
    hasFDerivAt_fst
  have hpow : HasDerivAt (fun t : ℝ => -(-t) ^ (2 * n)) (2 * (n : ℝ) * (-q.2) ^ (2 * n - 1)) q.2 := by
    have ht : HasDerivAt (fun t : ℝ => (-t) ^ (2 * n))
        (((2 * n : ℕ) : ℝ) * (-q.2) ^ (2 * n - 1) * (-1)) q.2 :=
      (hasDerivAt_neg q.2).pow (2 * n)
    have ht' := ht.neg
    convert ht' using 1
    push_cast
    ring
  have h2_neg : HasFDerivAt (fun x : ℝ × ℝ => -(-x.2) ^ (2 * n))
      ((2 * (n : ℝ) * (-q.2) ^ (2 * n - 1)) • ContinuousLinearMap.snd ℝ ℝ ℝ) q := by
    simpa [Function.comp_def, smul_eq_mul] using hpow.comp_hasFDerivAt q hasFDerivAt_snd
  have heq : (fun x : ℝ × ℝ => -(|x.2| ^ (2 * n))) =ᶠ[nhds q]
      (fun x : ℝ × ℝ => -(-x.2) ^ (2 * n)) := by
    have hopen : IsOpen {x : ℝ × ℝ | x.2 < 0} := isOpen_lt continuous_snd continuous_const
    filter_upwards [hopen.mem_nhds hq2] with x hx
    rw [abs_of_neg hx]
  have h2 : HasFDerivAt (fun x : ℝ × ℝ => -|x.2| ^ (2 * n))
      ((2 * (n : ℝ) * |q.2| ^ (2 * n - 1)) • ContinuousLinearMap.snd ℝ ℝ ℝ) q := by
    rw [abs_of_neg hq2]
    exact h2_neg.congr_of_eventuallyEq heq
  exact h1.prodMk h2

lemma chartW_contDiffOn {n : ℕ} :
    ContDiffOn ℝ 1 (chartW n) {q : ℝ × ℝ | q.2 < 0} := by
  have h1 : ContDiffOn ℝ 1 (fun q : ℝ × ℝ => q.1) {q : ℝ × ℝ | q.2 < 0} :=
    contDiff_fst.contDiffOn
  have h2_neg : ContDiffOn ℝ 1 (fun q : ℝ × ℝ => -(-q.2) ^ (2 * n)) {q : ℝ × ℝ | q.2 < 0} :=
    ((contDiff_snd.neg.pow (2 * n)).neg).contDiffOn
  have h2 : ContDiffOn ℝ 1 (fun q : ℝ × ℝ => -|q.2| ^ (2 * n)) {q : ℝ × ℝ | q.2 < 0} := by
    refine h2_neg.congr ?_
    intro q hq
    rw [abs_of_neg hq]
  exact h1.prodMk h2

/-- Chain rule for `ψ(q) = φ(chartW n q) - φa(chartW n q)` on `D` at a point `q ∈ D` with `q.2 < 0`. -/
lemma partials_pullback_sub {n : ℕ} {D S R : Set (ℝ × ℝ)}
    {φ φa : ℝ × ℝ → ℝ} {q : ℝ × ℝ}
    (hD : UniqueDiffWithinAt ℝ D q) (hq2 : q.2 < 0)
    (hmapS : MapsTo (chartW n) D S) (hmapR : MapsTo (chartW n) D R)
    (hφ : DifferentiableWithinAt ℝ φ S (chartW n q))
    (hφa : DifferentiableWithinAt ℝ φa R (chartW n q)) :
    let ψ := fun x => φ (chartW n x) - φa (chartW n x)
    partialU D ψ q = partialU S φ (chartW n q) - partialU R φa (chartW n q) ∧
    partialV D ψ q =
      (2 * (n : ℝ) * |q.2| ^ (2 * n - 1)) *
        (partialV S φ (chartW n q) - partialV R φa (chartW n q)) := by
  intro ψ
  have hw := chartW_hasFDerivAt (n := n) hq2
  let L : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).prod
      ((2 * (n : ℝ) * |q.2| ^ (2 * n - 1)) • ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hcφ : HasFDerivWithinAt (fun x => φ (chartW n x))
      ((fderivWithin ℝ φ S (chartW n q)).comp L) D q :=
    hφ.hasFDerivWithinAt.comp q hw.hasFDerivWithinAt hmapS
  have hcφa : HasFDerivWithinAt (fun x => φa (chartW n x))
      ((fderivWithin ℝ φa R (chartW n q)).comp L) D q :=
    hφa.hasFDerivWithinAt.comp q hw.hasFDerivWithinAt hmapR
  have hcψ : HasFDerivWithinAt ψ
      (((fderivWithin ℝ φ S (chartW n q)).comp L) -
        ((fderivWithin ℝ φa R (chartW n q)).comp L)) D q :=
    hcφ.fun_sub hcφa
  have hU := DoubleNull.partialU_eq_of_hasFDerivWithinAt hcψ hD
  have hV := DoubleNull.partialV_eq_of_hasFDerivWithinAt hcψ hD
  have hL0 : L (1, 0) = (1, 0) := by
    dsimp [L]
    ext <;> simp
  have hL1 : L (0, 1) = (2 * (n : ℝ) * |q.2| ^ (2 * n - 1)) • ((0 : ℝ), (1 : ℝ)) := by
    dsimp [L]
    ext <;> simp
  constructor
  · rw [hU]
    simp only [sub_apply, ContinuousLinearMap.comp_apply, hL0]
    rfl
  · rw [hV]
    simp only [sub_apply, ContinuousLinearMap.comp_apply, hL1, map_smul,
      smul_eq_mul]
    simp only [partialV]
    ring

lemma contDiffOn_pullback_sub {n : ℕ} {D S R : Set (ℝ × ℝ)}
    {φ φa : ℝ × ℝ → ℝ} (hq2 : ∀ q ∈ D, q.2 < 0)
    (hmapS : MapsTo (chartW n) D S) (hmapR : MapsTo (chartW n) D R)
    (hφ : ContDiffOn ℝ 1 φ S) (hφa : ContDiffOn ℝ 1 φa R) :
    ContDiffOn ℝ 1 (fun x => φ (chartW n x) - φa (chartW n x)) D := by
  have hw : ContDiffOn ℝ 1 (chartW n) D := (chartW_contDiffOn (n := n)).mono hq2
  exact (hφ.comp hw hmapS).sub (hφa.comp hw hmapR)

end GeometryAndChainRule

section PointwiseBounds

/-- From `HasCurveCData`, `|∂_v φ(u, v_𝒞(u))| ≤ (1 + A √K) |u|^{-1/2} |v|^{-1/2}`
for `|u| ≤ 1` (`main-2026-12-04.tex` L.1309, L.1513). -/
lemma dvPhi_curveC_bound {c Λ uIn A : ℝ}
    (hc1 : 3 / 4 ≤ c ^ 2) (hc2 : c ^ 2 < 1) (hΛ : Λ < 0) (hA : 0 < A)
    {RI : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hdata : HasCurveCData c Λ uIn RI A Ω2 r φ)
    {q : ℝ × ℝ} (hq : q ∈ curveC c Λ uIn) (hq1 : |q.1| ≤ 1) :
    |partialV RI φ q| ≤
      (1 + A * (Riid288.curveK c Λ) ^ (1 / 2 : ℝ)) *
        |q.1| ^ (-(1 / 2 : ℝ)) * |q.2| ^ (-(1 / 2 : ℝ)) := by
  have hc0 : 0 < c ^ 2 := by linarith
  have hcabs : |c| ≤ 1 := by
    rw [← sq_abs] at hc2
    nlinarith [abs_nonneg c]
  obtain ⟨⟨_, hq1_neg⟩, hq2_eq⟩ := Riid288.mem_curveC_iff_vCurve.1 hq
  have hK : 0 < Riid288.curveK c Λ := Riid288.curveK_pos c hΛ
  have hq2_neg : q.2 < 0 := by
    rw [hq2_eq, Riid288.vCurve_eq hc0]
    exact neg_neg_of_pos (mul_pos hK (Real.rpow_pos_of_pos (abs_pos.mpr hq1_neg.ne) _))
  have hX : 0 < |q.1| := abs_pos.mpr hq1_neg.ne
  have hY : 0 < |q.2| := abs_pos.mpr hq2_neg.ne
  have hYeq : |q.2| = Riid288.curveK c Λ * |q.1| ^ (c ^ 2 + 2) := by
    rw [hq2_eq, Riid288.vCurve_eq hc0, abs_neg, abs_of_nonneg (by positivity)]
  have hdv := (hdata q hq).2.2.1
  have htri : |partialV RI φ q| ≤
      |c / (|q.2| + Real.sqrt (q.1 * q.2))| + A * |q.1| ^ (1 - alphaC c) := by
    have h1 := abs_sub_abs_le_abs_sub (partialV RI φ q) (c / (|q.2| + Real.sqrt (q.1 * q.2)))
    linarith
  have hprod : q.1 * q.2 = |q.1| * |q.2| := by
    rw [abs_of_neg hq1_neg, abs_of_neg hq2_neg]
    ring
  have hsq_pos : 0 < Real.sqrt |q.1| * Real.sqrt |q.2| :=
    mul_pos (Real.sqrt_pos.2 hX) (Real.sqrt_pos.2 hY)
  have hden : Real.sqrt |q.1| * Real.sqrt |q.2| ≤ |q.2| + Real.sqrt (q.1 * q.2) := by
    rw [hprod, Real.sqrt_mul hX.le]
    linarith [abs_nonneg q.2]
  have hmain : |c / (|q.2| + Real.sqrt (q.1 * q.2))| ≤
      |q.1| ^ (-(1 / 2 : ℝ)) * |q.2| ^ (-(1 / 2 : ℝ)) := by
    rw [abs_div, abs_of_pos (lt_of_lt_of_le hsq_pos hden)]
    have h1 : |c| / (|q.2| + Real.sqrt (q.1 * q.2)) ≤
        1 / (Real.sqrt |q.1| * Real.sqrt |q.2|) := by
      calc |c| / (|q.2| + Real.sqrt (q.1 * q.2))
          ≤ 1 / (|q.2| + Real.sqrt (q.1 * q.2)) :=
            div_le_div_of_nonneg_right hcabs (le_of_lt (lt_of_lt_of_le hsq_pos hden))
        _ ≤ 1 / (Real.sqrt |q.1| * Real.sqrt |q.2|) :=
            div_le_div_of_nonneg_left (by norm_num) hsq_pos hden
    have h2 : 1 / (Real.sqrt |q.1| * Real.sqrt |q.2|) =
        |q.1| ^ (-(1 / 2 : ℝ)) * |q.2| ^ (-(1 / 2 : ℝ)) := by
      rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, Real.rpow_neg hX.le, Real.rpow_neg hY.le]
      field_simp
    exact h1.trans_eq h2
  have hYpow : |q.2| ^ (-(1 / 2 : ℝ)) =
      (Riid288.curveK c Λ) ^ (-(1 / 2 : ℝ)) * |q.1| ^ (-(c ^ 2 + 2) / 2) := by
    rw [hYeq, Real.mul_rpow hK.le (by positivity), ← Real.rpow_mul hX.le]
    congr 2
    ring
  have hKprod : (Riid288.curveK c Λ) ^ (1 / 2 : ℝ) * (Riid288.curveK c Λ) ^ (-(1 / 2 : ℝ)) = 1 := by
    rw [← Real.rpow_add hK, add_neg_cancel, Real.rpow_zero]
  have hXprod : |q.1| ^ (-(1 / 2 : ℝ)) * |q.1| ^ (-(c ^ 2 + 2) / 2) =
      |q.1| ^ (-(c ^ 2 + 3) / 2) := by
    rw [← Real.rpow_add hX]
    congr 1
    ring
  have hexp : |q.1| ^ (1 - alphaC c) ≤ |q.1| ^ (-(c ^ 2 + 3) / 2) :=
    Real.rpow_le_rpow_of_exponent_ge hX hq1 (neg_half_csq_add_three_le_one_sub_alpha hc1 hc2)
  have herr : A * |q.1| ^ (1 - alphaC c) ≤
      (A * (Riid288.curveK c Λ) ^ (1 / 2 : ℝ)) *
        |q.1| ^ (-(1 / 2 : ℝ)) * |q.2| ^ (-(1 / 2 : ℝ)) := by
    calc A * |q.1| ^ (1 - alphaC c)
        ≤ A * |q.1| ^ (-(c ^ 2 + 3) / 2) := mul_le_mul_of_nonneg_left hexp hA.le
      _ = (A * (Riid288.curveK c Λ) ^ (1 / 2 : ℝ)) *
          |q.1| ^ (-(1 / 2 : ℝ)) * |q.2| ^ (-(1 / 2 : ℝ)) := by
        rw [hYpow]
        calc A * |q.1| ^ (-(c ^ 2 + 3) / 2)
            = A * (1 * |q.1| ^ (-(c ^ 2 + 3) / 2)) := by ring
          _ = A * (((Riid288.curveK c Λ) ^ (1 / 2 : ℝ) * (Riid288.curveK c Λ) ^ (-(1 / 2 : ℝ))) *
              (|q.1| ^ (-(1 / 2 : ℝ)) * |q.1| ^ (-(c ^ 2 + 2) / 2))) := by
            rw [hKprod, hXprod]
          _ = (A * (Riid288.curveK c Λ) ^ (1 / 2 : ℝ)) * |q.1| ^ (-(1 / 2 : ℝ)) *
              ((Riid288.curveK c Λ) ^ (-(1 / 2 : ℝ)) * |q.1| ^ (-(c ^ 2 + 2) / 2)) := by ring
  calc |partialV RI φ q|
      ≤ |c / (|q.2| + Real.sqrt (q.1 * q.2))| + A * |q.1| ^ (1 - alphaC c) := htri
    _ ≤ |q.1| ^ (-(1 / 2 : ℝ)) * |q.2| ^ (-(1 / 2 : ℝ)) +
        (A * (Riid288.curveK c Λ) ^ (1 / 2 : ℝ)) *
          |q.1| ^ (-(1 / 2 : ℝ)) * |q.2| ^ (-(1 / 2 : ℝ)) := add_le_add hmain herr
    _ = (1 + A * (Riid288.curveK c Λ) ^ (1 / 2 : ℝ)) *
          |q.1| ^ (-(1 / 2 : ℝ)) * |q.2| ^ (-(1 / 2 : ℝ)) := by ring

/-- From `HasCurveCData`, `|∂_u φ(u, v_𝒞(u))| ≤ (1 + A) |u|⁻¹` for `|u| ≤ 1` and
`|v_𝒞(u)| ≤ |u|` (`main-2026-12-04.tex` L.1308, L.1525). -/
lemma duPhi_curveC_bound {c Λ uIn A : ℝ}
    (hc1 : 3 / 4 ≤ c ^ 2) (hc2 : c ^ 2 < 1) (hΛ : Λ < 0) (hA : 0 < A)
    {RI : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hdata : HasCurveCData c Λ uIn RI A Ω2 r φ)
    {q : ℝ × ℝ} (hq : q ∈ curveC c Λ uIn) (hq1 : |q.1| ≤ 1) (hq2 : |q.2| ≤ |q.1|) :
    |partialU RI φ q| ≤ (1 + A) * |q.1|⁻¹ := by
  have hc0 : 0 < c ^ 2 := by linarith
  have hcabs : |c| ≤ 1 := by
    rw [← sq_abs] at hc2
    nlinarith [abs_nonneg c]
  obtain ⟨⟨_, hq1_neg⟩, hq2_eq⟩ := Riid288.mem_curveC_iff_vCurve.1 hq
  have hK : 0 < Riid288.curveK c Λ := Riid288.curveK_pos c hΛ
  have hq2_neg : q.2 < 0 := by
    rw [hq2_eq, Riid288.vCurve_eq hc0]
    exact neg_neg_of_pos (mul_pos hK (Real.rpow_pos_of_pos (abs_pos.mpr hq1_neg.ne) _))
  have hX : 0 < |q.1| := abs_pos.mpr hq1_neg.ne
  have hdiv_nn : 0 ≤ q.2 / q.1 := div_nonneg_of_nonpos hq2_neg.le hq1_neg.le
  have hdiv_le : q.2 / q.1 ≤ 1 := by
    rw [← abs_of_nonneg hdiv_nn, abs_div]
    exact (div_le_one hX).2 hq2
  have hsqrt_le : Real.sqrt (q.2 / q.1) ≤ 1 := Real.sqrt_le_one.2 hdiv_le
  have hsqrt_nn : 0 ≤ Real.sqrt (q.2 / q.1) := Real.sqrt_nonneg _
  have hfac : |1 - Real.sqrt (q.2 / q.1)| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
  have hmain : |-c / q.1 * (1 - Real.sqrt (q.2 / q.1))| ≤ |q.1|⁻¹ := by
    rw [abs_mul, abs_div, abs_neg]
    calc |c| / |q.1| * |1 - Real.sqrt (q.2 / q.1)|
        ≤ |c| / |q.1| * 1 := mul_le_mul_of_nonneg_left hfac (by positivity)
      _ ≤ 1 / |q.1| := by
        rw [mul_one]
        exact div_le_div_of_nonneg_right hcabs hX.le
      _ = |q.1|⁻¹ := one_div |q.1|
  have hδpos : 0 < 1 - alphaC c + alphaC c / (2 * c ^ 2) := by
    have hexp := (Riid288.curveC_exponents hc1 hc2).2.2.2.2.2.2.2.2.1
    linarith
  have hpow1 : |q.1| ^ (1 - alphaC c + alphaC c / (2 * c ^ 2)) ≤ 1 :=
    Real.rpow_le_one hX.le hq1 hδpos.le
  have h1inv : 1 ≤ |q.1|⁻¹ := (one_le_inv₀ hX).2 hq1
  have hdu := (hdata q hq).2.1
  have htri : |partialU RI φ q| ≤
      |-c / q.1 * (1 - Real.sqrt (q.2 / q.1))| +
        A * |q.1| ^ (1 - alphaC c + alphaC c / (2 * c ^ 2)) := by
    have h1 := abs_sub_abs_le_abs_sub (partialU RI φ q) (-c / q.1 * (1 - Real.sqrt (q.2 / q.1)))
    linarith
  calc |partialU RI φ q|
      ≤ |-c / q.1 * (1 - Real.sqrt (q.2 / q.1))| +
          A * |q.1| ^ (1 - alphaC c + alphaC c / (2 * c ^ 2)) := htri
    _ ≤ |q.1|⁻¹ + A * |q.1|⁻¹ :=
        add_le_add hmain (mul_le_mul_of_nonneg_left (hpow1.trans h1inv) hA.le)
    _ = (1 + A) * |q.1|⁻¹ := by ring

/-- Pointwise `(u, v)` bound for `|∂_v ψ(q)|` on `𝒞` (`main-2026-12-04.tex` L.1513). -/
lemma dvPsi_uv_curveC_bound {n : ℕ} (hn : 4 ≤ n) {c : ℝ}
    (hcn : c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n)) {Λ A Cs : ℝ}
    (hΛ : Λ < 0) (hA : 0 < A) (_hCs : 0 ≤ Cs)
    {RI R : Set (ℝ × ℝ)} {Ω2 r φ φa : ℝ × ℝ → ℝ}
    (hdata : HasCurveCData c Λ uIn RI A Ω2 r φ)
    {q : ℝ × ℝ} (hq : q ∈ curveC c Λ uIn) (hq1 : |q.1| ≤ 1)
    (happrox : |partialV R φa q - partialV RI φ q| ≤
      Cs * |partialV RI φ q| * |q.1| ^ (2 - alphaC c)) :
    |partialV RI φ q - partialV R φa q| ≤
      (Cs * (1 + A * (Riid288.curveK c Λ) ^ (1 / 2 : ℝ)) *
          (Riid288.curveK c Λ) ^ (-((3 / 2 - alphaC c) / (c ^ 2 + 2)))) *
        |q.2| ^ ((3 / 2 - alphaC c) / (c ^ 2 + 2) - 1 / 2) := by
  obtain ⟨hc1, hc2, hc0, _⟩ := csq_bounds_of_eq hn hcn
  obtain ⟨⟨_, hq1_neg⟩, hq2_eq⟩ := Riid288.mem_curveC_iff_vCurve.1 hq
  have hK : 0 < Riid288.curveK c Λ := Riid288.curveK_pos c hΛ
  have hq2_neg : q.2 < 0 := by
    rw [hq2_eq, Riid288.vCurve_eq hc0]
    exact neg_neg_of_pos (mul_pos hK (Real.rpow_pos_of_pos (abs_pos.mpr hq1_neg.ne) _))
  have hX : 0 < |q.1| := abs_pos.mpr hq1_neg.ne
  have hY : 0 < |q.2| := abs_pos.mpr hq2_neg.ne
  have hXeq : |q.1| = (Riid288.curveK c Λ) ^ (-(1 / (c ^ 2 + 2))) * |q.2| ^ (1 / (c ^ 2 + 2)) := by
    have hu : q.1 = uCurve c Λ q.2 := by
      rw [hq2_eq, Riid288.uCurve_vCurve hc0 hΛ hq1_neg]
    rw [hu, Riid288.uCurve_eq hc0 hΛ, abs_neg, abs_of_nonneg (by positivity)]
  have hdv := dvPhi_curveC_bound hc1 hc2 hΛ hA hdata hq hq1
  have hX_pow : |q.1| ^ (-(1 / 2 : ℝ)) * |q.1| ^ (2 - alphaC c) = |q.1| ^ (3 / 2 - alphaC c) := by
    rw [← Real.rpow_add hX, show -(1 / 2 : ℝ) + (2 - alphaC c) = 3 / 2 - alphaC c by ring]
  have hX_conv : |q.1| ^ (3 / 2 - alphaC c) =
      (Riid288.curveK c Λ) ^ (-((3 / 2 - alphaC c) / (c ^ 2 + 2))) *
        |q.2| ^ ((3 / 2 - alphaC c) / (c ^ 2 + 2)) := by
    rw [hXeq, Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul hK.le, ← Real.rpow_mul hY.le,
      show -(1 / (c ^ 2 + 2)) * (3 / 2 - alphaC c) = -((3 / 2 - alphaC c) / (c ^ 2 + 2)) by ring,
      show 1 / (c ^ 2 + 2) * (3 / 2 - alphaC c) = (3 / 2 - alphaC c) / (c ^ 2 + 2) by ring]
  have hY_pow : |q.2| ^ ((3 / 2 - alphaC c) / (c ^ 2 + 2)) * |q.2| ^ (-(1 / 2 : ℝ)) =
      |q.2| ^ ((3 / 2 - alphaC c) / (c ^ 2 + 2) - 1 / 2) := by
    rw [← Real.rpow_add hY,
      show (3 / 2 - alphaC c) / (c ^ 2 + 2) + -(1 / 2 : ℝ) =
        (3 / 2 - alphaC c) / (c ^ 2 + 2) - 1 / 2 by ring]
  rw [abs_sub_comm]
  calc |partialV R φa q - partialV RI φ q|
      ≤ Cs * |partialV RI φ q| * |q.1| ^ (2 - alphaC c) := happrox
    _ ≤ Cs * ((1 + A * (Riid288.curveK c Λ) ^ (1 / 2 : ℝ)) *
          |q.1| ^ (-(1 / 2 : ℝ)) * |q.2| ^ (-(1 / 2 : ℝ))) * |q.1| ^ (2 - alphaC c) := by
        gcongr
    _ = Cs * (1 + A * (Riid288.curveK c Λ) ^ (1 / 2 : ℝ)) *
          (|q.1| ^ (-(1 / 2 : ℝ)) * |q.1| ^ (2 - alphaC c)) * |q.2| ^ (-(1 / 2 : ℝ)) := by ring
    _ = Cs * (1 + A * (Riid288.curveK c Λ) ^ (1 / 2 : ℝ)) *
          (Riid288.curveK c Λ) ^ (-((3 / 2 - alphaC c) / (c ^ 2 + 2))) *
          (|q.2| ^ ((3 / 2 - alphaC c) / (c ^ 2 + 2)) * |q.2| ^ (-(1 / 2 : ℝ))) := by
        rw [hX_pow, hX_conv]; ring
    _ = (Cs * (1 + A * (Riid288.curveK c Λ) ^ (1 / 2 : ℝ)) *
            (Riid288.curveK c Λ) ^ (-((3 / 2 - alphaC c) / (c ^ 2 + 2)))) *
          |q.2| ^ ((3 / 2 - alphaC c) / (c ^ 2 + 2) - 1 / 2) := by
        rw [hY_pow]

/-- Pointwise `(u, v)` bound for `|∂_u ψ(q)|` on `𝒞` (`main-2026-12-04.tex` L.1525). -/
lemma duPsi_uv_curveC_bound {c Λ uIn A Cs : ℝ}
    (hc1 : 3 / 4 ≤ c ^ 2) (hc2 : c ^ 2 < 1) (hΛ : Λ < 0) (hA : 0 < A) (_hCs : 0 ≤ Cs)
    {RI R : Set (ℝ × ℝ)} {Ω2 r φ φa : ℝ × ℝ → ℝ}
    (hdata : HasCurveCData c Λ uIn RI A Ω2 r φ)
    {q : ℝ × ℝ} (hq : q ∈ curveC c Λ uIn) (hq1 : |q.1| ≤ 1) (hq2 : |q.2| ≤ |q.1|)
    (happrox : |partialU R φa q - partialU RI φ q| ≤
      Cs * |partialU RI φ q| * |q.1| ^ (2 - alphaC c)) :
    |partialU RI φ q - partialU R φa q| ≤
      (Cs * (1 + A)) * |q.1| ^ (1 - alphaC c) := by
  obtain ⟨⟨_, hq1_neg⟩, _⟩ := Riid288.mem_curveC_iff_vCurve.1 hq
  have hX : 0 < |q.1| := abs_pos.mpr hq1_neg.ne
  have hdu := duPhi_curveC_bound hc1 hc2 hΛ hA hdata hq hq1 hq2
  have hpow : |q.1|⁻¹ * |q.1| ^ (2 - alphaC c) = |q.1| ^ (1 - alphaC c) := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add hX, show (-1 : ℝ) + (2 - alphaC c) = 1 - alphaC c by ring]
  rw [abs_sub_comm]
  calc |partialU R φa q - partialU RI φ q|
      ≤ Cs * |partialU RI φ q| * |q.1| ^ (2 - alphaC c) := happrox
    _ ≤ Cs * ((1 + A) * |q.1|⁻¹) * |q.1| ^ (2 - alphaC c) := by gcongr
    _ = (Cs * (1 + A)) * (|q.1|⁻¹ * |q.1| ^ (2 - alphaC c)) := by ring
    _ = (Cs * (1 + A)) * |q.1| ^ (1 - alphaC c) := by rw [hpow]

end PointwiseBounds

section BoundaryIntegrals

lemma intervalIntegral_neg_rpow_le {p a b : ℝ} (hp : 0 < p) (hab : a ≤ b) (hb : b < 0) :
    ∫ x in a..b, (-x) ^ p ≤ |a| ^ (p + 1) / (p + 1) := by
  let g : ℝ → ℝ := fun x => -((-x) ^ (p + 1)) / (p + 1)
  have hderiv : ∀ x ∈ uIcc a b, HasDerivAt g ((-x) ^ p) x := by
    intro x hx
    rw [uIcc_of_le hab] at hx
    have hxneg : -x ≠ 0 := by linarith [hx.2, hb]
    have hr : HasDerivAt (fun t : ℝ => (-t) ^ (p + 1))
        (-1 * (p + 1) * (-x) ^ (p + 1 - 1)) x :=
      (hasDerivAt_neg x).rpow_const (Or.inl hxneg)
    have hdiv := (hr.neg).div_const (p + 1)
    convert hdiv using 1
    have hp1 : p + 1 ≠ 0 := by linarith
    have hexp : p + 1 - 1 = p := by ring
    rw [hexp]
    field_simp [hp1]
  have hcont : ContinuousOn (fun x => (-x) ^ p) (uIcc a b) := by
    refine continuous_neg.continuousOn.rpow_const ?_
    intro x hx
    rw [uIcc_of_le hab] at hx
    exact Or.inl (by linarith [hx.2, hb])
  have hint : IntervalIntegrable (fun x => (-x) ^ p) MeasureTheory.volume a b :=
    hcont.intervalIntegrable
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have ha0 : a < 0 := lt_of_le_of_lt hab hb
  have hb0 : 0 ≤ (-b) ^ (p + 1) := Real.rpow_nonneg (by linarith) _
  have hga : |a| = -a := abs_of_neg ha0
  dsimp [g]
  rw [hga]
  have hp1 : 0 < p + 1 := by linarith
  calc -((-b) ^ (p + 1)) / (p + 1) - -((-a) ^ (p + 1)) / (p + 1)
      = ((-a) ^ (p + 1) - (-b) ^ (p + 1)) / (p + 1) := by ring
    _ ≤ (-a) ^ (p + 1) / (p + 1) :=
      div_le_div_of_nonneg_right (by linarith) hp1.le

lemma intervalIntegral_neg_rpow_sub_one_le {q a b : ℝ} (hq : 0 < q) (hab : a ≤ b) (hb : b < 0) :
    ∫ x in a..b, (-x) ^ (q - 1) ≤ |a| ^ q / q := by
  let g : ℝ → ℝ := fun x => -((-x) ^ q) / q
  have hderiv : ∀ x ∈ uIcc a b, HasDerivAt g ((-x) ^ (q - 1)) x := by
    intro x hx
    rw [uIcc_of_le hab] at hx
    have hxneg : -x ≠ 0 := by linarith [hx.2, hb]
    have hr : HasDerivAt (fun t : ℝ => (-t) ^ q)
        (-1 * q * (-x) ^ (q - 1)) x :=
      (hasDerivAt_neg x).rpow_const (Or.inl hxneg)
    have hdiv := (hr.neg).div_const q
    convert hdiv using 1
    field_simp [hq.ne']
  have hcont : ContinuousOn (fun x => (-x) ^ (q - 1)) (uIcc a b) := by
    refine continuous_neg.continuousOn.rpow_const ?_
    intro x hx
    rw [uIcc_of_le hab] at hx
    exact Or.inl (by linarith [hx.2, hb])
  have hint : IntervalIntegrable (fun x => (-x) ^ (q - 1)) MeasureTheory.volume a b :=
    hcont.intervalIntegrable
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have ha0 : a < 0 := lt_of_le_of_lt hab hb
  have hb0 : 0 ≤ (-b) ^ q := Real.rpow_nonneg (by linarith) _
  have hga : |a| = -a := abs_of_neg ha0
  dsimp [g]
  rw [hga]
  calc -((-b) ^ q) / q - -((-a) ^ q) / q
      = ((-a) ^ q - (-b) ^ q) / q := by ring
    _ ≤ (-a) ^ q / q := div_le_div_of_nonneg_right (by linarith) hq.le

end BoundaryIntegrals

section MainTargets

/-- Helper cutoff: for `3/4 ≤ c² < 1` and `Λ < 0`, gives `U > 0` (independent of `c`) such that
for `uIn ∈ [-U, 0)` and any `q ∈ curveC c Λ uIn`, `|q.1| ≤ 1` and `|q.2| ≤ |q.1|`. -/
lemma curveC_unit_cutoff {n : ℕ} (hn : 4 ≤ n) {Λ : ℝ} (hΛ : Λ < 0) :
    ∃ U > 0, ∀ c : ℝ, c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n) →
      ∀ uIn ∈ Set.Ico (-U) 0, ∀ q ∈ curveC c Λ uIn,
        |q.1| ≤ 1 ∧ |q.2| ≤ |q.1| := by
  let q0 : ℝ := (2 * (n : ℝ) - 1) / (2 * n)
  have hq0 : 0 < q0 := by
    have hn4 : (4 : ℝ) ≤ n := by exact_mod_cast hn
    exact div_pos (by linarith) (by linarith)
  let K0 : ℝ := (4 : ℝ) ^ (-2 - 1 / (2 * q0)) * |Λ| ^ (1 / q0)
  have hK0 : 0 < K0 := by
    have hL : 0 < |Λ| := abs_pos.mpr hΛ.ne
    exact mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (Real.rpow_pos_of_pos hL _)
  let U : ℝ := min 1 (K0 ^ (-(1 / (q0 + 1))))
  have hU : 0 < U := lt_min (by norm_num) (Real.rpow_pos_of_pos hK0 _)
  refine ⟨U, hU, fun c hc uIn huIn q hq => ?_⟩
  have hKeq : Riid288.curveK c Λ = K0 := by
    simp only [Riid288.curveK, zC, hc]
    rfl
  obtain ⟨⟨hu1, hu0⟩, hv⟩ := Riid288.mem_curveC_iff_vCurve.1 hq
  have hX : 0 < |q.1| := abs_pos.mpr hu0.ne
  have hXU : |q.1| ≤ U := by
    rw [abs_of_neg hu0]
    linarith [hu1, huIn.1]
  have hX1 : |q.1| ≤ 1 := hXU.trans (min_le_left _ _)
  have hXK : |q.1| ≤ K0 ^ (-(1 / (q0 + 1))) := hXU.trans (min_le_right _ _)
  have hq1_pos : 0 < q0 + 1 := by positivity
  have hpow : |q.1| ^ (q0 + 1) ≤ (K0 ^ (-(1 / (q0 + 1)))) ^ (q0 + 1) :=
    Real.rpow_le_rpow hX.le hXK hq1_pos.le
  rw [← Real.rpow_mul hK0.le,
    show -(1 / (q0 + 1)) * (q0 + 1) = -1 by field_simp [hq1_pos.ne'],
    Real.rpow_neg_one] at hpow
  have hc0 : 0 < c ^ 2 := hc ▸ hq0
  have hYeq : |q.2| = K0 * |q.1| ^ (q0 + 2) := by
    rw [hv, Riid288.vCurve_eq hc0, hKeq, hc, abs_neg,
      abs_of_nonneg (mul_nonneg hK0.le (Real.rpow_nonneg hX.le _))]
  have hYle : |q.2| ≤ |q.1| := by
    rw [hYeq]
    have hsplit : |q.1| ^ (q0 + 2) = |q.1| ^ (q0 + 1) * |q.1| := by
      rw [← Real.rpow_add_one hX.ne']
      congr 1
      ring
    rw [hsplit]
    calc K0 * (|q.1| ^ (q0 + 1) * |q.1|)
        = (K0 * |q.1| ^ (q0 + 1)) * |q.1| := by ring
      _ ≤ (K0 * K0⁻¹) * |q.1| := by gcongr
      _ = |q.1| := by rw [mul_inv_cancel₀ hK0.ne', one_mul]
  exact ⟨hX1, hYle⟩

/-- Monotonicity of `HasCurveCData` in the curve-data constant `A`. -/
lemma hasCurveCData_mono {c Λ uIn : ℝ} {D : Set (ℝ × ℝ)} {A₁ A₂ : ℝ}
    {Ω2 r φ : ℝ × ℝ → ℝ} (hA : A₁ ≤ A₂)
    (hd : HasCurveCData c Λ uIn D A₁ Ω2 r φ) :
    HasCurveCData c Λ uIn D A₂ Ω2 r φ := by
  intro q hq
  have hq' := hd q hq
  refine ⟨hq'.1.trans (mul_le_mul_of_nonneg_right hA (Real.rpow_nonneg (abs_nonneg _) _)),
    hq'.2.1.trans (mul_le_mul_of_nonneg_right hA (Real.rpow_nonneg (abs_nonneg _) _)),
    hq'.2.2.1.trans (mul_le_mul_of_nonneg_right hA (Real.rpow_nonneg (abs_nonneg _) _)),
    hq'.2.2.2.1.trans (mul_le_mul_of_nonneg_right hA (by positivity)),
    hq'.2.2.2.2.1.trans (mul_le_mul_of_nonneg_right hA (by positivity)),
    hq'.2.2.2.2.2.1.trans (mul_le_mul_of_nonneg_right hA (by positivity)),
    hq'.2.2.2.2.2.2.1.trans (mul_le_mul_of_nonneg_right hA (Real.rpow_nonneg (abs_nonneg _) _)),
    hq'.2.2.2.2.2.2.2.trans (mul_le_mul_of_nonneg_right hA (Real.rpow_nonneg (abs_nonneg _) _))⟩

/-- Uniform `HasCurveCData` on `ℛ^I` from `P:main-proposition-region-ii#data-on-curve-C`
(`Riid288.mainPropositionRegionII_dataOnCurveC_of_solution`), with `U, A` depending only on `n, Λ`
(before choosing the sign of `c`). -/
lemma hasCurveCData_uniform {n : ℕ} (hn : 4 ≤ n) {Λ : ℝ} (hΛ : Λ < 0) :
    ∃ U > 0, ∃ A > 0, ∀ c : ℝ, c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n) →
      ∀ uIn ∈ Set.Ico (-U) 0, ∀ Ω2 r φ : ℝ × ℝ → ℝ,
        IsDoubleNullSolution 2 Λ (regionI c Λ uIn) Ω2 r φ →
        HasCenterData (regionI c Λ uIn) (phiCenterLog c) Ω2 r φ →
        HasCurveCData c Λ uIn (regionI c Λ uIn) A Ω2 r φ := by
  let q0 : ℝ := (2 * (n : ℝ) - 1) / (2 * n)
  have hq0_nn : 0 ≤ q0 := by
    have hn4 : (4 : ℝ) ≤ n := by exact_mod_cast hn
    exact div_nonneg (by linarith) (by linarith)
  have hq0_bounds := csq_bounds_of_eq hn (c := Real.sqrt q0) (Real.sq_sqrt hq0_nn)
  have hc1_pos : 3 / 4 ≤ (Real.sqrt q0) ^ 2 := hq0_bounds.1
  have hc2_pos : (Real.sqrt q0) ^ 2 < 1 := hq0_bounds.2.1
  have hc1_neg : 3 / 4 ≤ (-Real.sqrt q0) ^ 2 := by simpa using hc1_pos
  have hc2_neg : (-Real.sqrt q0) ^ 2 < 1 := by simpa using hc2_pos
  obtain ⟨Ud1, hUd1, A1, hA1, hdata1⟩ :=
    Riid288.mainPropositionRegionII_dataOnCurveC_of_solution Λ hΛ (Real.sqrt q0) hc1_pos hc2_pos
  obtain ⟨Ud2, hUd2, A2, hA2, hdata2⟩ :=
    Riid288.mainPropositionRegionII_dataOnCurveC_of_solution Λ hΛ (-Real.sqrt q0) hc1_neg hc2_neg
  refine ⟨min Ud1 Ud2, lt_min hUd1 hUd2, max A1 A2, lt_of_lt_of_le hA1 (le_max_left _ _), ?_⟩
  intro c hc uIn huIn Ω2 r φ hRI hcenter
  have hcsq : c ^ 2 = (Real.sqrt q0) ^ 2 := by rw [hc, Real.sq_sqrt hq0_nn]
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 hcsq with rfl | rfl
  · have huIn1 : uIn ∈ Set.Ico (-Ud1) 0 :=
      ⟨by linarith [huIn.1, min_le_left Ud1 Ud2], huIn.2⟩
    exact hasCurveCData_mono (le_max_left A1 A2) (hdata1 uIn huIn1 Ω2 r φ hRI hcenter)
  · have huIn2 : uIn ∈ Set.Ico (-Ud2) 0 :=
      ⟨by linarith [huIn.1, min_le_right Ud1 Ud2], huIn.2⟩
    exact hasCurveCData_mono (le_max_right A1 A2) (hdata2 uIn huIn2 Ω2 r φ hRI hcenter)

/-- Graph node `P:energy-estimates-ii-proposition#boundary-term-dV-psi-on-C`
(`main-2026-12-04.tex` L.1512–1519), parameterized by the `HasCurveCData` constant `A > 0`
(for direct consumption by Proposition 4.2 `regionIIEnergyEstimate`) and conditional on
`P:main-proposition-region-ii#scalar-approx-on-curve-C`:
for any `(u, V) ∈ ℛ^II_V`,
`|∂_V ψ|(u_𝒞(V), V) ≲ |V|^{n(4n - 1)/(6n - 1)}` and
`∫_{V_𝒞(u)}^V (∂_V ψ)²(u_𝒞(V'), V') dV' ≲ |u|^{2 + (4n - 1)/(4n²)}`. -/
theorem boundaryTermDVPsiOnC_of_curveData_of_inputs
    (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0) (A : ℝ) (hA : 0 < A)
    (hScalarApproxOnCurveC :
      ∃ Us > 0, ∃ Cs > 0, ∀ c : ℝ, c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n) →
        ∀ uIn ∈ Set.Ico (-Us) 0, ∀ Ω2 r φ : ℝ × ℝ → ℝ,
          let RI := regionI c Λ uIn
          let R := regionII c Λ uIn
          let θC : ℝ → ℝ := fun v =>
            Real.sqrt (r (uCurve c Λ v, v)) * partialV RI φ (uCurve c Λ v, v) /
              partialV RI r (uCurve c Λ v, v)
          let φC : ℝ → ℝ := fun u => φ (u, vCurve c Λ u)
          let φa := phiA c Λ θC φC
          IsDoubleNullSolution 2 Λ RI Ω2 r φ →
          HasCurveCData c Λ uIn RI A Ω2 r φ →
          ContDiffOn ℝ 1 φa R ∧
          ∀ q ∈ curveC c Λ uIn,
            |partialV R φa q - partialV RI φ q| ≤ Cs * |partialV RI φ q| * |q.1| ^ (2 - alphaC c) ∧
            |partialU R φa q - partialU RI φ q| ≤ Cs * |partialU RI φ q| * |q.1| ^ (2 - alphaC c)) :
    ∃ U > 0, ∃ C > 0, ∀ c : ℝ, c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n) →
      ∀ uIn ∈ Set.Ico (-U) 0, ∀ p ∈ regionIIV n c Λ uIn,
        ∀ Ω2 r φ : ℝ × ℝ → ℝ,
          let RI := regionI c Λ uIn
          let D := regionIIRect n c Λ uIn p.1 p.2
          let Dv := (fun q : ℝ × ℝ => (q.1, -|q.2| ^ (2 * n))) '' D
          let VC : ℝ → ℝ := fun u' => coordV n (vCurve c Λ u')
          let uC : ℝ → ℝ := fun W => uCurve c Λ (-|W| ^ (2 * n))
          let θC : ℝ → ℝ := fun v =>
            Real.sqrt (r (uCurve c Λ v, v)) * partialV RI φ (uCurve c Λ v, v) /
              partialV RI r (uCurve c Λ v, v)
          let φC : ℝ → ℝ := fun u => φ (u, vCurve c Λ u)
          let φa := phiA c Λ θC φC
          let w : ℝ × ℝ → ℝ × ℝ := fun q => (q.1, -|q.2| ^ (2 * n))
          let ψ : ℝ × ℝ → ℝ := fun q => φ (w q) - φa (w q)
          let dV := partialV D ψ
          IsDoubleNullSolution 2 Λ RI Ω2 r φ →
          IsDoubleNullSolution 2 Λ (RI ∪ Dv) Ω2 r φ →
          HasCurveCData c Λ uIn RI A Ω2 r φ →
          (∀ V' ∈ Set.Icc (VC p.1) p.2,
            |dV (uC V', V')| ≤ C * |V'| ^ ((n : ℝ) * (4 * (n : ℝ) - 1) / (6 * (n : ℝ) - 1))) ∧
          (∫ V' in VC p.1..p.2, dV (uC V', V') ^ 2) ≤
            C * |p.1| ^ (2 + (4 * (n : ℝ) - 1) / (4 * (n : ℝ) ^ 2)) := by
  obtain ⟨Us, hUs, Cs, hCs, hApprox⟩ := hScalarApproxOnCurveC
  obtain ⟨U1, hU1, hUnit⟩ := curveC_unit_cutoff hn hΛ
  let q0 : ℝ := (2 * (n : ℝ) - 1) / (2 * n)
  have hq0 : 0 < q0 := by
    have hn4 : (4 : ℝ) ≤ n := by exact_mod_cast hn
    exact div_pos (by linarith) (by linarith)
  have hn1 : 1 ≤ n := by omega
  let K0 : ℝ := (4 : ℝ) ^ (-2 - 1 / (2 * q0)) * |Λ| ^ (1 / q0)
  have hK0 : 0 < K0 := by
    have hL : 0 < |Λ| := abs_pos.mpr hΛ.ne
    exact mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (Real.rpow_pos_of_pos hL _)
  let c0 : ℝ := Real.sqrt q0
  have hc0sq : c0 ^ 2 = q0 := Real.sq_sqrt hq0.le
  obtain ⟨KV, hKV, hKVeq⟩ := Energy2.abs_VC_eq n hn1 c0 hc0sq Λ hΛ
  let α0 : ℝ := c0 ^ 2 * (c0 ^ 2 + 1)
  let pexp : ℝ := 2 * ((n : ℝ) * (4 * (n : ℝ) - 1) / (6 * (n : ℝ) - 1))
  have hpexp_pos : 0 < pexp := by
    dsimp [pexp]
    exact mul_pos (by norm_num) (dV_psi_curveC_exponent_pos hn)
  let Cpt : ℝ := 2 * (n : ℝ) *
    (Cs * (1 + A * K0 ^ (1 / 2 : ℝ)) * K0 ^ (-((3 / 2 - α0) / (q0 + 2))))
  have hCpt_nn : 0 ≤ Cpt := by dsimp [Cpt]; positivity
  let C : ℝ := max Cpt (Cpt ^ 2 * KV ^ (pexp + 1) / (pexp + 1)) + 1
  have hC_pos : 0 < C := by
    have : 0 ≤ max Cpt (Cpt ^ 2 * KV ^ (pexp + 1) / (pexp + 1)) :=
      le_max_of_le_left hCpt_nn
    linarith
  refine ⟨min Us U1, lt_min hUs hU1, C, hC_pos, ?_⟩
  intro c hc uIn huIn p hp Ω2 r φ RI D Dv VC uC θC φC φa w ψ dV hRI hS hdata
  have huIn_s : uIn ∈ Set.Ico (-Us) 0 :=
    ⟨by linarith [huIn.1, min_le_left Us U1], huIn.2⟩
  have huIn_1 : uIn ∈ Set.Ico (-U1) 0 :=
    ⟨by linarith [huIn.1, min_le_right Us U1], huIn.2⟩
  obtain ⟨hφa_C1, hCapprox⟩ := hApprox c hc uIn huIn_s Ω2 r φ hRI hdata
  have hcurveK : Riid288.curveK c Λ = K0 := by
    simp only [Riid288.curveK, zC, hc]
    rfl
  have hαeq : alphaC c = α0 := by
    dsimp [α0, q0]
    rw [alphaC, hc, hc0sq]
  have hCpt_eq : 2 * (n : ℝ) *
      (Cs * (1 + A * (Riid288.curveK c Λ) ^ (1 / 2 : ℝ)) *
        (Riid288.curveK c Λ) ^ (-((3 / 2 - alphaC c) / (c ^ 2 + 2)))) = Cpt := by
    rw [hcurveK, hαeq, hc]
  have hvCurve_eq : vCurve c Λ = vCurve c0 Λ := by
    funext x
    dsimp [vCurve, zC, alphaC]
    rw [hc, hc0sq]
  have hα_c0 : alphaC c = c0 ^ 2 * (c0 ^ 2 + 1) := by
    dsimp [alphaC]
    rw [hc, hc0sq]
  have hKVc : ∀ x : ℝ, |VC x| = KV * |x| ^ (2 - alphaC c) := by
    intro x
    have hx := hKVeq x
    dsimp [VC]
    rw [hvCurve_eq, hα_c0]
    exact hx
  by_cases hnd : VC p.1 < p.2
  · obtain ⟨hD_ud, _, _, hsegV, _⟩ := SmallB151.regionIIRect_geometry hn hc hΛ hp hnd
    have hmapS : MapsTo w D (RI ∪ Dv) := fun q hq => Or.inr ⟨q, hq, rfl⟩
    have hmapR : MapsTo w D (regionII c Λ uIn) := chartW_mapsTo_regionII hn1 c Λ uIn p.1 p.2
    have hD_neg2 : ∀ q ∈ D, q.2 < 0 := by
      intro q hq
      have hqV : q ∈ regionIIV n c Λ uIn := hq.1
      exact ((SmallB151.regionIIV_iff hn1 c Λ uIn q).1 hqV).2.2.2
    have hφ_S : ContDiffOn ℝ 2 φ (RI ∪ Dv) := hS.2.2.2.2.1
    have hψ_C1 : ContDiffOn ℝ 1 ψ D :=
      contDiffOn_pullback_sub hD_neg2 hmapS hmapR (hφ_S.of_le (by norm_num)) hφa_C1
    have hdV_cont : ContinuousOn dV D :=
      (DoubleNull.contDiffOn_partialV (n := 0) (by simpa using hψ_C1) hD_ud).continuousOn
    have hpt_bound : ∀ V' ∈ Set.Icc (VC p.1) p.2,
        |dV (uC V', V')| ≤ Cpt * |V'| ^ ((n : ℝ) * (4 * (n : ℝ) - 1) / (6 * (n : ℝ) - 1)) := by
      intro V' hV'
      have hmemD : (uC V', V') ∈ D := by
        apply hsegV V' (by rw [uIcc_of_le hnd.le]; exact hV')
        rw [uIcc_of_le]
        · exact right_mem_Icc.2 (by
            have hsm := SmallB151.VC_strictMonoOn hn hc hΛ
            have hu0 : p.1 ≤ 0 := ((SmallB151.regionIIV_iff hn1 c Λ uIn p).1 hp).2.1.le
            have huC0 : uC V' ≤ 0 := SmallB151.uCurve_nonpos _ _ _
            have hV'0 : V' ≤ 0 := (hV'.2.trans
              ((SmallB151.regionIIV_iff hn1 c Λ uIn p).1 hp).2.2.2.le)
            have hc0 : 0 < c ^ 2 := hc ▸ hq0
            rw [← hsm.le_iff_le hu0 huC0, SmallB151.VC_uC n hn1 hc0.ne' hΛ.ne hV'0]
            exact hV'.1)
        · have hsm := SmallB151.VC_strictMonoOn hn hc hΛ
          have hu0 : p.1 ≤ 0 := ((SmallB151.regionIIV_iff hn1 c Λ uIn p).1 hp).2.1.le
          have huC0 : uC V' ≤ 0 := SmallB151.uCurve_nonpos _ _ _
          have hV'0 : V' ≤ 0 := (hV'.2.trans
            ((SmallB151.regionIIV_iff hn1 c Λ uIn p).1 hp).2.2.2.le)
          have hc0 : 0 < c ^ 2 := hc ▸ hq0
          rw [← hsm.le_iff_le hu0 huC0, SmallB151.VC_uC n hn1 hc0.ne' hΛ.ne hV'0]
          exact hV'.1
      have hV'neg : V' < 0 := hD_neg2 _ hmemD
      have hqC : w (uC V', V') ∈ curveC c Λ uIn :=
        mem_curveC_of_V_interval hn hc hΛ hp hV'.1 hV'.2
      have hqC_RI : w (uC V', V') ∈ RI := by
        obtain ⟨_, hq2⟩ := hUnit c hc uIn huIn_1 _ hqC
        obtain ⟨⟨huIn_le, hu_neg⟩, hv_eq⟩ := Riid288.mem_curveC_iff_vCurve.1 hqC
        have hle1 : (w (uC V', V')).1 ≤ (w (uC V', V')).2 := by
          have : |(w (uC V', V')).2| ≤ |(w (uC V', V')).1| := hq2
          have hvneg : (w (uC V', V')).2 < 0 := by
            rw [hv_eq, Riid288.vCurve_eq (hc ▸ hq0)]
            exact neg_neg_of_pos (mul_pos (Riid288.curveK_pos c hΛ)
              (Real.rpow_pos_of_pos (abs_pos.mpr hu_neg.ne) _))
          rw [abs_of_neg hu_neg, abs_of_neg hvneg] at this
          linarith
        exact ⟨huIn_le, hu_neg, hle1, le_of_eq hv_eq⟩
      have hchain := (partials_pullback_sub (hD_ud.uniqueDiffWithinAt hmemD) hV'neg hmapS hmapR
        (((hφ_S.of_le (by norm_num)).differentiableOn one_ne_zero) _ (hmapS hmemD))
        ((hφa_C1.differentiableOn one_ne_zero) _ (hmapR hmemD))).2
      have hRI_eq : partialV (RI ∪ Dv) φ (chartW n (uC V', V')) =
          partialV RI φ (chartW n (uC V', V')) :=
        partialV_union_eq_regionI hRI.2.1 ((hφ_S.of_le (by norm_num)).differentiableOn one_ne_zero) hqC_RI
      have hq1_le : |(w (uC V', V')).1| ≤ 1 := (hUnit c hc uIn huIn_1 _ hqC).1
      have huv_bd := dvPsi_uv_curveC_bound hn hc hΛ hA hCs.le hdata hqC hq1_le (hCapprox _ hqC).1
      have hY_eq : |(w (uC V', V')).2| = |V'| ^ (2 * n) := by
        simp only [w, abs_neg, abs_of_nonneg (pow_nonneg (abs_nonneg V') _)]
      have hV'pos : 0 < |V'| := abs_pos.mpr hV'neg.ne
      have hpow_comb : |V'| ^ (2 * n - 1) *
          (|V'| ^ (2 * n)) ^ ((3 / 2 - alphaC c) / (c ^ 2 + 2) - 1 / 2) =
          |V'| ^ ((n : ℝ) * (4 * (n : ℝ) - 1) / (6 * (n : ℝ) - 1)) := by
        rw [← Real.rpow_natCast |V'| (2 * n - 1), ← Real.rpow_natCast |V'| (2 * n),
          ← Real.rpow_mul hV'pos.le, ← Real.rpow_add hV'pos]
        congr 1
        have hnat : ((2 * n - 1 : ℕ) : ℝ) = 2 * (n : ℝ) - 1 := by
          have : 1 ≤ 2 * n := by omega
          rw [Nat.cast_sub this]
          push_cast
          ring
        rw [hnat]
        push_cast
        exact dV_psi_curveC_exponent hn hc
      change dV (uC V', V') = _ at hchain
      rw [hchain, hRI_eq, abs_mul, abs_of_nonneg (by positivity)]
      calc 2 * (n : ℝ) * |V'| ^ (2 * n - 1) *
            |partialV RI φ (w (uC V', V')) - partialV (regionII c Λ uIn) φa (w (uC V', V'))|
          ≤ 2 * (n : ℝ) * |V'| ^ (2 * n - 1) *
              ((Cs * (1 + A * (Riid288.curveK c Λ) ^ (1 / 2 : ℝ)) *
                  (Riid288.curveK c Λ) ^ (-((3 / 2 - alphaC c) / (c ^ 2 + 2)))) *
                |(w (uC V', V')).2| ^ ((3 / 2 - alphaC c) / (c ^ 2 + 2) - 1 / 2)) := by
            gcongr
        _ = Cpt * (|V'| ^ (2 * n - 1) *
              (|V'| ^ (2 * n)) ^ ((3 / 2 - alphaC c) / (c ^ 2 + 2) - 1 / 2)) := by
            rw [hY_eq, ← hCpt_eq]
            ring
        _ = Cpt * |V'| ^ ((n : ℝ) * (4 * (n : ℝ) - 1) / (6 * (n : ℝ) - 1)) := by rw [hpow_comb]
    refine ⟨?_, ?_⟩
    · intro V' hV'
      have h1 := hpt_bound V' hV'
      have hle : Cpt ≤ C := by dsimp [C]; linarith [le_max_left Cpt (Cpt ^ 2 * KV ^ (pexp + 1) / (pexp + 1))]
      exact h1.trans (mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg (abs_nonneg V') _))
    · have huC_cont : Continuous uC := by
        have hexp_nn : 0 ≤ c ^ 2 / (c ^ 2 + alphaC c) := by unfold alphaC; positivity
        have h1 : Continuous (fun W : ℝ => |-|W| ^ (2 * n)| ^ (c ^ 2 / (c ^ 2 + alphaC c))) :=
          ((continuous_abs.pow (2 * n)).neg.abs).rpow_const (fun _ => Or.inr hexp_nn)
        unfold uC uCurve
        exact (h1.const_mul _).neg
      have hcurve_cont : Continuous (fun V' : ℝ => (uC V', V')) := huC_cont.prodMk continuous_id
      have hcurve_map : MapsTo (fun V' : ℝ => (uC V', V')) (Set.Icc (VC p.1) p.2) D := by
        intro V' hV'
        apply hsegV V' (by rw [uIcc_of_le hnd.le]; exact hV')
        rw [uIcc_of_le]
        · exact right_mem_Icc.2 (by
            have hsm := SmallB151.VC_strictMonoOn hn hc hΛ
            have hu0 : p.1 ≤ 0 := ((SmallB151.regionIIV_iff hn1 c Λ uIn p).1 hp).2.1.le
            have huC0 : uC V' ≤ 0 := SmallB151.uCurve_nonpos _ _ _
            have hV'0 : V' ≤ 0 := (hV'.2.trans
              ((SmallB151.regionIIV_iff hn1 c Λ uIn p).1 hp).2.2.2.le)
            have hc0 : 0 < c ^ 2 := hc ▸ hq0
            rw [← hsm.le_iff_le hu0 huC0, SmallB151.VC_uC n hn1 hc0.ne' hΛ.ne hV'0]
            exact hV'.1)
        · have hsm := SmallB151.VC_strictMonoOn hn hc hΛ
          have hu0 : p.1 ≤ 0 := ((SmallB151.regionIIV_iff hn1 c Λ uIn p).1 hp).2.1.le
          have huC0 : uC V' ≤ 0 := SmallB151.uCurve_nonpos _ _ _
          have hV'0 : V' ≤ 0 := (hV'.2.trans
            ((SmallB151.regionIIV_iff hn1 c Λ uIn p).1 hp).2.2.2.le)
          have hc0 : 0 < c ^ 2 := hc ▸ hq0
          rw [← hsm.le_iff_le hu0 huC0, SmallB151.VC_uC n hn1 hc0.ne' hΛ.ne hV'0]
          exact hV'.1
      have hint1 : IntervalIntegrable (fun V' => dV (uC V', V') ^ 2) MeasureTheory.volume (VC p.1) p.2 := by
        rw [intervalIntegrable_iff_integrableOn_Icc_of_le hnd.le]
        exact ((hdV_cont.comp hcurve_cont.continuousOn hcurve_map).pow 2).integrableOn_Icc
      have hp2_neg : p.2 < 0 := ((SmallB151.regionIIV_iff hn1 c Λ uIn p).1 hp).2.2.2
      have hint2 : IntervalIntegrable (fun V' => Cpt ^ 2 * (-V') ^ pexp)
          MeasureTheory.volume (VC p.1) p.2 := by
        rw [intervalIntegrable_iff_integrableOn_Icc_of_le hnd.le]
        refine ContinuousOn.integrableOn_Icc ?_
        refine continuousOn_const.mul (continuous_neg.continuousOn.rpow_const ?_)
        intro V' hV'
        exact Or.inl (by linarith [hV'.2, hp2_neg])
      have hmono : ∫ V' in VC p.1..p.2, dV (uC V', V') ^ 2 ≤
          ∫ V' in VC p.1..p.2, Cpt ^ 2 * (-V') ^ pexp := by
        refine intervalIntegral.integral_mono_on hnd.le hint1 hint2 ?_
        intro V' hV'
        have h1 := hpt_bound V' hV'
        have hV'neg : V' < 0 := lt_of_le_of_lt hV'.2 hp2_neg
        have hsq : dV (uC V', V') ^ 2 ≤
            (Cpt * |V'| ^ ((n : ℝ) * (4 * (n : ℝ) - 1) / (6 * (n : ℝ) - 1))) ^ 2 := by
          rw [← sq_abs (dV (uC V', V'))]
          exact pow_le_pow_left₀ (abs_nonneg _) h1 2
        have hrhs : (Cpt * |V'| ^ ((n : ℝ) * (4 * (n : ℝ) - 1) / (6 * (n : ℝ) - 1))) ^ 2 =
            Cpt ^ 2 * (-V') ^ pexp := by
          have hV'pos : 0 < -V' := by linarith
          rw [abs_of_neg hV'neg, mul_pow, ← Real.rpow_natCast ((-V') ^ _), ← Real.rpow_mul hV'pos.le]
          congr 2
          dsimp [pexp]
          ring
        exact hsq.trans_eq hrhs
      have hint_bd := intervalIntegral_neg_rpow_le hpexp_pos hnd.le hp2_neg
      have hVC_pow : |VC p.1| ^ (pexp + 1) =
          KV ^ (pexp + 1) * |p.1| ^ (2 + (4 * (n : ℝ) - 1) / (4 * (n : ℝ) ^ 2)) := by
        rw [hKVc p.1, Real.mul_rpow hKV.le (by positivity), ← Real.rpow_mul (abs_nonneg p.1)]
        congr 2
        rw [mul_comm (2 - alphaC c)]
        exact dV_psi_integral_exponent hn hc
      calc ∫ V' in VC p.1..p.2, dV (uC V', V') ^ 2
          ≤ ∫ V' in VC p.1..p.2, Cpt ^ 2 * (-V') ^ pexp := hmono
        _ = Cpt ^ 2 * ∫ V' in VC p.1..p.2, (-V') ^ pexp :=
            intervalIntegral.integral_const_mul _ _
        _ ≤ Cpt ^ 2 * (|VC p.1| ^ (pexp + 1) / (pexp + 1)) := by
            gcongr
        _ = (Cpt ^ 2 * KV ^ (pexp + 1) / (pexp + 1)) *
              |p.1| ^ (2 + (4 * (n : ℝ) - 1) / (4 * (n : ℝ) ^ 2)) := by
            rw [hVC_pow]; ring
        _ ≤ C * |p.1| ^ (2 + (4 * (n : ℝ) - 1) / (4 * (n : ℝ) ^ 2)) := by
            have hle : Cpt ^ 2 * KV ^ (pexp + 1) / (pexp + 1) ≤ C := by
              dsimp [C]
              linarith [le_max_right Cpt (Cpt ^ 2 * KV ^ (pexp + 1) / (pexp + 1))]
            exact mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg (abs_nonneg p.1) _)
  · have hle := ((SmallB151.regionIIV_iff hn1 c Λ uIn p).1 hp).2.2.1
    have hdeg : VC p.1 = p.2 := le_antisymm hle (not_lt.mp hnd)
    obtain ⟨hDeq, huC⟩ := SmallB151.regionIIRect_degenerate hn hc hΛ hp hdeg
    have hD' : D = {(p.1, p.2)} := hDeq
    have hzV : ∀ q, partialV D ψ q = 0 := fun q => by
      rw [hD']
      exact (SmallB151.partial_zero_of_singleton ψ q).2
    refine ⟨?_, ?_⟩
    · intro V' hV'
      have hV'eq : V' = p.2 := le_antisymm hV'.2 (hdeg ▸ hV'.1)
      subst hV'eq
      change |partialV D ψ (uC p.2, p.2)| ≤ _
      rw [hzV, abs_zero]
      exact mul_nonneg hC_pos.le (Real.rpow_nonneg (abs_nonneg _) _)
    · rw [hdeg, intervalIntegral.integral_same]
      exact mul_nonneg hC_pos.le (Real.rpow_nonneg (abs_nonneg _) _)

/-- Graph node `P:energy-estimates-ii-proposition#boundary-term-dV-psi-on-C`
(`main-2026-12-04.tex` L.1512–1519), `C(n, |Λ|)` scope (using landed
`P:main-proposition-region-ii#data-on-curve-C` to supply `HasCurveCData` with constant `A(n, |Λ|)`),
conditional on `P:main-proposition-region-ii#scalar-approx-on-curve-C`. -/
theorem boundaryTermDVPsiOnC_of_inputs
    (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0)
    (hScalarApproxOnCurveC :
      ∀ A > 0, ∃ Us > 0, ∃ Cs > 0, ∀ c : ℝ, c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n) →
        ∀ uIn ∈ Set.Ico (-Us) 0, ∀ Ω2 r φ : ℝ × ℝ → ℝ,
          let RI := regionI c Λ uIn
          let R := regionII c Λ uIn
          let θC : ℝ → ℝ := fun v =>
            Real.sqrt (r (uCurve c Λ v, v)) * partialV RI φ (uCurve c Λ v, v) /
              partialV RI r (uCurve c Λ v, v)
          let φC : ℝ → ℝ := fun u => φ (u, vCurve c Λ u)
          let φa := phiA c Λ θC φC
          IsDoubleNullSolution 2 Λ RI Ω2 r φ →
          HasCurveCData c Λ uIn RI A Ω2 r φ →
          ContDiffOn ℝ 1 φa R ∧
          ∀ q ∈ curveC c Λ uIn,
            |partialV R φa q - partialV RI φ q| ≤ Cs * |partialV RI φ q| * |q.1| ^ (2 - alphaC c) ∧
            |partialU R φa q - partialU RI φ q| ≤ Cs * |partialU RI φ q| * |q.1| ^ (2 - alphaC c)) :
    ∃ U > 0, ∃ C > 0, ∀ c : ℝ, c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n) →
      ∀ uIn ∈ Set.Ico (-U) 0, ∀ p ∈ regionIIV n c Λ uIn,
        ∀ Ω2 r φ : ℝ × ℝ → ℝ,
          let RI := regionI c Λ uIn
          let D := regionIIRect n c Λ uIn p.1 p.2
          let Dv := (fun q : ℝ × ℝ => (q.1, -|q.2| ^ (2 * n))) '' D
          let VC : ℝ → ℝ := fun u' => coordV n (vCurve c Λ u')
          let uC : ℝ → ℝ := fun W => uCurve c Λ (-|W| ^ (2 * n))
          let θC : ℝ → ℝ := fun v =>
            Real.sqrt (r (uCurve c Λ v, v)) * partialV RI φ (uCurve c Λ v, v) /
              partialV RI r (uCurve c Λ v, v)
          let φC : ℝ → ℝ := fun u => φ (u, vCurve c Λ u)
          let φa := phiA c Λ θC φC
          let w : ℝ × ℝ → ℝ × ℝ := fun q => (q.1, -|q.2| ^ (2 * n))
          let ψ : ℝ × ℝ → ℝ := fun q => φ (w q) - φa (w q)
          let dV := partialV D ψ
          IsDoubleNullSolution 2 Λ RI Ω2 r φ →
          HasCenterData RI (phiCenterLog c) Ω2 r φ →
          IsDoubleNullSolution 2 Λ (RI ∪ Dv) Ω2 r φ →
          |dV (uC p.2, p.2)| ≤ C * |p.2| ^ ((n : ℝ) * (4 * (n : ℝ) - 1) / (6 * (n : ℝ) - 1)) ∧
          (∫ V' in VC p.1..p.2, dV (uC V', V') ^ 2) ≤
            C * |p.1| ^ (2 + (4 * (n : ℝ) - 1) / (4 * (n : ℝ) ^ 2)) := by
  obtain ⟨Ud, hUd, A, hA, hdata_unif⟩ := hasCurveCData_uniform hn hΛ
  obtain ⟨Ub, hUb, C, hC, H⟩ :=
    boundaryTermDVPsiOnC_of_curveData_of_inputs n hn Λ hΛ A hA (hScalarApproxOnCurveC A hA)
  refine ⟨min Ub Ud, lt_min hUb hUd, C, hC, ?_⟩
  intro c hc uIn huIn p hp Ω2 r φ RI D Dv VC uC θC φC φa w ψ dV hRI hcenter hS
  have huIn_b : uIn ∈ Set.Ico (-Ub) 0 := ⟨by linarith [huIn.1, min_le_left Ub Ud], huIn.2⟩
  have huIn_d : uIn ∈ Set.Ico (-Ud) 0 := ⟨by linarith [huIn.1, min_le_right Ub Ud], huIn.2⟩
  have hdata := hdata_unif c hc uIn huIn_d Ω2 r φ hRI hcenter
  obtain ⟨hpt, hint⟩ := H c hc uIn huIn_b p hp Ω2 r φ hRI hS hdata
  have hp2_mem : p.2 ∈ Set.Icc (VC p.1) p.2 :=
    ⟨((SmallB151.regionIIV_iff (by omega) c Λ uIn p).1 hp).2.2.1, le_rfl⟩
  exact ⟨hpt p.2 hp2_mem, hint⟩

/-- Graph node `P:energy-estimates-ii-proposition#boundary-term-du-psi-on-C`
(`main-2026-12-04.tex` L.1522–1528), parameterized by the `HasCurveCData` constant `A > 0`
(for direct consumption by Proposition 4.2 `regionIIEnergyEstimate`) and conditional on
`P:main-proposition-region-ii#scalar-approx-on-curve-C`:
for any `(u, V) ∈ ℛ^II_V`,
`|∂_u ψ|(u', V_𝒞(u')) ≲ |u'|^{1 - α}` on `[u, u_𝒞(V)]` and
`∫_u^{u_𝒞(V)} |u'|^{c²} (∂_u ψ)²(u', V_𝒞(u')) du' ≲ |u|^{3 + c² - 2α} = |u|^{(5n - 1)/(2n²)}`. -/
theorem boundaryTermDuPsiOnC_of_curveData_of_inputs
    (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0) (A : ℝ) (hA : 0 < A)
    (hScalarApproxOnCurveC :
      ∃ Us > 0, ∃ Cs > 0, ∀ c : ℝ, c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n) →
        ∀ uIn ∈ Set.Ico (-Us) 0, ∀ Ω2 r φ : ℝ × ℝ → ℝ,
          let RI := regionI c Λ uIn
          let R := regionII c Λ uIn
          let θC : ℝ → ℝ := fun v =>
            Real.sqrt (r (uCurve c Λ v, v)) * partialV RI φ (uCurve c Λ v, v) /
              partialV RI r (uCurve c Λ v, v)
          let φC : ℝ → ℝ := fun u => φ (u, vCurve c Λ u)
          let φa := phiA c Λ θC φC
          IsDoubleNullSolution 2 Λ RI Ω2 r φ →
          HasCurveCData c Λ uIn RI A Ω2 r φ →
          ContDiffOn ℝ 1 φa R ∧
          ∀ q ∈ curveC c Λ uIn,
            |partialV R φa q - partialV RI φ q| ≤ Cs * |partialV RI φ q| * |q.1| ^ (2 - alphaC c) ∧
            |partialU R φa q - partialU RI φ q| ≤ Cs * |partialU RI φ q| * |q.1| ^ (2 - alphaC c)) :
    ∃ U > 0, ∃ C > 0, ∀ c : ℝ, c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n) →
      ∀ uIn ∈ Set.Ico (-U) 0, ∀ p ∈ regionIIV n c Λ uIn,
        ∀ Ω2 r φ : ℝ × ℝ → ℝ,
          let RI := regionI c Λ uIn
          let D := regionIIRect n c Λ uIn p.1 p.2
          let Dv := (fun q : ℝ × ℝ => (q.1, -|q.2| ^ (2 * n))) '' D
          let VC : ℝ → ℝ := fun u' => coordV n (vCurve c Λ u')
          let uC : ℝ → ℝ := fun W => uCurve c Λ (-|W| ^ (2 * n))
          let θC : ℝ → ℝ := fun v =>
            Real.sqrt (r (uCurve c Λ v, v)) * partialV RI φ (uCurve c Λ v, v) /
              partialV RI r (uCurve c Λ v, v)
          let φC : ℝ → ℝ := fun u => φ (u, vCurve c Λ u)
          let φa := phiA c Λ θC φC
          let w : ℝ × ℝ → ℝ × ℝ := fun q => (q.1, -|q.2| ^ (2 * n))
          let ψ : ℝ × ℝ → ℝ := fun q => φ (w q) - φa (w q)
          let dU := partialU D ψ
          IsDoubleNullSolution 2 Λ RI Ω2 r φ →
          IsDoubleNullSolution 2 Λ (RI ∪ Dv) Ω2 r φ →
          HasCurveCData c Λ uIn RI A Ω2 r φ →
          (∀ u' ∈ Set.Icc p.1 (uC p.2), |dU (u', VC u')| ≤ C * |u'| ^ (1 - alphaC c)) ∧
          (∫ u' in p.1..uC p.2, |u'| ^ (c ^ 2) * dU (u', VC u') ^ 2) ≤
            C * |p.1| ^ ((5 * (n : ℝ) - 1) / (2 * (n : ℝ) ^ 2)) ∧
          3 + c ^ 2 - 2 * alphaC c = (5 * (n : ℝ) - 1) / (2 * (n : ℝ) ^ 2) := by
  obtain ⟨Us, hUs, Cs, hCs, hApprox⟩ := hScalarApproxOnCurveC
  obtain ⟨U1, hU1, hUnit⟩ := curveC_unit_cutoff hn hΛ
  have hn1 : 1 ≤ n := by omega
  let qexp : ℝ := (5 * (n : ℝ) - 1) / (2 * (n : ℝ) ^ 2)
  have hqexp_pos : 0 < qexp := du_psi_integral_exponent_pos hn
  let Cpt : ℝ := Cs * (1 + A)
  have hCpt_nn : 0 ≤ Cpt := by dsimp [Cpt]; positivity
  let C : ℝ := max Cpt (Cpt ^ 2 / qexp) + 1
  have hC_pos : 0 < C := by
    have : 0 ≤ max Cpt (Cpt ^ 2 / qexp) := le_max_of_le_left hCpt_nn
    linarith
  refine ⟨min Us U1, lt_min hUs hU1, C, hC_pos, ?_⟩
  intro c hc uIn huIn p hp Ω2 r φ RI D Dv VC uC θC φC φa w ψ dU hRI hS hdata
  have huIn_s : uIn ∈ Set.Ico (-Us) 0 :=
    ⟨by linarith [huIn.1, min_le_left Us U1], huIn.2⟩
  have huIn_1 : uIn ∈ Set.Ico (-U1) 0 :=
    ⟨by linarith [huIn.1, min_le_right Us U1], huIn.2⟩
  obtain ⟨hφa_C1, hCapprox⟩ := hApprox c hc uIn huIn_s Ω2 r φ hRI hdata
  obtain ⟨hc1, hc2, hc0, _⟩ := csq_bounds_of_eq hn hc
  by_cases hnd : VC p.1 < p.2
  · obtain ⟨hD_ud, _, _, _, hsegU⟩ := SmallB151.regionIIRect_geometry hn hc hΛ hp hnd
    have hmapS : MapsTo w D (RI ∪ Dv) := fun q hq => Or.inr ⟨q, hq, rfl⟩
    have hmapR : MapsTo w D (regionII c Λ uIn) := chartW_mapsTo_regionII hn1 c Λ uIn p.1 p.2
    have hD_neg2 : ∀ q ∈ D, q.2 < 0 := by
      intro q hq
      have hqV : q ∈ regionIIV n c Λ uIn := hq.1
      exact ((SmallB151.regionIIV_iff hn1 c Λ uIn q).1 hqV).2.2.2
    have hφ_S : ContDiffOn ℝ 2 φ (RI ∪ Dv) := hS.2.2.2.2.1
    have hψ_C1 : ContDiffOn ℝ 1 ψ D :=
      contDiffOn_pullback_sub hD_neg2 hmapS hmapR (hφ_S.of_le (by norm_num)) hφa_C1
    have hdU_cont : ContinuousOn dU D :=
      (DoubleNull.contDiffOn_partialU (n := 0) (by simpa using hψ_C1) hD_ud).continuousOn
    have huC_gt : p.1 < uC p.2 := by
      have hsm := SmallB151.VC_strictMonoOn hn hc hΛ
      have hu0 : p.1 ≤ 0 := ((SmallB151.regionIIV_iff hn1 c Λ uIn p).1 hp).2.1.le
      have huC0 : uC p.2 ≤ 0 := SmallB151.uCurve_nonpos _ _ _
      have hp20 : p.2 ≤ 0 := ((SmallB151.regionIIV_iff hn1 c Λ uIn p).1 hp).2.2.2.le
      rw [← hsm.lt_iff_lt hu0 huC0, SmallB151.VC_uC n hn1 hc0.ne' hΛ.ne hp20]
      exact hnd
    have hcurve_map : MapsTo (fun u' : ℝ => (u', VC u')) (Set.Icc p.1 (uC p.2)) D := by
      intro u' hu'
      have hle_V : VC u' ≤ p.2 := by
        have hsm := SmallB151.VC_strictMonoOn hn hc hΛ
        have huC0 : uC p.2 ≤ 0 := SmallB151.uCurve_nonpos _ _ _
        have hu'0 : u' ≤ 0 := hu'.2.trans huC0
        have hp20 : p.2 ≤ 0 := ((SmallB151.regionIIV_iff hn1 c Λ uIn p).1 hp).2.2.2.le
        have h1 := (hsm.le_iff_le hu'0 huC0).2 hu'.2
        rwa [SmallB151.VC_uC n hn1 hc0.ne' hΛ.ne hp20] at h1
      apply hsegU u' (by rw [uIcc_of_le huC_gt.le]; exact hu')
      rw [uIcc_of_le hle_V]
      exact left_mem_Icc.2 hle_V
    have hpt_bound : ∀ u' ∈ Set.Icc p.1 (uC p.2), |dU (u', VC u')| ≤ Cpt * |u'| ^ (1 - alphaC c) := by
      intro u' hu'
      have hmemD : (u', VC u') ∈ D := hcurve_map hu'
      have hVC_neg : VC u' < 0 := hD_neg2 _ hmemD
      have hqC : w (u', VC u') ∈ curveC c Λ uIn := by
        rw [show w (u', VC u') = (u', vCurve c Λ u') from chartW_on_curveC_VC hn1 c Λ u']
        exact mem_curveC_of_u_interval hn hΛ hp hu'.1 hu'.2
      have hqC_RI : w (u', VC u') ∈ RI := by
        obtain ⟨_, hq2⟩ := hUnit c hc uIn huIn_1 _ hqC
        obtain ⟨⟨huIn_le, hu_neg⟩, hv_eq⟩ := Riid288.mem_curveC_iff_vCurve.1 hqC
        have hle1 : (w (u', VC u')).1 ≤ (w (u', VC u')).2 := by
          have hvneg : (w (u', VC u')).2 < 0 := by
            rw [hv_eq, Riid288.vCurve_eq hc0]
            exact neg_neg_of_pos (mul_pos (Riid288.curveK_pos c hΛ)
              (Real.rpow_pos_of_pos (abs_pos.mpr hu_neg.ne) _))
          rw [abs_of_neg hu_neg, abs_of_neg hvneg] at hq2
          linarith
        exact ⟨huIn_le, hu_neg, hle1, le_of_eq hv_eq⟩
      have hchain := (partials_pullback_sub (hD_ud.uniqueDiffWithinAt hmemD) hVC_neg hmapS hmapR
        (((hφ_S.of_le (by norm_num)).differentiableOn one_ne_zero) _ (hmapS hmemD))
        ((hφa_C1.differentiableOn one_ne_zero) _ (hmapR hmemD))).1
      have hRI_eq : partialU (RI ∪ Dv) φ (w (u', VC u')) =
          partialU RI φ (w (u', VC u')) :=
        partialU_union_eq_regionI hRI.2.1 ((hφ_S.of_le (by norm_num)).differentiableOn one_ne_zero) hqC_RI
      obtain ⟨hq1_le, hq2_le⟩ := hUnit c hc uIn huIn_1 _ hqC
      have huv_bd := duPsi_uv_curveC_bound hc1 hc2 hΛ hA hCs.le hdata hqC hq1_le hq2_le (hCapprox _ hqC).2
      change dU (u', VC u') = partialU (RI ∪ Dv) φ (w (u', VC u')) -
        partialU (regionII c Λ uIn) φa (w (u', VC u')) at hchain
      rw [hchain, hRI_eq]
      exact huv_bd
    refine ⟨?_, ?_, du_psi_integral_exponent hn hc⟩
    · intro u' hu'
      have h1 := hpt_bound u' hu'
      have hle : Cpt ≤ C := by dsimp [C]; linarith [le_max_left Cpt (Cpt ^ 2 / qexp)]
      exact h1.trans (mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg (abs_nonneg u') _))
    · have hVC_cont : Continuous VC := by
        obtain ⟨K, _, hKeq⟩ := SmallB151.VC_eq_neg n hn1 c hc Λ hΛ
        rw [show VC = fun x => -(K * |x| ^ (2 - alphaC c)) from funext hKeq]
        exact SmallB151.continuous_negPow (Riid288.curveC_exponents hc1 hc2).2.1.le
      have hcurve_cont : Continuous (fun u' : ℝ => (u', VC u')) := continuous_id.prodMk hVC_cont
      have hweight_cont : Continuous (fun u' : ℝ => |u'| ^ (c ^ 2)) :=
        continuous_abs.rpow_const (fun _ => Or.inr hc0.le)
      have hint1 : IntervalIntegrable (fun u' => |u'| ^ (c ^ 2) * dU (u', VC u') ^ 2)
          MeasureTheory.volume p.1 (uC p.2) := by
        rw [intervalIntegrable_iff_integrableOn_Icc_of_le huC_gt.le]
        exact (hweight_cont.continuousOn.mul
          ((hdU_cont.comp hcurve_cont.continuousOn hcurve_map).pow 2)).integrableOn_Icc
      have hp20 : p.2 < 0 := ((SmallB151.regionIIV_iff hn1 c Λ uIn p).1 hp).2.2.2
      have huC_neg : uC p.2 < 0 :=
        SmallB151.uCurve_neg hΛ.ne (neg_neg_of_pos (pow_pos (abs_pos.mpr hp20.ne) _)).ne
      have hint2 : IntervalIntegrable (fun u' => Cpt ^ 2 * (-u') ^ (qexp - 1))
          MeasureTheory.volume p.1 (uC p.2) := by
        rw [intervalIntegrable_iff_integrableOn_Icc_of_le huC_gt.le]
        refine ContinuousOn.integrableOn_Icc ?_
        refine continuousOn_const.mul (continuous_neg.continuousOn.rpow_const ?_)
        intro u' hu'
        exact Or.inl (by linarith [hu'.2, huC_neg])
      have hmono : ∫ u' in p.1..uC p.2, |u'| ^ (c ^ 2) * dU (u', VC u') ^ 2 ≤
          ∫ u' in p.1..uC p.2, Cpt ^ 2 * (-u') ^ (qexp - 1) := by
        refine intervalIntegral.integral_mono_on huC_gt.le hint1 hint2 ?_
        intro u' hu'
        have h1 := hpt_bound u' hu'
        have hu'neg : u' < 0 := lt_of_le_of_lt hu'.2 huC_neg
        have hu'pos : 0 < -u' := by linarith
        have hsq : |u'| ^ (c ^ 2) * dU (u', VC u') ^ 2 ≤
            |u'| ^ (c ^ 2) * (Cpt * |u'| ^ (1 - alphaC c)) ^ 2 := by
          refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (abs_nonneg u') _)
          rw [← sq_abs (dU (u', VC u'))]
          exact pow_le_pow_left₀ (abs_nonneg _) h1 2
        have hrhs : |u'| ^ (c ^ 2) * (Cpt * |u'| ^ (1 - alphaC c)) ^ 2 =
            Cpt ^ 2 * (-u') ^ (qexp - 1) := by
          rw [abs_of_neg hu'neg, mul_pow, ← Real.rpow_natCast ((-u') ^ _),
            ← Real.rpow_mul hu'pos.le]
          calc (-u') ^ (c ^ 2) * (Cpt ^ 2 * (-u') ^ ((1 - alphaC c) * ↑2))
              = Cpt ^ 2 * ((-u') ^ (c ^ 2) * (-u') ^ ((1 - alphaC c) * ↑2)) := by ring
            _ = Cpt ^ 2 * (-u') ^ (c ^ 2 + (1 - alphaC c) * ↑2) := by
              rw [← Real.rpow_add hu'pos]
            _ = Cpt ^ 2 * (-u') ^ (qexp - 1) := by
              congr 2
              have hduexp := du_psi_integral_exponent hn hc
              dsimp [qexp]
              linarith
        exact hsq.trans_eq hrhs
      have hint_bd := intervalIntegral_neg_rpow_sub_one_le hqexp_pos huC_gt.le huC_neg
      calc ∫ u' in p.1..uC p.2, |u'| ^ (c ^ 2) * dU (u', VC u') ^ 2
          ≤ ∫ u' in p.1..uC p.2, Cpt ^ 2 * (-u') ^ (qexp - 1) := hmono
        _ = Cpt ^ 2 * ∫ u' in p.1..uC p.2, (-u') ^ (qexp - 1) :=
            intervalIntegral.integral_const_mul _ _
        _ ≤ Cpt ^ 2 * (|p.1| ^ qexp / qexp) := by gcongr
        _ = (Cpt ^ 2 / qexp) * |p.1| ^ qexp := by ring
        _ ≤ C * |p.1| ^ qexp := by
            have hle : Cpt ^ 2 / qexp ≤ C := by
              dsimp [C]
              linarith [le_max_right Cpt (Cpt ^ 2 / qexp)]
            exact mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg (abs_nonneg p.1) _)
  · have hle := ((SmallB151.regionIIV_iff hn1 c Λ uIn p).1 hp).2.2.1
    have hdeg : VC p.1 = p.2 := le_antisymm hle (not_lt.mp hnd)
    obtain ⟨hDeq, huC⟩ := SmallB151.regionIIRect_degenerate hn hc hΛ hp hdeg
    have hD' : D = {(p.1, p.2)} := hDeq
    have hzU : ∀ q, partialU D ψ q = 0 := fun q => by
      rw [hD']
      exact (SmallB151.partial_zero_of_singleton ψ q).1
    refine ⟨?_, ?_, du_psi_integral_exponent hn hc⟩
    · intro u' hu'
      have hu'eq : u' = p.1 := le_antisymm (huC ▸ hu'.2) hu'.1
      subst hu'eq
      change |partialU D ψ (p.1, VC p.1)| ≤ _
      rw [hzU, abs_zero]
      exact mul_nonneg hC_pos.le (Real.rpow_nonneg (abs_nonneg _) _)
    · dsimp [uC]
      rw [huC, intervalIntegral.integral_same]
      exact mul_nonneg hC_pos.le (Real.rpow_nonneg (abs_nonneg _) _)

/-- Graph node `P:energy-estimates-ii-proposition#boundary-term-du-psi-on-C`
(`main-2026-12-04.tex` L.1522–1528), `C(n, |Λ|)` scope (using landed
`P:main-proposition-region-ii#data-on-curve-C` to supply `HasCurveCData` with constant `A(n, |Λ|)`),
conditional on `P:main-proposition-region-ii#scalar-approx-on-curve-C`. -/
theorem boundaryTermDuPsiOnC_of_inputs
    (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0)
    (hScalarApproxOnCurveC :
      ∀ A > 0, ∃ Us > 0, ∃ Cs > 0, ∀ c : ℝ, c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n) →
        ∀ uIn ∈ Set.Ico (-Us) 0, ∀ Ω2 r φ : ℝ × ℝ → ℝ,
          let RI := regionI c Λ uIn
          let R := regionII c Λ uIn
          let θC : ℝ → ℝ := fun v =>
            Real.sqrt (r (uCurve c Λ v, v)) * partialV RI φ (uCurve c Λ v, v) /
              partialV RI r (uCurve c Λ v, v)
          let φC : ℝ → ℝ := fun u => φ (u, vCurve c Λ u)
          let φa := phiA c Λ θC φC
          IsDoubleNullSolution 2 Λ RI Ω2 r φ →
          HasCurveCData c Λ uIn RI A Ω2 r φ →
          ContDiffOn ℝ 1 φa R ∧
          ∀ q ∈ curveC c Λ uIn,
            |partialV R φa q - partialV RI φ q| ≤ Cs * |partialV RI φ q| * |q.1| ^ (2 - alphaC c) ∧
            |partialU R φa q - partialU RI φ q| ≤ Cs * |partialU RI φ q| * |q.1| ^ (2 - alphaC c)) :
    ∃ U > 0, ∃ C > 0, ∀ c : ℝ, c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n) →
      ∀ uIn ∈ Set.Ico (-U) 0, ∀ p ∈ regionIIV n c Λ uIn,
        ∀ Ω2 r φ : ℝ × ℝ → ℝ,
          let RI := regionI c Λ uIn
          let D := regionIIRect n c Λ uIn p.1 p.2
          let Dv := (fun q : ℝ × ℝ => (q.1, -|q.2| ^ (2 * n))) '' D
          let VC : ℝ → ℝ := fun u' => coordV n (vCurve c Λ u')
          let uC : ℝ → ℝ := fun W => uCurve c Λ (-|W| ^ (2 * n))
          let θC : ℝ → ℝ := fun v =>
            Real.sqrt (r (uCurve c Λ v, v)) * partialV RI φ (uCurve c Λ v, v) /
              partialV RI r (uCurve c Λ v, v)
          let φC : ℝ → ℝ := fun u => φ (u, vCurve c Λ u)
          let φa := phiA c Λ θC φC
          let w : ℝ × ℝ → ℝ × ℝ := fun q => (q.1, -|q.2| ^ (2 * n))
          let ψ : ℝ × ℝ → ℝ := fun q => φ (w q) - φa (w q)
          let dU := partialU D ψ
          IsDoubleNullSolution 2 Λ RI Ω2 r φ →
          HasCenterData RI (phiCenterLog c) Ω2 r φ →
          IsDoubleNullSolution 2 Λ (RI ∪ Dv) Ω2 r φ →
          (∀ u' ∈ Set.Icc p.1 (uC p.2), |dU (u', VC u')| ≤ C * |u'| ^ (1 - alphaC c)) ∧
          (∫ u' in p.1..uC p.2, |u'| ^ (c ^ 2) * dU (u', VC u') ^ 2) ≤
            C * |p.1| ^ ((5 * (n : ℝ) - 1) / (2 * (n : ℝ) ^ 2)) ∧
          3 + c ^ 2 - 2 * alphaC c = (5 * (n : ℝ) - 1) / (2 * (n : ℝ) ^ 2) := by
  obtain ⟨Ud, hUd, A, hA, hdata_unif⟩ := hasCurveCData_uniform hn hΛ
  obtain ⟨Ub, hUb, C, hC, H⟩ :=
    boundaryTermDuPsiOnC_of_curveData_of_inputs n hn Λ hΛ A hA (hScalarApproxOnCurveC A hA)
  refine ⟨min Ub Ud, lt_min hUb hUd, C, hC, ?_⟩
  intro c hc uIn huIn p hp Ω2 r φ RI D Dv VC uC θC φC φa w ψ dU hRI hcenter hS
  have huIn_b : uIn ∈ Set.Ico (-Ub) 0 := ⟨by linarith [huIn.1, min_le_left Ub Ud], huIn.2⟩
  have huIn_d : uIn ∈ Set.Ico (-Ud) 0 := ⟨by linarith [huIn.1, min_le_right Ub Ud], huIn.2⟩
  have hdata := hdata_unif c hc uIn huIn_d Ω2 r φ hRI hcenter
  exact H c hc uIn huIn_b p hp Ω2 r φ hRI hS hdata

end MainTargets

end CriticalCollapse.Eiib299
