module

public import Mathlib
public import CriticalCollapse.Proofs.SmallB151.RegionIIEnergy
public import CriticalCollapse.Proofs.Rii283.BoundaryTerms

@[expose] public section

/-!
# Proposition 4.2 (`P:energy-estimates-ii-proposition`): energy estimates in `ℛ^II`

Assembles `P:energy-estimates-ii-proposition` (`source/amendments/main-2026-12-04.tex`
L.1499–1530) from its four graph step dependencies:
* `P:energy-estimates-ii-proposition#energy-identity-dV-and-integration`
  (`SmallB151.regionII_energyIdentityDV`),
* `P:energy-estimates-ii-proposition#boundary-term-dV-psi-on-C`
  (`Rii283.Universal.boundaryTermDVPsiOnC` / `boundaryTermDVPsiOnC_of_curveData`),
* `P:energy-estimates-ii-proposition#energy-identity-du-and-integration`
  (`SmallB151.regionII_energyIdentityDu`),
* `P:energy-estimates-ii-proposition#boundary-term-du-psi-on-C`
  (`Rii283.Universal.boundaryTermDuPsiOnC` / `boundaryTermDuPsiOnC_of_curveData`).

Structure:
1. Section `FubiniAndIntegrability`: compactness, slice integrability, and the Fubini swap
   `regionIIRect_fubini_swap` on `ℛ^II_{u,V}` (`main-2026-12-04.tex` L.1494–1496).
2. Section `AbstractAssembly`: `energyEstimatesII_of_boundaryBounds` (root export for
   `P:energy-estimates-ii-proposition`) combining the two energy identities, Fubini swap, and
   the two boundary-integral hypotheses on `𝒞` for any `C²` function `ψ` and arbitrary `Err`
   solving `(wave eq for psi II)` on `ℛ^II_{u,V}` (deriving `ContinuousOn Err D` from `ψ ∈ C²`
   and the displayed equation).
3. Section `RootAssembly` (separately named concrete/conditional assemblies):
   * `energyEstimatesIIProposition`: `C(n, |Λ|)`-scoped concrete assembly from the four DEPS
     for `ψ = φ ∘ w - φ_a ∘ w`.
   * `energyEstimatesIIProposition_of_curveData`: `HasCurveCData ... A`-parameterized variant
     with `C(n, |Λ|, A)`.
   * `regionIIEnergyEstimate_of_inputs`: conditional assembly matching the frozen Section 4
     `CriticalCollapse.regionIIEnergyEstimate` signature, parameterized by an explicit witness
     discharging `ContDiffOn ℝ 2 ψ D` and `(wave eq for psi II)` on `D`.
-/

namespace CriticalCollapse.Eii303

open Set MeasureTheory intervalIntegral

section FubiniAndIntegrability

lemma continuous_VC {n : ℕ} (hn : 4 ≤ n) {c : ℝ}
    (hcn : c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n)) {Λ : ℝ} (hΛ : Λ < 0) :
    Continuous (fun x => coordV n (vCurve c Λ x)) := by
  obtain ⟨K, _, hKeq⟩ := SmallB151.VC_eq_neg n (by omega) c hcn Λ hΛ
  have hγ := SmallB151.two_sub_alphaC_mem n hn c hcn
  rw [show (fun x => coordV n (vCurve c Λ x)) = fun x => -(K * |x| ^ (2 - alphaC c)) from
    funext hKeq]
  exact SmallB151.continuous_negPow hγ.1.le

lemma continuous_uC (c Λ : ℝ) (n : ℕ) :
    Continuous (fun W => uCurve c Λ (-|W| ^ (2 * n))) := by
  have hexp_nn : 0 ≤ c ^ 2 / (c ^ 2 + alphaC c) := by
    unfold alphaC
    positivity
  have h1 : Continuous (fun W : ℝ => |-|W| ^ (2 * n)| ^ (c ^ 2 / (c ^ 2 + alphaC c))) :=
    ((continuous_abs.pow (2 * n)).neg.abs).rpow_const (fun _ => Or.inr hexp_nn)
  unfold uCurve
  exact (h1.const_mul _).neg

lemma regionIIRect_isClosed {n : ℕ} (hn : 4 ≤ n) {c : ℝ}
    (hcn : c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n)) {Λ : ℝ} (hΛ : Λ < 0) {uIn u V : ℝ}
    (hp : ((u, V) : ℝ × ℝ) ∈ regionIIV n c Λ uIn) :
    IsClosed (regionIIRect n c Λ uIn u V) := by
  have hn1 : 1 ≤ n := by omega
  rw [SmallB151.regionIIRect_eq hn1 hΛ.ne hp]
  have hVC := continuous_VC hn hcn hΛ
  have h1 : IsClosed {q : ℝ × ℝ | u ≤ q.1} := isClosed_le continuous_const continuous_fst
  have h2 : IsClosed {q : ℝ × ℝ | q.1 ≤ uCurve c Λ (-|V| ^ (2 * n))} :=
    isClosed_le continuous_fst continuous_const
  have h3 : IsClosed {q : ℝ × ℝ | coordV n (vCurve c Λ q.1) ≤ q.2} :=
    isClosed_le (hVC.comp continuous_fst) continuous_snd
  have h4 : IsClosed {q : ℝ × ℝ | q.2 ≤ V} := isClosed_le continuous_snd continuous_const
  have hset : SmallB151.curviTriangle (fun x => coordV n (vCurve c Λ x)) u
      (uCurve c Λ (-|V| ^ (2 * n))) V =
      ({q : ℝ × ℝ | u ≤ q.1} ∩ {q : ℝ × ℝ | q.1 ≤ uCurve c Λ (-|V| ^ (2 * n))}) ∩
      ({q : ℝ × ℝ | coordV n (vCurve c Λ q.1) ≤ q.2} ∩ {q : ℝ × ℝ | q.2 ≤ V}) := by
    ext q
    simp [SmallB151.curviTriangle, and_assoc]
  rw [hset]
  exact (h1.inter h2).inter (h3.inter h4)

lemma regionIIRect_subset_box {n : ℕ} (hn : 4 ≤ n) {c : ℝ}
    (hcn : c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n)) {Λ : ℝ} (hΛ : Λ < 0) {uIn u V : ℝ}
    (hp : ((u, V) : ℝ × ℝ) ∈ regionIIV n c Λ uIn) :
    regionIIRect n c Λ uIn u V ⊆
      Icc u (uCurve c Λ (-|V| ^ (2 * n))) ×ˢ Icc (coordV n (vCurve c Λ u)) V := by
  have hn1 : 1 ≤ n := by omega
  have hsm := SmallB151.VC_strictMonoOn hn hcn hΛ
  obtain ⟨_, hu0, _, hV0⟩ := (SmallB151.regionIIV_iff hn1 c Λ uIn (u, V)).1 hp
  change u < 0 at hu0
  change V < 0 at hV0
  have hb0 : uCurve c Λ (-|V| ^ (2 * n)) ≤ 0 := SmallB151.uCurve_nonpos _ _ _
  intro q hq
  rw [SmallB151.regionIIRect_eq hn1 hΛ.ne hp] at hq
  rcases hq with ⟨hq1, hq2, hq3, hq4⟩
  have hqVC : coordV n (vCurve c Λ u) ≤ coordV n (vCurve c Λ q.1) :=
    (hsm.le_iff_le hu0.le (hq2.trans hb0)).2 hq1
  exact ⟨⟨hq1, hq2⟩, ⟨hqVC.trans hq3, hq4⟩⟩

lemma regionIIRect_isCompact {n : ℕ} (hn : 4 ≤ n) {c : ℝ}
    (hcn : c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n)) {Λ : ℝ} (hΛ : Λ < 0) {uIn u V : ℝ}
    (hp : ((u, V) : ℝ × ℝ) ∈ regionIIV n c Λ uIn) :
    IsCompact (regionIIRect n c Λ uIn u V) :=
  (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset
    (regionIIRect_isClosed hn hcn hΛ hp) (regionIIRect_subset_box hn hcn hΛ hp)

lemma regionIIRect_endpoints_lt {n : ℕ} (hn : 4 ≤ n) {c : ℝ}
    (hcn : c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n)) {Λ : ℝ} (hΛ : Λ < 0) {uIn u V : ℝ}
    (hp : ((u, V) : ℝ × ℝ) ∈ regionIIV n c Λ uIn) (hnd : coordV n (vCurve c Λ u) < V) :
    u < uCurve c Λ (-|V| ^ (2 * n)) := by
  have hn1 : 1 ≤ n := by omega
  have hc0 : c ^ 2 ≠ 0 := by
    rw [hcn]
    have : (4 : ℝ) ≤ n := by exact_mod_cast hn
    apply div_ne_zero <;> linarith
  have hsm := SmallB151.VC_strictMonoOn hn hcn hΛ
  obtain ⟨_, hu0, _, hV0⟩ := (SmallB151.regionIIV_iff hn1 c Λ uIn (u, V)).1 hp
  change u < 0 at hu0
  change V < 0 at hV0
  have hb0 : uCurve c Λ (-|V| ^ (2 * n)) ≤ 0 := SmallB151.uCurve_nonpos _ _ _
  rw [← hsm.lt_iff_lt hu0.le hb0, SmallB151.VC_uC n hn1 hc0 hΛ.ne hV0.le]
  exact hnd

lemma regionIIRect_uC_bounds {n : ℕ} (hn : 4 ≤ n) {c : ℝ}
    (hcn : c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n)) {Λ : ℝ} (hΛ : Λ < 0) {uIn u V V' : ℝ}
    (hp : ((u, V) : ℝ × ℝ) ∈ regionIIV n c Λ uIn)
    (hV' : V' ∈ Icc (coordV n (vCurve c Λ u)) V) :
    u ≤ uCurve c Λ (-|V'| ^ (2 * n)) ∧
      uCurve c Λ (-|V'| ^ (2 * n)) ≤ uCurve c Λ (-|V| ^ (2 * n)) := by
  have hn1 : 1 ≤ n := by omega
  have hc0 : c ^ 2 ≠ 0 := by
    rw [hcn]
    have : (4 : ℝ) ≤ n := by exact_mod_cast hn
    apply div_ne_zero <;> linarith
  have hsm := SmallB151.VC_strictMonoOn hn hcn hΛ
  obtain ⟨_, hu0, _, hV0⟩ := (SmallB151.regionIIV_iff hn1 c Λ uIn (u, V)).1 hp
  change u < 0 at hu0
  change V < 0 at hV0
  have hV'0 : V' ≤ 0 := hV'.2.trans hV0.le
  have huC'0 : uCurve c Λ (-|V'| ^ (2 * n)) ≤ 0 := SmallB151.uCurve_nonpos _ _ _
  have huC0 : uCurve c Λ (-|V| ^ (2 * n)) ≤ 0 := SmallB151.uCurve_nonpos _ _ _
  constructor
  · rw [← hsm.le_iff_le hu0.le huC'0, SmallB151.VC_uC n hn1 hc0 hΛ.ne hV'0]
    exact hV'.1
  · rw [← hsm.le_iff_le huC'0 huC0, SmallB151.VC_uC n hn1 hc0 hΛ.ne hV'0,
      SmallB151.VC_uC n hn1 hc0 hΛ.ne hV0.le]
    exact hV'.2

lemma regionIIRect_VC_bounds {n : ℕ} (hn : 4 ≤ n) {c : ℝ}
    (hcn : c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n)) {Λ : ℝ} (hΛ : Λ < 0) {uIn u V u' : ℝ}
    (hp : ((u, V) : ℝ × ℝ) ∈ regionIIV n c Λ uIn)
    (hu' : u' ∈ Icc u (uCurve c Λ (-|V| ^ (2 * n)))) :
    coordV n (vCurve c Λ u) ≤ coordV n (vCurve c Λ u') ∧
      coordV n (vCurve c Λ u') ≤ V := by
  have hn1 : 1 ≤ n := by omega
  have hc0 : c ^ 2 ≠ 0 := by
    rw [hcn]
    have : (4 : ℝ) ≤ n := by exact_mod_cast hn
    apply div_ne_zero <;> linarith
  have hsm := SmallB151.VC_strictMonoOn hn hcn hΛ
  obtain ⟨_, hu0, _, hV0⟩ := (SmallB151.regionIIV_iff hn1 c Λ uIn (u, V)).1 hp
  change u < 0 at hu0
  change V < 0 at hV0
  have huC0 : uCurve c Λ (-|V| ^ (2 * n)) ≤ 0 := SmallB151.uCurve_nonpos _ _ _
  have hu'0 : u' ≤ 0 := hu'.2.trans huC0
  constructor
  · exact (hsm.le_iff_le hu0.le hu'0).2 hu'.1
  · rw [← SmallB151.VC_uC n hn1 hc0 hΛ.ne hV0.le]
    exact (hsm.le_iff_le hu'0 huC0).2 hu'.2

lemma regionIIRect_indicator_u_integral {n : ℕ} (hn : 4 ≤ n) {c : ℝ}
    (hcn : c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n)) {Λ : ℝ} (hΛ : Λ < 0) {uIn u V V' : ℝ}
    (hp : ((u, V) : ℝ × ℝ) ∈ regionIIV n c Λ uIn)
    (hnd : coordV n (vCurve c Λ u) < V)
    (hV' : V' ∈ Icc (coordV n (vCurve c Λ u)) V)
    {F : ℝ × ℝ → ℝ} (hF : ContinuousOn F (regionIIRect n c Λ uIn u V)) :
    let D := regionIIRect n c Λ uIn u V
    let uC : ℝ → ℝ := fun W => uCurve c Λ (-|W| ^ (2 * n))
    IntervalIntegrable (fun u' => F (u', V')) volume u (uC V') ∧
    (∫ u' in u..uC V, D.indicator F (u', V')) = ∫ u' in u..uC V', F (u', V') := by
  intro D uC
  have hn1 : 1 ≤ n := by omega
  have hc0 : c ^ 2 ≠ 0 := by
    rw [hcn]
    have : (4 : ℝ) ≤ n := by exact_mod_cast hn
    apply div_ne_zero <;> linarith
  obtain ⟨_, hu0, _, hV0⟩ := (SmallB151.regionIIV_iff hn1 c Λ uIn (u, V)).1 hp
  change u < 0 at hu0
  change V < 0 at hV0
  have hsm := SmallB151.VC_strictMonoOn hn hcn hΛ
  obtain ⟨h1, h2⟩ := regionIIRect_uC_bounds hn hcn hΛ hp hV'
  have hV'0 : V' ≤ 0 := hV'.2.trans hV0.le
  obtain ⟨_, _, _, hsegV, _⟩ := SmallB151.regionIIRect_geometry hn hcn hΛ hp hnd
  have hmap : MapsTo (fun u' : ℝ => (u', V')) (Icc u (uC V')) D := by
    intro u' hu'
    apply hsegV V' (by rw [uIcc_of_le hnd.le]; exact hV')
    rw [uIcc_of_le h1]
    exact hu'
  have hcont_line : ContinuousOn (fun u' : ℝ => (u', V')) (Icc u (uC V')) :=
    (continuous_id.prodMk continuous_const).continuousOn
  have hintF : IntervalIntegrable (fun u' => F (u', V')) volume u (uC V') := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le h1]
    exact (hF.comp hcont_line hmap).integrableOn_Icc
  refine ⟨hintF, ?_⟩
  have hint_left : IntervalIntegrable (fun u' => D.indicator F (u', V')) volume u (uC V') := by
    refine hintF.congr ?_
    intro u' hu'
    rw [uIoc_of_le h1] at hu'
    exact (Set.indicator_of_mem (hmap ⟨hu'.1.le, hu'.2⟩) F).symm
  have hint_right : IntervalIntegrable (fun u' => D.indicator F (u', V')) volume (uC V') (uC V) := by
    refine (intervalIntegrable_const (c := (0 : ℝ))).congr ?_
    intro u' hu'
    rw [uIoc_of_le h2] at hu'
    have hnot : (u', V') ∉ D := by
      intro hmem
      dsimp [D] at hmem
      rw [SmallB151.regionIIRect_eq hn1 hΛ.ne hp] at hmem
      rcases hmem with ⟨_, hq2, hq3, _⟩
      have huC'0 : uC V' ≤ 0 := SmallB151.uCurve_nonpos _ _ _
      have huC0 : uC V ≤ 0 := SmallB151.uCurve_nonpos _ _ _
      have hq1_0 : u' ≤ 0 := hq2.trans huC0
      have hltVC : V' < coordV n (vCurve c Λ u') := by
        rw [← SmallB151.VC_uC n hn1 hc0 hΛ.ne hV'0]
        exact (hsm.lt_iff_lt huC'0 hq1_0).2 hu'.1
      linarith
    exact (Set.indicator_of_notMem hnot F).symm
  rw [← intervalIntegral.integral_add_adjacent_intervals hint_left hint_right]
  have hleft_eq : (∫ u' in u..uC V', D.indicator F (u', V')) = ∫ u' in u..uC V', F (u', V') := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards with u'
    intro hu'
    rw [uIoc_of_le h1] at hu'
    exact Set.indicator_of_mem (hmap ⟨hu'.1.le, hu'.2⟩) F
  have hright_eq : (∫ u' in uC V'..uC V, D.indicator F (u', V')) = 0 := by
    have h0 : (∫ u' in uC V'..uC V, (0 : ℝ)) = 0 := by simp
    rw [← h0]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards with u'
    intro hu'
    rw [uIoc_of_le h2] at hu'
    have hnot : (u', V') ∉ D := by
      intro hmem
      dsimp [D] at hmem
      rw [SmallB151.regionIIRect_eq hn1 hΛ.ne hp] at hmem
      rcases hmem with ⟨_, hq2, hq3, _⟩
      have huC'0 : uC V' ≤ 0 := SmallB151.uCurve_nonpos _ _ _
      have huC0 : uC V ≤ 0 := SmallB151.uCurve_nonpos _ _ _
      have hq1_0 : u' ≤ 0 := hq2.trans huC0
      have hltVC : V' < coordV n (vCurve c Λ u') := by
        rw [← SmallB151.VC_uC n hn1 hc0 hΛ.ne hV'0]
        exact (hsm.lt_iff_lt huC'0 hq1_0).2 hu'.1
      linarith
    exact Set.indicator_of_notMem hnot F
  rw [hleft_eq, hright_eq, add_zero]

lemma regionIIRect_indicator_V_integral {n : ℕ} (hn : 4 ≤ n) {c : ℝ}
    (hcn : c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n)) {Λ : ℝ} (hΛ : Λ < 0) {uIn u V u' : ℝ}
    (hp : ((u, V) : ℝ × ℝ) ∈ regionIIV n c Λ uIn)
    (hnd : coordV n (vCurve c Λ u) < V)
    (hu' : u' ∈ Icc u (uCurve c Λ (-|V| ^ (2 * n))))
    {F : ℝ × ℝ → ℝ} (hF : ContinuousOn F (regionIIRect n c Λ uIn u V)) :
    let D := regionIIRect n c Λ uIn u V
    let VC : ℝ → ℝ := fun x => coordV n (vCurve c Λ x)
    IntervalIntegrable (fun V' => F (u', V')) volume (VC u') V ∧
    (∫ V' in VC u..V, D.indicator F (u', V')) = ∫ V' in VC u'..V, F (u', V') := by
  intro D VC
  have hn1 : 1 ≤ n := by omega
  obtain ⟨h1, h2⟩ := regionIIRect_VC_bounds hn hcn hΛ hp hu'
  have hub := regionIIRect_endpoints_lt hn hcn hΛ hp hnd
  obtain ⟨_, _, _, _, hsegU⟩ := SmallB151.regionIIRect_geometry hn hcn hΛ hp hnd
  have hmap : MapsTo (fun V' : ℝ => (u', V')) (Icc (VC u') V) D := by
    intro V' hV'
    apply hsegU u' (by rw [uIcc_of_le hub.le]; exact hu')
    rw [uIcc_of_le h2]
    exact hV'
  have hcont_line : ContinuousOn (fun V' : ℝ => (u', V')) (Icc (VC u') V) :=
    (continuous_const.prodMk continuous_id).continuousOn
  have hintF : IntervalIntegrable (fun V' => F (u', V')) volume (VC u') V := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le h2]
    exact (hF.comp hcont_line hmap).integrableOn_Icc
  refine ⟨hintF, ?_⟩
  have hae_ne : ∀ᵐ V' ∂volume, V' ≠ VC u' := by
    rw [ae_iff]
    simp
  have hint_left : IntervalIntegrable (fun V' => D.indicator F (u', V')) volume (VC u) (VC u') := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le h1]
    refine (integrableOn_const (C := (0 : ℝ)) (hs := measure_Ioc_lt_top.ne)).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae hae_ne] with V' hV' hne
    have hlt : V' < VC u' := lt_of_le_of_ne hV'.2 hne
    have hnot : (u', V') ∉ D := by
      intro hmem
      dsimp [D] at hmem
      rw [SmallB151.regionIIRect_eq hn1 hΛ.ne hp] at hmem
      rcases hmem with ⟨_, _, hq3, _⟩
      exact absurd hlt (not_lt.mpr hq3)
    exact (Set.indicator_of_notMem hnot F).symm
  have hint_right : IntervalIntegrable (fun V' => D.indicator F (u', V')) volume (VC u') V := by
    refine hintF.congr ?_
    intro V' hV'
    rw [uIoc_of_le h2] at hV'
    exact (Set.indicator_of_mem (hmap ⟨hV'.1.le, hV'.2⟩) F).symm
  rw [← intervalIntegral.integral_add_adjacent_intervals hint_left hint_right]
  have hleft_eq : (∫ V' in VC u..VC u', D.indicator F (u', V')) = 0 := by
    have h0 : (∫ V' in VC u..VC u', (0 : ℝ)) = 0 := by simp
    rw [← h0]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [hae_ne] with V' hne
    intro hV'
    rw [uIoc_of_le h1] at hV'
    have hlt : V' < VC u' := lt_of_le_of_ne hV'.2 hne
    have hnot : (u', V') ∉ D := by
      intro hmem
      dsimp [D] at hmem
      rw [SmallB151.regionIIRect_eq hn1 hΛ.ne hp] at hmem
      rcases hmem with ⟨_, _, hq3, _⟩
      exact absurd hlt (not_lt.mpr hq3)
    exact Set.indicator_of_notMem hnot F
  have hright_eq : (∫ V' in VC u'..V, D.indicator F (u', V')) = ∫ V' in VC u'..V, F (u', V') := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards with V'
    intro hV'
    rw [uIoc_of_le h2] at hV'
    exact Set.indicator_of_mem (hmap ⟨hV'.1.le, hV'.2⟩) F
  rw [hleft_eq, hright_eq, zero_add]

/-- Fubini swap and marginal integrability for any continuous integrand on a non-degenerate
curvilinear rectangle `D = regionIIRect n c Λ uIn u V` (`main-2026-12-04.tex` L.1496). -/
theorem regionIIRect_fubini_swap {n : ℕ} (hn : 4 ≤ n) {c : ℝ}
    (hcn : c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n)) {Λ : ℝ} (hΛ : Λ < 0) {uIn u V : ℝ}
    (hp : ((u, V) : ℝ × ℝ) ∈ regionIIV n c Λ uIn)
    (hnd : coordV n (vCurve c Λ u) < V)
    {F : ℝ × ℝ → ℝ} (hF : ContinuousOn F (regionIIRect n c Λ uIn u V)) :
    let uC : ℝ → ℝ := fun W => uCurve c Λ (-|W| ^ (2 * n))
    let VC : ℝ → ℝ := fun x => coordV n (vCurve c Λ x)
    IntervalIntegrable (fun V' => ∫ u' in u..uC V', F (u', V')) volume (VC u) V ∧
    IntervalIntegrable (fun u' => ∫ V' in VC u'..V, F (u', V')) volume u (uC V) ∧
    (∫ V' in VC u..V, ∫ u' in u..uC V', F (u', V')) =
      ∫ u' in u..uC V, ∫ V' in VC u'..V, F (u', V') := by
  intro uC VC
  set D := regionIIRect n c Λ uIn u V
  set B := Icc u (uC V) ×ˢ Icc (VC u) V
  have hD_closed : IsClosed D := regionIIRect_isClosed hn hcn hΛ hp
  have hD_compact : IsCompact D := regionIIRect_isCompact hn hcn hΛ hp
  have hD_sub_B : D ⊆ B := regionIIRect_subset_box hn hcn hΛ hp
  have hD_ne : D.Nonempty := ⟨(u, V), by
    have hn1 : 1 ≤ n := by omega
    dsimp [D]
    rw [SmallB151.regionIIRect_eq hn1 hΛ.ne hp]
    exact ⟨le_rfl, (regionIIRect_endpoints_lt hn hcn hΛ hp hnd).le, hnd.le, le_rfl⟩⟩
  obtain ⟨M, hM⟩ := hD_compact.exists_bound_of_continuousOn hF
  have h_aesm_D : AEStronglyMeasurable F (volume.restrict D) :=
    hF.aestronglyMeasurable hD_closed.measurableSet
  have h_aesm_ind : AEStronglyMeasurable (D.indicator F) volume :=
    (aestronglyMeasurable_indicator_iff hD_closed.measurableSet).mpr h_aesm_D
  have hB_compact : IsCompact B := isCompact_Icc.prod isCompact_Icc
  have hB_lt : (volume.restrict B) univ < ⊤ := by
    simpa [Measure.restrict_apply_univ] using hB_compact.measure_lt_top
  have : IsFiniteMeasure (volume.restrict B) := ⟨hB_lt⟩
  have h_const : Integrable (fun _ : ℝ × ℝ => max M 0) (volume.restrict B) :=
    integrable_const (max M 0)
  have h_ind_B : Integrable (D.indicator F) (volume.restrict B) := by
    refine h_const.mono' h_aesm_ind.restrict ?_
    filter_upwards with q
    by_cases hq : q ∈ D
    · simp only [Set.indicator_of_mem hq, Real.norm_eq_abs]
      exact (hM q hq).trans (le_max_left M 0)
    · simp only [Set.indicator_of_notMem hq, norm_zero]
      exact le_max_right M 0
  have h_Ioc_sub : Ioc u (uC V) ×ˢ Ioc (VC u) V ⊆ B :=
    Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self
  have h_ind_Ioc : Integrable (D.indicator F)
      ((volume.restrict (Ioc u (uC V))).prod (volume.restrict (Ioc (VC u) V))) := by
    rw [Measure.prod_restrict]
    exact h_ind_B.mono_measure (Measure.restrict_mono h_Ioc_sub le_rfl)
  have hub := regionIIRect_endpoints_lt hn hcn hΛ hp hnd
  have hint_right : IntervalIntegrable (fun V' => ∫ u' in u..uC V', F (u', V')) volume (VC u) V := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hnd.le, integrableOn_Icc_iff_integrableOn_Ioc]
    have h_marg : Integrable (fun V' => ∫ u' in Ioc u (uC V), D.indicator F (u', V'))
        (volume.restrict (Ioc (VC u) V)) := h_ind_Ioc.integral_prod_right
    refine h_marg.congr ((ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ fun V' hV' => ?_))
    dsimp only
    rw [← intervalIntegral.integral_of_le hub.le]
    exact (regionIIRect_indicator_u_integral hn hcn hΛ hp hnd ⟨hV'.1.le, hV'.2⟩ hF).2
  have hint_left : IntervalIntegrable (fun u' => ∫ V' in VC u'..V, F (u', V')) volume u (uC V) := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hub.le, integrableOn_Icc_iff_integrableOn_Ioc]
    have h_marg : Integrable (fun u' => ∫ V' in Ioc (VC u) V, D.indicator F (u', V'))
        (volume.restrict (Ioc u (uC V))) := h_ind_Ioc.integral_prod_left
    refine h_marg.congr ((ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ fun u' hu' => ?_))
    dsimp only
    rw [← intervalIntegral.integral_of_le hnd.le]
    exact (regionIIRect_indicator_V_integral hn hcn hΛ hp hnd ⟨hu'.1.le, hu'.2⟩ hF).2
  refine ⟨hint_right, hint_left, ?_⟩
  have hswap := MeasureTheory.integral_integral_swap (f := fun u' V' => D.indicator F (u', V')) h_ind_Ioc
  have h_lhs : (∫ V' in VC u..V, ∫ u' in u..uC V', F (u', V')) =
      ∫ V' in Ioc (VC u) V, ∫ u' in Ioc u (uC V), D.indicator F (u', V') := by
    rw [intervalIntegral.integral_of_le hnd.le]
    refine setIntegral_congr_fun measurableSet_Ioc fun V' hV' => ?_
    rw [← intervalIntegral.integral_of_le hub.le]
    exact (regionIIRect_indicator_u_integral hn hcn hΛ hp hnd ⟨hV'.1.le, hV'.2⟩ hF).2.symm
  have h_rhs : (∫ u' in u..uC V, ∫ V' in VC u'..V, F (u', V')) =
      ∫ u' in Ioc u (uC V), ∫ V' in Ioc (VC u) V, D.indicator F (u', V') := by
    rw [intervalIntegral.integral_of_le hub.le]
    refine setIntegral_congr_fun measurableSet_Ioc fun u' hu' => ?_
    rw [← intervalIntegral.integral_of_le hnd.le]
    exact (regionIIRect_indicator_V_integral hn hcn hΛ hp hnd ⟨hu'.1.le, hu'.2⟩ hF).2.symm
  rw [h_lhs, h_rhs, ← hswap]

lemma regionIIRect_iterated_u_mono {n : ℕ} (hn : 4 ≤ n) {c : ℝ}
    (hcn : c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n)) {Λ : ℝ} (hΛ : Λ < 0) {uIn u V : ℝ}
    (hp : ((u, V) : ℝ × ℝ) ∈ regionIIV n c Λ uIn)
    (hnd : coordV n (vCurve c Λ u) < V)
    {F G : ℝ × ℝ → ℝ}
    (hF : ContinuousOn F (regionIIRect n c Λ uIn u V))
    (hG : ContinuousOn G (regionIIRect n c Λ uIn u V))
    (hle : ∀ q ∈ regionIIRect n c Λ uIn u V, F q ≤ G q) :
    let uC : ℝ → ℝ := fun W => uCurve c Λ (-|W| ^ (2 * n))
    let VC : ℝ → ℝ := fun x => coordV n (vCurve c Λ x)
    (∫ u' in u..uC V, ∫ V' in VC u'..V, F (u', V')) ≤
      ∫ u' in u..uC V, ∫ V' in VC u'..V, G (u', V') := by
  intro uC VC
  have hub := regionIIRect_endpoints_lt hn hcn hΛ hp hnd
  have hF_swap := regionIIRect_fubini_swap hn hcn hΛ hp hnd hF
  have hG_swap := regionIIRect_fubini_swap hn hcn hΛ hp hnd hG
  refine intervalIntegral.integral_mono_on hub.le hF_swap.2.1 hG_swap.2.1 ?_
  intro u' hu'
  obtain ⟨_, hVCu'⟩ := regionIIRect_VC_bounds hn hcn hΛ hp hu'
  have hFV := regionIIRect_indicator_V_integral hn hcn hΛ hp hnd hu' hF
  have hGV := regionIIRect_indicator_V_integral hn hcn hΛ hp hnd hu' hG
  refine intervalIntegral.integral_mono_on hVCu' hFV.1 hGV.1 ?_
  intro V' hV'
  obtain ⟨_, _, _, _, hsegU⟩ := SmallB151.regionIIRect_geometry hn hcn hΛ hp hnd
  have hmem : (u', V') ∈ regionIIRect n c Λ uIn u V :=
    hsegU u' (by rw [uIcc_of_le hub.le]; exact hu')
      V' (by rw [uIcc_of_le hVCu']; exact hV')
  exact hle (u', V') hmem

end FubiniAndIntegrability

section AbstractAssembly

private lemma continuousOn_abs_fst_rpow {D : Set (ℝ × ℝ)}
    (hneg : ∀ q ∈ D, q.1 < 0) (a : ℝ) :
    ContinuousOn (fun q : ℝ × ℝ => |q.1| ^ a) D :=
  (continuous_abs.comp continuous_fst).continuousOn.rpow_const fun q hq =>
    Or.inl (abs_ne_zero.mpr (hneg q hq).ne)

private lemma continuousOn_abs_snd_rpow {D : Set (ℝ × ℝ)}
    (hneg : ∀ q ∈ D, q.2 < 0) (a : ℝ) :
    ContinuousOn (fun q : ℝ × ℝ => |q.2| ^ a) D :=
  (continuous_abs.comp continuous_snd).continuousOn.rpow_const fun q hq =>
    Or.inl (abs_ne_zero.mpr (hneg q hq).ne)

private lemma continuousOn_abs_fst_inv {D : Set (ℝ × ℝ)}
    (hneg : ∀ q ∈ D, q.1 < 0) :
    ContinuousOn (fun q : ℝ × ℝ => |q.1|⁻¹) D :=
  (continuous_abs.comp continuous_fst).continuousOn.inv₀ fun q hq =>
    abs_ne_zero.mpr (hneg q hq).ne

private lemma regionIIRect_iterated_u_nonneg {n : ℕ} (hn : 4 ≤ n) {c : ℝ}
    (hcn : c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n)) {Λ : ℝ} (hΛ : Λ < 0) {uIn u V : ℝ}
    (hp : ((u, V) : ℝ × ℝ) ∈ regionIIV n c Λ uIn)
    (hnd : coordV n (vCurve c Λ u) < V)
    {F : ℝ × ℝ → ℝ} (hF : ContinuousOn F (regionIIRect n c Λ uIn u V))
    (hnn : ∀ q ∈ regionIIRect n c Λ uIn u V, 0 ≤ F q) :
    let uC : ℝ → ℝ := fun W => uCurve c Λ (-|W| ^ (2 * n))
    let VC : ℝ → ℝ := fun x => coordV n (vCurve c Λ x)
    0 ≤ ∫ u' in u..uC V, ∫ V' in VC u'..V, F (u', V') := by
  intro uC VC
  have hmono := regionIIRect_iterated_u_mono hn hcn hΛ hp hnd continuousOn_const hF hnn
  dsimp only at hmono
  have hzero : (∫ u' in u..uC V, ∫ V' in VC u'..V, (0 : ℝ)) = 0 := by simp
  rw [hzero] at hmono
  exact hmono

private lemma regionIIRect_iterated_u_const_mul {n : ℕ} (_hn : 4 ≤ n) {c : ℝ}
    (_hcn : c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n)) {Λ : ℝ} (_hΛ : Λ < 0) {uIn u V : ℝ}
    (_hp : ((u, V) : ℝ × ℝ) ∈ regionIIV n c Λ uIn)
    (_hnd : coordV n (vCurve c Λ u) < V) (α : ℝ) (F : ℝ × ℝ → ℝ) :
    let uC : ℝ → ℝ := fun W => uCurve c Λ (-|W| ^ (2 * n))
    let VC : ℝ → ℝ := fun x => coordV n (vCurve c Λ x)
    (∫ u' in u..uC V, ∫ V' in VC u'..V, α * F (u', V')) =
      α * ∫ u' in u..uC V, ∫ V' in VC u'..V, F (u', V') := by
  intro uC VC
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun u' _ => ?_
  exact intervalIntegral.integral_const_mul α _

private lemma regionIIRect_iterated_u_add {n : ℕ} (hn : 4 ≤ n) {c : ℝ}
    (hcn : c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n)) {Λ : ℝ} (hΛ : Λ < 0) {uIn u V : ℝ}
    (hp : ((u, V) : ℝ × ℝ) ∈ regionIIV n c Λ uIn)
    (hnd : coordV n (vCurve c Λ u) < V)
    {F G : ℝ × ℝ → ℝ}
    (hF : ContinuousOn F (regionIIRect n c Λ uIn u V))
    (hG : ContinuousOn G (regionIIRect n c Λ uIn u V)) :
    let uC : ℝ → ℝ := fun W => uCurve c Λ (-|W| ^ (2 * n))
    let VC : ℝ → ℝ := fun x => coordV n (vCurve c Λ x)
    (∫ u' in u..uC V, ∫ V' in VC u'..V, (F (u', V') + G (u', V'))) =
      (∫ u' in u..uC V, ∫ V' in VC u'..V, F (u', V')) +
        ∫ u' in u..uC V, ∫ V' in VC u'..V, G (u', V') := by
  intro uC VC
  have hub := regionIIRect_endpoints_lt hn hcn hΛ hp hnd
  have hF_int := regionIIRect_fubini_swap hn hcn hΛ hp hnd hF
  have hG_int := regionIIRect_fubini_swap hn hcn hΛ hp hnd hG
  rw [← intervalIntegral.integral_add hF_int.2.1 hG_int.2.1]
  refine intervalIntegral.integral_congr fun u' hu' => ?_
  rw [uIcc_of_le hub.le] at hu'
  have hFV := regionIIRect_indicator_V_integral hn hcn hΛ hp hnd hu' hF
  have hGV := regionIIRect_indicator_V_integral hn hcn hΛ hp hnd hu' hG
  exact intervalIntegral.integral_add hFV.1 hGV.1

/-- Graph node `P:energy-estimates-ii-proposition` (`source/amendments/main-2026-12-04.tex`
L.1499–1530): root export for Proposition 4.2, proving both a-priori energy estimates for any
`C²` function `ψ` on `D = regionIIRect n c Λ uIn p.1 p.2` and arbitrary `Err` solving
`(wave eq for psi II)` on `D` and satisfying the two boundary integral bounds on `𝒞`
(discharged at concrete call sites by `#boundary-term-dV-psi-on-C` and `#boundary-term-du-psi-on-C`).
Continuity of `Err` on `D` is derived from `ContDiffOn ℝ 2 ψ D` and `(wave eq for psi II)`
using `V < 0` and `n ≥ 4`. -/
theorem energyEstimatesII_of_boundaryBounds
    (n : ℕ) (hn : 4 ≤ n) {c : ℝ} (hcn : c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n))
    {Λ : ℝ} (hΛ : Λ < 0) {uIn : ℝ} {p : ℝ × ℝ}
    (hp : p ∈ regionIIV n c Λ uIn)
    (ψ Err : ℝ × ℝ → ℝ) :
    let D := regionIIRect n c Λ uIn p.1 p.2
    let κ := kappaLN n c Λ
    let N : ℝ := n
    let VC : ℝ → ℝ := fun u' => coordV n (vCurve c Λ u')
    let uC : ℝ → ℝ := fun W => uCurve c Λ (-|W| ^ (2 * n))
    let dU := partialU D ψ
    let dV := partialV D ψ
    ContDiffOn ℝ 2 ψ D →
    (∀ q ∈ D, 2 * partialU D (partialV D ψ) q - |q.1|⁻¹ * partialV D ψ q +
        (2 * N * |q.1|⁻¹ * |q.2| ^ (2 * N - 1) + κ * |q.1| ^ (c ^ 2 + 1)) *
          partialU D ψ q =
      2 * N * |q.2| ^ (2 * N - 1) * Err q) →
    ∀ {Cb : ℝ}, 0 ≤ Cb →
    (∫ V' in VC p.1..p.2, dV (uC V', V') ^ 2) ≤
      Cb * |p.1| ^ (2 + (4 * N - 1) / (4 * N ^ 2)) →
    (∫ u' in p.1..uC p.2, |u'| ^ (c ^ 2) * dU (u', VC u') ^ 2) ≤
      Cb * |p.1| ^ ((5 * N - 1) / (2 * N ^ 2)) →
    let C : ℝ := max Cb (2 * N)
    -- `a priori estimate dV psi`
    ((∫ W in VC p.1..p.2, dV (p.1, W) ^ 2) +
        (∫ u' in p.1..uC p.2, ∫ W in VC u'..p.2, |u'|⁻¹ * dV (u', W) ^ 2) ≤
      C * (|p.1| ^ (2 + (4 * N - 1) / (4 * N ^ 2)) +
        ∫ u' in p.1..uC p.2, ∫ W in VC u'..p.2,
          (κ * |u'| ^ (c ^ 2 + 1) * |dU (u', W) * dV (u', W)| +
            N * |u'|⁻¹ * |W| ^ (2 * N - 1) * |dU (u', W) * dV (u', W)| +
            N * |W| ^ (2 * N - 1) * |Err (u', W) * dV (u', W)|))) ∧
    -- `a priori estimate du psi`
    ((∫ u' in p.1..uC p.2, |u'| ^ (c ^ 2) * dU (u', p.2) ^ 2) ≤
      C * (|p.1| ^ ((5 * N - 1) / (2 * N ^ 2)) +
        ∫ u' in p.1..uC p.2, ∫ W in VC u'..p.2,
          (|u'| ^ (c ^ 2 - 1) * |dU (u', W) * dV (u', W)| +
            |u'| ^ (c ^ 2) * |W| ^ (2 * N - 1) * |Err (u', W) * dU (u', W)|))) := by
  intro D κ N VC uC dU dV hψ heq Cb hCb hbdV hbdu C
  have hn1 : 1 ≤ n := by omega
  have hN4 : (4 : ℝ) ≤ N := by dsimp [N]; exact_mod_cast hn
  have hNpos : 0 < N := by linarith
  have hC_ge_Cb : Cb ≤ C := le_max_left Cb (2 * N)
  have hC_ge_2N : 2 * N ≤ C := le_max_right Cb (2 * N)
  have hC_ge_2 : 2 ≤ C := by linarith
  have hC_nn : 0 ≤ C := by linarith
  by_cases hnd : VC p.1 < p.2
  · obtain ⟨hD, _, hneg1, hsegV, hsegU⟩ := SmallB151.regionIIRect_geometry hn hcn hΛ hp hnd
    have hneg2 : ∀ q ∈ D, q.2 < 0 := fun q hq =>
      ((SmallB151.regionIIV_iff hn1 c Λ uIn q).1 hq.1).2.2.2
    have hκ_nn : 0 ≤ κ := by
      dsimp [κ, kappaLN]
      positivity
    have hdU_cont : ContinuousOn dU D :=
      (DoubleNull.contDiffOn_partialU (n := 0) (by simpa using hψ.of_le (by norm_num)) hD).continuousOn
    have hdV_cont : ContinuousOn dV D :=
      (DoubleNull.contDiffOn_partialV (n := 0) (by simpa using hψ.of_le (by norm_num)) hD).continuousOn
    have hdV_c1 : ContDiffOn ℝ 1 dV D :=
      DoubleNull.contDiffOn_partialV (n := 1) (hψ.of_le (by norm_num)) hD
    have hdUV_cont : ContinuousOn (partialU D dV) D :=
      (DoubleNull.contDiffOn_partialU (n := 0) (by simpa using hdV_c1) hD).continuousOn
    have hub : p.1 < uC p.2 := regionIIRect_endpoints_lt hn hcn hΛ hp hnd
    have hc_u1_inv : ContinuousOn (fun q : ℝ × ℝ => |q.1|⁻¹) D := continuousOn_abs_fst_inv hneg1
    have hc_u1_csq1 : ContinuousOn (fun q : ℝ × ℝ => |q.1| ^ (c ^ 2 + 1)) D :=
      continuousOn_abs_fst_rpow hneg1 _
    have hc_u1_csq : ContinuousOn (fun q : ℝ × ℝ => |q.1| ^ (c ^ 2)) D :=
      continuousOn_abs_fst_rpow hneg1 _
    have hc_u1_csqm1 : ContinuousOn (fun q : ℝ × ℝ => |q.1| ^ (c ^ 2 - 1)) D :=
      continuousOn_abs_fst_rpow hneg1 _
    have hc_u1_2csq1 : ContinuousOn (fun q : ℝ × ℝ => |q.1| ^ (2 * c ^ 2 + 1)) D :=
      continuousOn_abs_fst_rpow hneg1 _
    have hc_V_2Nm1 : ContinuousOn (fun q : ℝ × ℝ => |q.2| ^ (2 * N - 1)) D :=
      continuousOn_abs_snd_rpow hneg2 _
    have hErr : ContinuousOn Err D := by
      let num : ℝ × ℝ → ℝ := fun q =>
        2 * partialU D (partialV D ψ) q - |q.1|⁻¹ * dV q +
          (2 * N * |q.1|⁻¹ * |q.2| ^ (2 * N - 1) + κ * |q.1| ^ (c ^ 2 + 1)) * dU q
      let den : ℝ × ℝ → ℝ := fun q => 2 * N * |q.2| ^ (2 * N - 1)
      have hnum_cont : ContinuousOn num D := by
        have ht1 : ContinuousOn (fun q : ℝ × ℝ => 2 * partialU D (partialV D ψ) q) D :=
          continuousOn_const.mul hdUV_cont
        have ht2 : ContinuousOn (fun q : ℝ × ℝ => |q.1|⁻¹ * dV q) D :=
          hc_u1_inv.mul hdV_cont
        have ht3 : ContinuousOn (fun q : ℝ × ℝ =>
            (2 * N * |q.1|⁻¹ * |q.2| ^ (2 * N - 1) + κ * |q.1| ^ (c ^ 2 + 1)) * dU q) D :=
          (((continuousOn_const.mul hc_u1_inv).mul hc_V_2Nm1).add
            (continuousOn_const.mul hc_u1_csq1)).mul hdU_cont
        exact (ht1.sub ht2).add ht3
      have hden_cont : ContinuousOn den D := continuousOn_const.mul hc_V_2Nm1
      have hden_ne : ∀ q ∈ D, den q ≠ 0 := by
        intro q hq
        dsimp [den]
        have hq2pos : 0 < |q.2| := abs_pos.mpr (hneg2 q hq).ne
        exact mul_ne_zero (by positivity) (Real.rpow_pos_of_pos hq2pos _).ne'
      refine (hnum_cont.div hden_cont hden_ne).congr fun q hq => ?_
      dsimp [num, den, dU, dV]
      exact (eq_div_iff (hden_ne q hq)).2 (by rw [mul_comm]; exact (heq q hq).symm)
    -- First estimate: `a priori estimate dV psi`
    have hdv_est :
        (∫ W in VC p.1..p.2, dV (p.1, W) ^ 2) +
            (∫ u' in p.1..uC p.2, ∫ W in VC u'..p.2, |u'|⁻¹ * dV (u', W) ^ 2) ≤
          C * (|p.1| ^ (2 + (4 * N - 1) / (4 * N ^ 2)) +
            ∫ u' in p.1..uC p.2, ∫ W in VC u'..p.2,
              (κ * |u'| ^ (c ^ 2 + 1) * |dU (u', W) * dV (u', W)| +
                N * |u'|⁻¹ * |W| ^ (2 * N - 1) * |dU (u', W) * dV (u', W)| +
                N * |W| ^ (2 * N - 1) * |Err (u', W) * dV (u', W)|)) := by
      let g₁ : ℝ × ℝ → ℝ := fun q => |q.1|⁻¹ * dV q ^ 2
      let g₂ : ℝ × ℝ → ℝ := fun q =>
        κ * |q.1| ^ (c ^ 2 + 1) * dU q * dV q +
          2 * N * |q.1|⁻¹ * |q.2| ^ (2 * N - 1) * dU q * dV q -
          2 * N * |q.2| ^ (2 * N - 1) * Err q * dV q
      let R₁ : ℝ × ℝ → ℝ := fun q =>
        κ * |q.1| ^ (c ^ 2 + 1) * |dU q * dV q| +
          N * |q.1|⁻¹ * |q.2| ^ (2 * N - 1) * |dU q * dV q| +
          N * |q.2| ^ (2 * N - 1) * |Err q * dV q|
      have hg₁_cont : ContinuousOn g₁ D := hc_u1_inv.mul (hdV_cont.pow 2)
      have hg₂_cont : ContinuousOn g₂ D := by
        have ht1 : ContinuousOn (fun q : ℝ × ℝ => κ * |q.1| ^ (c ^ 2 + 1) * dU q * dV q) D :=
          (((continuousOn_const.mul hc_u1_csq1).mul hdU_cont).mul hdV_cont)
        have ht2 : ContinuousOn (fun q : ℝ × ℝ =>
            2 * N * |q.1|⁻¹ * |q.2| ^ (2 * N - 1) * dU q * dV q) D :=
          (((((continuousOn_const.mul hc_u1_inv).mul hc_V_2Nm1).mul hdU_cont).mul hdV_cont))
        have ht3 : ContinuousOn (fun q : ℝ × ℝ => 2 * N * |q.2| ^ (2 * N - 1) * Err q * dV q) D :=
          (((continuousOn_const.mul hc_V_2Nm1).mul hErr).mul hdV_cont)
        exact (ht1.add ht2).sub ht3
      have hR₁_cont : ContinuousOn R₁ D := by
        have ht1 : ContinuousOn (fun q : ℝ × ℝ => κ * |q.1| ^ (c ^ 2 + 1) * |dU q * dV q|) D :=
          (continuousOn_const.mul hc_u1_csq1).mul ((hdU_cont.mul hdV_cont).abs)
        have ht2 : ContinuousOn (fun q : ℝ × ℝ =>
            N * |q.1|⁻¹ * |q.2| ^ (2 * N - 1) * |dU q * dV q|) D :=
          (((continuousOn_const.mul hc_u1_inv).mul hc_V_2Nm1).mul ((hdU_cont.mul hdV_cont).abs))
        have ht3 : ContinuousOn (fun q : ℝ × ℝ =>
            N * |q.2| ^ (2 * N - 1) * |Err q * dV q|) D :=
          ((continuousOn_const.mul hc_V_2Nm1).mul ((hErr.mul hdV_cont).abs))
        exact (ht1.add ht2).add ht3
      have hid := (SmallB151.regionII_energyIdentityDV hn hcn hΛ hp ψ Err hψ heq).2
      have hmap_left : MapsTo (fun W : ℝ => (p.1, W)) (Icc (VC p.1) p.2) D := by
        intro W hW
        apply hsegV W (by rw [uIcc_of_le hnd.le]; exact hW)
        rw [uIcc_of_le (regionIIRect_uC_bounds hn hcn hΛ hp hW).1]
        exact left_mem_Icc.2 (regionIIRect_uC_bounds hn hcn hΛ hp hW).1
      have hmap_C : MapsTo (fun W : ℝ => (uC W, W)) (Icc (VC p.1) p.2) D := by
        intro W hW
        apply hsegV W (by rw [uIcc_of_le hnd.le]; exact hW)
        rw [uIcc_of_le (regionIIRect_uC_bounds hn hcn hΛ hp hW).1]
        exact right_mem_Icc.2 (regionIIRect_uC_bounds hn hcn hΛ hp hW).1
      have hint_left : IntervalIntegrable (fun W => dV (p.1, W) ^ 2) volume (VC p.1) p.2 := by
        rw [intervalIntegrable_iff_integrableOn_Icc_of_le hnd.le]
        exact ((hdV_cont.pow 2).comp (continuous_const.prodMk continuous_id).continuousOn hmap_left).integrableOn_Icc
      have hint_C : IntervalIntegrable (fun W => dV (uC W, W) ^ 2) volume (VC p.1) p.2 := by
        rw [intervalIntegrable_iff_integrableOn_Icc_of_le hnd.le]
        exact ((hdV_cont.pow 2).comp ((continuous_uC c Λ n).prodMk continuous_id).continuousOn hmap_C).integrableOn_Icc
      have h_lhs : (∫ W in VC p.1..p.2, (dV (p.1, W) ^ 2 - dV (uC W, W) ^ 2)) =
          (∫ W in VC p.1..p.2, dV (p.1, W) ^ 2) - ∫ W in VC p.1..p.2, dV (uC W, W) ^ 2 :=
        intervalIntegral.integral_sub hint_left hint_C
      have hsum_cont : ContinuousOn (fun q : ℝ × ℝ => -g₁ q + g₂ q) D := hg₁_cont.neg.add hg₂_cont
      have hswap := (regionIIRect_fubini_swap hn hcn hΛ hp hnd hsum_cont).2.2
      have hid' : (∫ W in VC p.1..p.2, dV (p.1, W) ^ 2) - ∫ W in VC p.1..p.2, dV (uC W, W) ^ 2 =
          ∫ u' in p.1..uC p.2, ∫ W in VC u'..p.2, (-g₁ (u', W) + g₂ (u', W)) := by
        rw [← h_lhs, ← hswap, hid]
        refine intervalIntegral.integral_congr fun V' _ => ?_
        refine intervalIntegral.integral_congr fun u' _ => ?_
        dsimp [g₁, g₂, N, κ, dU, dV]
        ring
      have hsplit := regionIIRect_iterated_u_add hn hcn hΛ hp hnd
        (F := fun q => -g₁ q) hg₁_cont.neg hg₂_cont
      dsimp only at hsplit
      have hneg_g1 : (∫ u' in p.1..uC p.2, ∫ W in VC u'..p.2, -g₁ (u', W)) =
          -∫ u' in p.1..uC p.2, ∫ W in VC u'..p.2, g₁ (u', W) := by
        simp
      have h_exact : (∫ W in VC p.1..p.2, dV (p.1, W) ^ 2) +
            (∫ u' in p.1..uC p.2, ∫ W in VC u'..p.2, g₁ (u', W)) =
          (∫ W in VC p.1..p.2, dV (uC W, W) ^ 2) +
            ∫ u' in p.1..uC p.2, ∫ W in VC u'..p.2, g₂ (u', W) := by
        change (∫ W in VC p.1..p.2, dV (p.1, W) ^ 2) - ∫ W in VC p.1..p.2, dV (uC W, W) ^ 2 =
            ∫ u' in p.1..uC p.2, ∫ W in VC u'..p.2, ((-g₁ (u', W)) + g₂ (u', W)) at hid'
        rw [hsplit, hneg_g1] at hid'
        linarith
      have hg₂_le : ∀ q ∈ D, g₂ q ≤ 2 * R₁ q := by
        intro q _
        dsimp [g₂, R₁]
        have h1 : κ * |q.1| ^ (c ^ 2 + 1) * dU q * dV q ≤
            κ * |q.1| ^ (c ^ 2 + 1) * |dU q * dV q| := by
          have hnn : 0 ≤ κ * |q.1| ^ (c ^ 2 + 1) := by positivity
          calc κ * |q.1| ^ (c ^ 2 + 1) * dU q * dV q
              = κ * |q.1| ^ (c ^ 2 + 1) * (dU q * dV q) := by ring
            _ ≤ κ * |q.1| ^ (c ^ 2 + 1) * |dU q * dV q| :=
                mul_le_mul_of_nonneg_left (le_abs_self _) hnn
        have h2 : 2 * N * |q.1|⁻¹ * |q.2| ^ (2 * N - 1) * dU q * dV q ≤
            2 * N * |q.1|⁻¹ * |q.2| ^ (2 * N - 1) * |dU q * dV q| := by
          have hnn : 0 ≤ 2 * N * |q.1|⁻¹ * |q.2| ^ (2 * N - 1) := by positivity
          calc 2 * N * |q.1|⁻¹ * |q.2| ^ (2 * N - 1) * dU q * dV q
              = (2 * N * |q.1|⁻¹ * |q.2| ^ (2 * N - 1)) * (dU q * dV q) := by ring
            _ ≤ (2 * N * |q.1|⁻¹ * |q.2| ^ (2 * N - 1)) * |dU q * dV q| :=
                mul_le_mul_of_nonneg_left (le_abs_self _) hnn
        have h3 : -(2 * N * |q.2| ^ (2 * N - 1) * Err q * dV q) ≤
            2 * N * |q.2| ^ (2 * N - 1) * |Err q * dV q| := by
          have hnn : 0 ≤ 2 * N * |q.2| ^ (2 * N - 1) := by positivity
          calc -(2 * N * |q.2| ^ (2 * N - 1) * Err q * dV q)
              = (2 * N * |q.2| ^ (2 * N - 1)) * (-(Err q * dV q)) := by ring
            _ ≤ (2 * N * |q.2| ^ (2 * N - 1)) * |Err q * dV q| :=
                mul_le_mul_of_nonneg_left (neg_le_abs _) hnn
        have hterm1 : 0 ≤ κ * |q.1| ^ (c ^ 2 + 1) * |dU q * dV q| := by positivity
        linarith
      have hR₁_nn : ∀ q ∈ D, 0 ≤ R₁ q := fun q _ => by dsimp [R₁]; positivity
      have hmono := regionIIRect_iterated_u_mono hn hcn hΛ hp hnd hg₂_cont
        (continuousOn_const.mul hR₁_cont) hg₂_le
      have hmul := regionIIRect_iterated_u_const_mul hn hcn hΛ hp hnd 2 R₁
      have hI_nn : 0 ≤ ∫ u' in p.1..uC p.2, ∫ W in VC u'..p.2, R₁ (u', W) :=
        regionIIRect_iterated_u_nonneg hn hcn hΛ hp hnd hR₁_cont hR₁_nn
      have hbulk_le : (∫ u' in p.1..uC p.2, ∫ W in VC u'..p.2, g₂ (u', W)) ≤
          C * ∫ u' in p.1..uC p.2, ∫ W in VC u'..p.2, R₁ (u', W) := by
        calc (∫ u' in p.1..uC p.2, ∫ W in VC u'..p.2, g₂ (u', W))
            ≤ ∫ u' in p.1..uC p.2, ∫ W in VC u'..p.2, 2 * R₁ (u', W) := hmono
          _ = 2 * ∫ u' in p.1..uC p.2, ∫ W in VC u'..p.2, R₁ (u', W) := hmul
          _ ≤ C * ∫ u' in p.1..uC p.2, ∫ W in VC u'..p.2, R₁ (u', W) :=
              mul_le_mul_of_nonneg_right hC_ge_2 hI_nn
      have hbd_le : (∫ W in VC p.1..p.2, dV (uC W, W) ^ 2) ≤
          C * |p.1| ^ (2 + (4 * N - 1) / (4 * N ^ 2)) :=
        hbdV.trans (mul_le_mul_of_nonneg_right hC_ge_Cb (Real.rpow_nonneg (abs_nonneg p.1) _))
      calc (∫ W in VC p.1..p.2, dV (p.1, W) ^ 2) +
            (∫ u' in p.1..uC p.2, ∫ W in VC u'..p.2, |u'|⁻¹ * dV (u', W) ^ 2)
          = (∫ W in VC p.1..p.2, dV (uC W, W) ^ 2) +
              ∫ u' in p.1..uC p.2, ∫ W in VC u'..p.2, g₂ (u', W) := h_exact
        _ ≤ C * |p.1| ^ (2 + (4 * N - 1) / (4 * N ^ 2)) +
              C * ∫ u' in p.1..uC p.2, ∫ W in VC u'..p.2, R₁ (u', W) := add_le_add hbd_le hbulk_le
        _ = C * (|p.1| ^ (2 + (4 * N - 1) / (4 * N ^ 2)) +
              ∫ u' in p.1..uC p.2, ∫ W in VC u'..p.2, R₁ (u', W)) := by ring
    -- Second estimate: `a priori estimate du psi`
    have hdu_est :
        (∫ u' in p.1..uC p.2, |u'| ^ (c ^ 2) * dU (u', p.2) ^ 2) ≤
          C * (|p.1| ^ ((5 * N - 1) / (2 * N ^ 2)) +
            ∫ u' in p.1..uC p.2, ∫ W in VC u'..p.2,
              (|u'| ^ (c ^ 2 - 1) * |dU (u', W) * dV (u', W)| +
                |u'| ^ (c ^ 2) * |W| ^ (2 * N - 1) * |Err (u', W) * dU (u', W)|)) := by
      let h₁ : ℝ × ℝ → ℝ := fun q =>
        -(κ * |q.1| ^ (2 * c ^ 2 + 1) +
            2 * N * |q.1| ^ (c ^ 2 - 1) * |q.2| ^ (2 * N - 1)) * dU q ^ 2 +
          |q.1| ^ (c ^ 2 - 1) * dU q * dV q +
          2 * N * |q.1| ^ (c ^ 2) * |q.2| ^ (2 * N - 1) * Err q * dU q
      let R₂ : ℝ × ℝ → ℝ := fun q =>
        |q.1| ^ (c ^ 2 - 1) * |dU q * dV q| +
          |q.1| ^ (c ^ 2) * |q.2| ^ (2 * N - 1) * |Err q * dU q|
      have hh₁_cont : ContinuousOn h₁ D := by
        have ht1 : ContinuousOn (fun q : ℝ × ℝ =>
            -(κ * |q.1| ^ (2 * c ^ 2 + 1) +
              2 * N * |q.1| ^ (c ^ 2 - 1) * |q.2| ^ (2 * N - 1)) * dU q ^ 2) D :=
          (((continuousOn_const.mul hc_u1_2csq1).add
            ((continuousOn_const.mul hc_u1_csqm1).mul hc_V_2Nm1)).neg).mul (hdU_cont.pow 2)
        have ht2 : ContinuousOn (fun q : ℝ × ℝ => |q.1| ^ (c ^ 2 - 1) * dU q * dV q) D :=
          (hc_u1_csqm1.mul hdU_cont).mul hdV_cont
        have ht3 : ContinuousOn (fun q : ℝ × ℝ =>
            2 * N * |q.1| ^ (c ^ 2) * |q.2| ^ (2 * N - 1) * Err q * dU q) D :=
          ((((continuousOn_const.mul hc_u1_csq).mul hc_V_2Nm1).mul hErr).mul hdU_cont)
        exact (ht1.add ht2).add ht3
      have hR₂_cont : ContinuousOn R₂ D := by
        have ht1 : ContinuousOn (fun q : ℝ × ℝ => |q.1| ^ (c ^ 2 - 1) * |dU q * dV q|) D :=
          hc_u1_csqm1.mul ((hdU_cont.mul hdV_cont).abs)
        have ht2 : ContinuousOn (fun q : ℝ × ℝ =>
            |q.1| ^ (c ^ 2) * |q.2| ^ (2 * N - 1) * |Err q * dU q|) D :=
          (hc_u1_csq.mul hc_V_2Nm1).mul ((hErr.mul hdU_cont).abs)
        exact ht1.add ht2
      have hid := (SmallB151.regionII_energyIdentityDu hn hcn hΛ hp ψ Err hψ heq).2
      have hmap_top : MapsTo (fun u' : ℝ => (u', p.2)) (Icc p.1 (uC p.2)) D := by
        intro u' hu'
        apply hsegU u' (by rw [uIcc_of_le hub.le]; exact hu')
        rw [uIcc_of_le (regionIIRect_VC_bounds hn hcn hΛ hp hu').2]
        exact right_mem_Icc.2 (regionIIRect_VC_bounds hn hcn hΛ hp hu').2
      have hmap_C : MapsTo (fun u' : ℝ => (u', VC u')) (Icc p.1 (uC p.2)) D := by
        intro u' hu'
        apply hsegU u' (by rw [uIcc_of_le hub.le]; exact hu')
        rw [uIcc_of_le (regionIIRect_VC_bounds hn hcn hΛ hp hu').2]
        exact left_mem_Icc.2 (regionIIRect_VC_bounds hn hcn hΛ hp hu').2
      have hweight_cont : Continuous (fun u' : ℝ => |u'| ^ (c ^ 2)) :=
        continuous_abs.rpow_const fun _ => Or.inr (sq_nonneg c)
      have hint_top : IntervalIntegrable (fun u' => |u'| ^ (c ^ 2) * dU (u', p.2) ^ 2)
          volume p.1 (uC p.2) := by
        rw [intervalIntegrable_iff_integrableOn_Icc_of_le hub.le]
        exact (hweight_cont.continuousOn.mul
          ((hdU_cont.pow 2).comp (continuous_id.prodMk continuous_const).continuousOn hmap_top)).integrableOn_Icc
      have hint_C : IntervalIntegrable (fun u' => |u'| ^ (c ^ 2) * dU (u', VC u') ^ 2)
          volume p.1 (uC p.2) := by
        rw [intervalIntegrable_iff_integrableOn_Icc_of_le hub.le]
        exact (hweight_cont.continuousOn.mul
          ((hdU_cont.pow 2).comp (continuous_id.prodMk (continuous_VC hn hcn hΛ)).continuousOn hmap_C)).integrableOn_Icc
      have h_lhs : (∫ u' in p.1..uC p.2,
            (|u'| ^ (c ^ 2) * dU (u', p.2) ^ 2 - |u'| ^ (c ^ 2) * dU (u', VC u') ^ 2)) =
          (∫ u' in p.1..uC p.2, |u'| ^ (c ^ 2) * dU (u', p.2) ^ 2) -
            ∫ u' in p.1..uC p.2, |u'| ^ (c ^ 2) * dU (u', VC u') ^ 2 :=
        intervalIntegral.integral_sub hint_top hint_C
      have h_exact : (∫ u' in p.1..uC p.2, |u'| ^ (c ^ 2) * dU (u', p.2) ^ 2) =
          (∫ u' in p.1..uC p.2, |u'| ^ (c ^ 2) * dU (u', VC u') ^ 2) +
            ∫ u' in p.1..uC p.2, ∫ W in VC u'..p.2, h₁ (u', W) := by
        have hid' : (∫ u' in p.1..uC p.2, |u'| ^ (c ^ 2) * dU (u', p.2) ^ 2) -
              ∫ u' in p.1..uC p.2, |u'| ^ (c ^ 2) * dU (u', VC u') ^ 2 =
            ∫ u' in p.1..uC p.2, ∫ W in VC u'..p.2, h₁ (u', W) := by
          rw [← h_lhs, hid]
        linarith
      have hh₁_le : ∀ q ∈ D, h₁ q ≤ (2 * N) * R₂ q := by
        intro q _
        dsimp [h₁, R₂]
        have hdrop : -(κ * |q.1| ^ (2 * c ^ 2 + 1) +
            2 * N * |q.1| ^ (c ^ 2 - 1) * |q.2| ^ (2 * N - 1)) * dU q ^ 2 ≤ 0 := by
          have hpos : 0 ≤ (κ * |q.1| ^ (2 * c ^ 2 + 1) +
              2 * N * |q.1| ^ (c ^ 2 - 1) * |q.2| ^ (2 * N - 1)) * dU q ^ 2 := by positivity
          linarith
        have h2 : |q.1| ^ (c ^ 2 - 1) * dU q * dV q ≤
            |q.1| ^ (c ^ 2 - 1) * |dU q * dV q| := by
          have hnn : 0 ≤ |q.1| ^ (c ^ 2 - 1) := by positivity
          calc |q.1| ^ (c ^ 2 - 1) * dU q * dV q
              = |q.1| ^ (c ^ 2 - 1) * (dU q * dV q) := by ring
            _ ≤ |q.1| ^ (c ^ 2 - 1) * |dU q * dV q| :=
                mul_le_mul_of_nonneg_left (le_abs_self _) hnn
        have h3 : 2 * N * |q.1| ^ (c ^ 2) * |q.2| ^ (2 * N - 1) * Err q * dU q ≤
            2 * N * |q.1| ^ (c ^ 2) * |q.2| ^ (2 * N - 1) * |Err q * dU q| := by
          have hnn : 0 ≤ 2 * N * |q.1| ^ (c ^ 2) * |q.2| ^ (2 * N - 1) := by positivity
          calc 2 * N * |q.1| ^ (c ^ 2) * |q.2| ^ (2 * N - 1) * Err q * dU q
              = (2 * N * |q.1| ^ (c ^ 2) * |q.2| ^ (2 * N - 1)) * (Err q * dU q) := by ring
            _ ≤ (2 * N * |q.1| ^ (c ^ 2) * |q.2| ^ (2 * N - 1)) * |Err q * dU q| :=
                mul_le_mul_of_nonneg_left (le_abs_self _) hnn
        have h1_nn : 0 ≤ |q.1| ^ (c ^ 2 - 1) * |dU q * dV q| := by positivity
        have h2N_ge1 : (1 : ℝ) ≤ 2 * N := by linarith
        have hscale : |q.1| ^ (c ^ 2 - 1) * |dU q * dV q| ≤
            2 * N * (|q.1| ^ (c ^ 2 - 1) * |dU q * dV q|) :=
          le_mul_of_one_le_left h1_nn h2N_ge1
        linarith
      have hR₂_nn : ∀ q ∈ D, 0 ≤ R₂ q := fun q _ => by dsimp [R₂]; positivity
      have hmono := regionIIRect_iterated_u_mono hn hcn hΛ hp hnd hh₁_cont
        (continuousOn_const.mul hR₂_cont) hh₁_le
      have hmul := regionIIRect_iterated_u_const_mul hn hcn hΛ hp hnd (2 * N) R₂
      have hI_nn : 0 ≤ ∫ u' in p.1..uC p.2, ∫ W in VC u'..p.2, R₂ (u', W) :=
        regionIIRect_iterated_u_nonneg hn hcn hΛ hp hnd hR₂_cont hR₂_nn
      have hbulk_le : (∫ u' in p.1..uC p.2, ∫ W in VC u'..p.2, h₁ (u', W)) ≤
          C * ∫ u' in p.1..uC p.2, ∫ W in VC u'..p.2, R₂ (u', W) := by
        calc (∫ u' in p.1..uC p.2, ∫ W in VC u'..p.2, h₁ (u', W))
            ≤ ∫ u' in p.1..uC p.2, ∫ W in VC u'..p.2, (2 * N) * R₂ (u', W) := hmono
          _ = (2 * N) * ∫ u' in p.1..uC p.2, ∫ W in VC u'..p.2, R₂ (u', W) := hmul
          _ ≤ C * ∫ u' in p.1..uC p.2, ∫ W in VC u'..p.2, R₂ (u', W) :=
              mul_le_mul_of_nonneg_right hC_ge_2N hI_nn
      have hbd_le : (∫ u' in p.1..uC p.2, |u'| ^ (c ^ 2) * dU (u', VC u') ^ 2) ≤
          C * |p.1| ^ ((5 * N - 1) / (2 * N ^ 2)) :=
        hbdu.trans (mul_le_mul_of_nonneg_right hC_ge_Cb (Real.rpow_nonneg (abs_nonneg p.1) _))
      calc (∫ u' in p.1..uC p.2, |u'| ^ (c ^ 2) * dU (u', p.2) ^ 2)
          = (∫ u' in p.1..uC p.2, |u'| ^ (c ^ 2) * dU (u', VC u') ^ 2) +
              ∫ u' in p.1..uC p.2, ∫ W in VC u'..p.2, h₁ (u', W) := h_exact
        _ ≤ C * |p.1| ^ ((5 * N - 1) / (2 * N ^ 2)) +
              C * ∫ u' in p.1..uC p.2, ∫ W in VC u'..p.2, R₂ (u', W) := add_le_add hbd_le hbulk_le
        _ = C * (|p.1| ^ ((5 * N - 1) / (2 * N ^ 2)) +
              ∫ u' in p.1..uC p.2, ∫ W in VC u'..p.2, R₂ (u', W)) := by ring
    exact ⟨hdv_est, hdu_est⟩
  · have hle := ((SmallB151.regionIIV_iff hn1 c Λ uIn p).1 hp).2.2.1
    have hdeg : VC p.1 = p.2 := le_antisymm hle (not_lt.mp hnd)
    obtain ⟨_, huC⟩ := SmallB151.regionIIRect_degenerate hn hcn hΛ hp hdeg
    have huC' : uC p.2 = p.1 := huC
    constructor
    · rw [hdeg, huC', intervalIntegral.integral_same, intervalIntegral.integral_same,
        intervalIntegral.integral_same, add_zero, add_zero]
      exact mul_nonneg hC_nn (Real.rpow_nonneg (abs_nonneg p.1) _)
    · rw [huC', intervalIntegral.integral_same, intervalIntegral.integral_same, add_zero]
      exact mul_nonneg hC_nn (Real.rpow_nonneg (abs_nonneg p.1) _)

end AbstractAssembly

section RootAssembly

/-- Concrete `C(n, |Λ|)`-scoped assembly for `φ ∘ w - φ_a ∘ w` (separately named concrete
assembly, not the abstract root export `energyEstimatesII_of_boundaryBounds`): for `n ≥ 4` and
`Λ < 0`, there exist `U(n, |Λ|) > 0` and `C(n, |Λ|) > 0` such that for either sign of `c` with
`c² = (2n - 1)/(2n)`, any `uIn ∈ [-U, 0)`, any `(u, V) ∈ ℛ^II_V`, and any double-null solution
`(Ω², r, φ)` on `ℛ^I` (with center data) extending to `ℛ^I ∪ D_v` such that
`ψ(q) = φ(u', -|V'|^{2n}) - φ_a(u', -|V'|^{2n})` is `C²` on `D = ℛ^II_{u,V}` and solves
`(wave eq for psi II)` on `D`, both a-priori energy estimates hold with constant `C`. -/
theorem energyEstimatesIIProposition
    (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0) :
    ∃ U > 0, ∃ C > 0, ∀ c : ℝ, c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n) →
      ∀ uIn ∈ Set.Ico (-U) 0, ∀ p ∈ regionIIV n c Λ uIn,
        ∀ Ω2 r φ Err : ℝ × ℝ → ℝ,
          let RI := regionI c Λ uIn
          let D := regionIIRect n c Λ uIn p.1 p.2
          let Dv := (fun q : ℝ × ℝ => (q.1, -|q.2| ^ (2 * n))) '' D
          let κ := kappaLN n c Λ
          let N : ℝ := n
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
          let dV := partialV D ψ
          IsDoubleNullSolution 2 Λ RI Ω2 r φ →
          HasCenterData RI (phiCenterLog c) Ω2 r φ →
          IsDoubleNullSolution 2 Λ (RI ∪ Dv) Ω2 r φ →
          ContDiffOn ℝ 2 ψ D →
          (∀ q ∈ D, 2 * partialU D (partialV D ψ) q - |q.1|⁻¹ * partialV D ψ q +
              (2 * N * |q.1|⁻¹ * |q.2| ^ (2 * N - 1) + κ * |q.1| ^ (c ^ 2 + 1)) *
                partialU D ψ q =
            2 * N * |q.2| ^ (2 * N - 1) * Err q) →
          -- `a priori estimate dV psi`
          ((∫ W in VC p.1..p.2, dV (p.1, W) ^ 2) +
              (∫ u' in p.1..uC p.2, ∫ W in VC u'..p.2, |u'|⁻¹ * dV (u', W) ^ 2) ≤
            C * (|p.1| ^ (2 + (4 * N - 1) / (4 * N ^ 2)) +
              ∫ u' in p.1..uC p.2, ∫ W in VC u'..p.2,
                (κ * |u'| ^ (c ^ 2 + 1) * |dU (u', W) * dV (u', W)| +
                  N * |u'|⁻¹ * |W| ^ (2 * N - 1) * |dU (u', W) * dV (u', W)| +
                  N * |W| ^ (2 * N - 1) * |Err (u', W) * dV (u', W)|))) ∧
          -- `a priori estimate du psi`
          ((∫ u' in p.1..uC p.2, |u'| ^ (c ^ 2) * dU (u', p.2) ^ 2) ≤
            C * (|p.1| ^ ((5 * N - 1) / (2 * N ^ 2)) +
              ∫ u' in p.1..uC p.2, ∫ W in VC u'..p.2,
                (|u'| ^ (c ^ 2 - 1) * |dU (u', W) * dV (u', W)| +
                  |u'| ^ (c ^ 2) * |W| ^ (2 * N - 1) * |Err (u', W) * dU (u', W)|))) := by
  obtain ⟨U₁, hU₁, C₁, hC₁, H₁⟩ := Rii283.Universal.boundaryTermDVPsiOnC n hn Λ hΛ
  obtain ⟨U₂, hU₂, C₂, hC₂, H₂⟩ := Rii283.Universal.boundaryTermDuPsiOnC n hn Λ hΛ
  let Cb : ℝ := max C₁ C₂
  have hCb : 0 ≤ Cb := le_trans hC₁.le (le_max_left C₁ C₂)
  have hNpos : (0 : ℝ) < (n : ℝ) := by
    have hn4 : (4 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  refine ⟨min U₁ U₂, lt_min hU₁ hU₂, max Cb (2 * (n : ℝ)), by positivity, ?_⟩
  intro c hc uIn huIn p hp Ω2 r φ Err RI D Dv κ N VC uC θC φC φa w ψ dU dV
    hRI hcenter hS hψ heq
  have huIn₁ : uIn ∈ Set.Ico (-U₁) 0 := ⟨by linarith [huIn.1, min_le_left U₁ U₂], huIn.2⟩
  have huIn₂ : uIn ∈ Set.Ico (-U₂) 0 := ⟨by linarith [huIn.1, min_le_right U₁ U₂], huIn.2⟩
  have hb1 := (H₁ c hc uIn huIn₁ p hp Ω2 r φ hRI hcenter hS).2
  have hb2 := (H₂ c hc uIn huIn₂ p hp Ω2 r φ hRI hcenter hS).2.1
  have hbdV : (∫ V' in VC p.1..p.2, dV (uC V', V') ^ 2) ≤
      Cb * |p.1| ^ (2 + (4 * N - 1) / (4 * N ^ 2)) :=
    hb1.trans (mul_le_mul_of_nonneg_right (le_max_left C₁ C₂) (Real.rpow_nonneg (abs_nonneg p.1) _))
  have hbdu : (∫ u' in p.1..uC p.2, |u'| ^ (c ^ 2) * dU (u', VC u') ^ 2) ≤
      Cb * |p.1| ^ ((5 * N - 1) / (2 * N ^ 2)) :=
    hb2.trans (mul_le_mul_of_nonneg_right (le_max_right C₁ C₂) (Real.rpow_nonneg (abs_nonneg p.1) _))
  exact energyEstimatesII_of_boundaryBounds n hn hc hΛ hp ψ Err hψ heq hCb hbdV hbdu

/-- `HasCurveCData`-parameterized variant of `energyEstimatesIIProposition`
(`main-2026-12-04.tex` L.1499–1530), assembling
`Rii283.Universal.boundaryTermDVPsiOnC_of_curveData`,
`Rii283.Universal.boundaryTermDuPsiOnC_of_curveData`, and
`energyEstimatesII_of_boundaryBounds` with constant `C(n, |Λ|, A)`. -/
theorem energyEstimatesIIProposition_of_curveData
    (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0) (A : ℝ) (hA : 0 < A) :
    ∃ U > 0, ∃ C > 0, ∀ c : ℝ, c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n) →
      ∀ uIn ∈ Set.Ico (-U) 0, ∀ p ∈ regionIIV n c Λ uIn,
        ∀ Ω2 r φ Err : ℝ × ℝ → ℝ,
          let RI := regionI c Λ uIn
          let D := regionIIRect n c Λ uIn p.1 p.2
          let Dv := (fun q : ℝ × ℝ => (q.1, -|q.2| ^ (2 * n))) '' D
          let κ := kappaLN n c Λ
          let N : ℝ := n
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
          let dV := partialV D ψ
          IsDoubleNullSolution 2 Λ RI Ω2 r φ →
          IsDoubleNullSolution 2 Λ (RI ∪ Dv) Ω2 r φ →
          HasCurveCData c Λ uIn RI A Ω2 r φ →
          ContDiffOn ℝ 2 ψ D →
          (∀ q ∈ D, 2 * partialU D (partialV D ψ) q - |q.1|⁻¹ * partialV D ψ q +
              (2 * N * |q.1|⁻¹ * |q.2| ^ (2 * N - 1) + κ * |q.1| ^ (c ^ 2 + 1)) *
                partialU D ψ q =
            2 * N * |q.2| ^ (2 * N - 1) * Err q) →
          -- `a priori estimate dV psi`
          ((∫ W in VC p.1..p.2, dV (p.1, W) ^ 2) +
              (∫ u' in p.1..uC p.2, ∫ W in VC u'..p.2, |u'|⁻¹ * dV (u', W) ^ 2) ≤
            C * (|p.1| ^ (2 + (4 * N - 1) / (4 * N ^ 2)) +
              ∫ u' in p.1..uC p.2, ∫ W in VC u'..p.2,
                (κ * |u'| ^ (c ^ 2 + 1) * |dU (u', W) * dV (u', W)| +
                  N * |u'|⁻¹ * |W| ^ (2 * N - 1) * |dU (u', W) * dV (u', W)| +
                  N * |W| ^ (2 * N - 1) * |Err (u', W) * dV (u', W)|))) ∧
          -- `a priori estimate du psi`
          ((∫ u' in p.1..uC p.2, |u'| ^ (c ^ 2) * dU (u', p.2) ^ 2) ≤
            C * (|p.1| ^ ((5 * N - 1) / (2 * N ^ 2)) +
              ∫ u' in p.1..uC p.2, ∫ W in VC u'..p.2,
                (|u'| ^ (c ^ 2 - 1) * |dU (u', W) * dV (u', W)| +
                  |u'| ^ (c ^ 2) * |W| ^ (2 * N - 1) * |Err (u', W) * dU (u', W)|))) := by
  obtain ⟨U₁, hU₁, C₁, hC₁, H₁⟩ := Rii283.Universal.boundaryTermDVPsiOnC_of_curveData n hn Λ hΛ A hA
  obtain ⟨U₂, hU₂, C₂, hC₂, H₂⟩ := Rii283.Universal.boundaryTermDuPsiOnC_of_curveData n hn Λ hΛ A hA
  let Cb : ℝ := max C₁ C₂
  have hCb : 0 ≤ Cb := le_trans hC₁.le (le_max_left C₁ C₂)
  have hNpos : (0 : ℝ) < (n : ℝ) := by
    have hn4 : (4 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  refine ⟨min U₁ U₂, lt_min hU₁ hU₂, max Cb (2 * (n : ℝ)), by positivity, ?_⟩
  intro c hc uIn huIn p hp Ω2 r φ Err RI D Dv κ N VC uC θC φC φa w ψ dU dV
    hRI hS hdata hψ heq
  have huIn₁ : uIn ∈ Set.Ico (-U₁) 0 := ⟨by linarith [huIn.1, min_le_left U₁ U₂], huIn.2⟩
  have huIn₂ : uIn ∈ Set.Ico (-U₂) 0 := ⟨by linarith [huIn.1, min_le_right U₁ U₂], huIn.2⟩
  have hb1 := (H₁ c hc uIn huIn₁ p hp Ω2 r φ hRI hS hdata).2
  have hb2 := (H₂ c hc uIn huIn₂ p hp Ω2 r φ hRI hS hdata).2.1
  have hbdV : (∫ V' in VC p.1..p.2, dV (uC V', V') ^ 2) ≤
      Cb * |p.1| ^ (2 + (4 * N - 1) / (4 * N ^ 2)) :=
    hb1.trans (mul_le_mul_of_nonneg_right (le_max_left C₁ C₂) (Real.rpow_nonneg (abs_nonneg p.1) _))
  have hbdu : (∫ u' in p.1..uC p.2, |u'| ^ (c ^ 2) * dU (u', VC u') ^ 2) ≤
      Cb * |p.1| ^ ((5 * N - 1) / (2 * N ^ 2)) :=
    hb2.trans (mul_le_mul_of_nonneg_right (le_max_right C₁ C₂) (Real.rpow_nonneg (abs_nonneg p.1) _))
  exact energyEstimatesII_of_boundaryBounds n hn hc hΛ hp ψ Err hψ heq hCb hbdV hbdu

/-- Conditional assembly matching the exact frozen Section 4 `CriticalCollapse.regionIIEnergyEstimate`
statement (`CriticalCollapse/Section4/RegionIIEnergyEstimate.lean`), given an explicit witness
for the `C²` regularity of `ψ` and `(wave eq for psi II)` on `D`. -/
theorem regionIIEnergyEstimate_of_inputs (n : ℕ) (hn : 4 ≤ n) (c : ℝ) (_hc : 0 < c)
    (hcn : c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n)) (Λ : ℝ) (hΛ : Λ < 0)
    (hDiffEqPsi :
      ∀ A > 0, ∃ Ud > 0, ∀ uIn ∈ Set.Ico (-Ud) 0, ∀ p ∈ regionIIV n c Λ uIn,
        ∀ Ω2 r φ : ℝ × ℝ → ℝ,
          let RI := regionI c Λ uIn
          let R := regionII c Λ uIn
          let D := regionIIRect n c Λ uIn p.1 p.2
          let Dv := (fun q : ℝ × ℝ => (q.1, -|q.2| ^ (2 * n))) '' D
          let S := RI ∪ Dv
          let κ := kappaLN n c Λ
          let N : ℝ := n
          let θC : ℝ → ℝ := fun v =>
            Real.sqrt (r (uCurve c Λ v, v)) * partialV RI φ (uCurve c Λ v, v) /
              partialV RI r (uCurve c Λ v, v)
          let φC : ℝ → ℝ := fun u => φ (u, vCurve c Λ u)
          let φa := phiA c Λ θC φC
          let Fa : ℝ × ℝ → ℝ := fun q =>
            2 * partialU R (partialV R φa) q + (-q.1 / 2)⁻¹ * (-(1 / 2)) * partialV R φa q +
              (-q.1 / 2)⁻¹ * dvRA c Λ q * partialU R φa q
          let w : ℝ × ℝ → ℝ × ℝ := fun q => (q.1, -|q.2| ^ (2 * n))
          let ψ : ℝ × ℝ → ℝ := fun q => φ (w q) - φa (w q)
          let Err : ℝ × ℝ → ℝ := fun q =>
            -Fa (w q) -
              ((r (w q))⁻¹ * partialU S r (w q) - (-(w q).1 / 2)⁻¹ * (-(1 / 2))) *
                partialV S φ (w q) -
              ((r (w q))⁻¹ * partialV S r (w q) - (-(w q).1 / 2)⁻¹ * dvRA c Λ (w q)) *
                partialU S φ (w q)
          (∀ k : ℕ, 2 ≤ k → IsDoubleNullSolution k Λ RI Ω2 r φ) →
          IsDoubleNullSolution 2 Λ (RI ∪ Dv) Ω2 r φ →
          (∀ q ∈ Dv, 0 < r q) →
          HasCurveCData c Λ uIn RI A Ω2 r φ →
          ContDiffOn ℝ 2 ψ D ∧
          (∀ q ∈ D, 2 * partialU D (partialV D ψ) q - |q.1|⁻¹ * partialV D ψ q +
              (2 * N * |q.1|⁻¹ * |q.2| ^ (2 * N - 1) + κ * |q.1| ^ (c ^ 2 + 1)) *
                partialU D ψ q =
            2 * N * |q.2| ^ (2 * N - 1) * Err q)) :
    ∀ A > 0, ∃ U > 0, ∃ C > 0, ∀ uIn ∈ Set.Ico (-U) 0, ∀ p ∈ regionIIV n c Λ uIn,
      ∀ Ω2 r φ : ℝ × ℝ → ℝ,
      let RI := regionI c Λ uIn
      let R := regionII c Λ uIn
      let D := regionIIRect n c Λ uIn p.1 p.2
      let Dv := (fun q : ℝ × ℝ => (q.1, -|q.2| ^ (2 * n))) '' D
      let S := RI ∪ Dv
      let _α := alphaC c
      let κ := kappaLN n c Λ
      let N : ℝ := n
      let VC : ℝ → ℝ := fun u' => coordV n (vCurve c Λ u')
      let uC : ℝ → ℝ := fun W => uCurve c Λ (-|W| ^ (2 * n))
      let θC : ℝ → ℝ := fun v =>
        Real.sqrt (r (uCurve c Λ v, v)) * partialV RI φ (uCurve c Λ v, v) /
          partialV RI r (uCurve c Λ v, v)
      let φC : ℝ → ℝ := fun u => φ (u, vCurve c Λ u)
      let φa := phiA c Λ θC φC
      let Fa : ℝ × ℝ → ℝ := fun q =>
        2 * partialU R (partialV R φa) q + (-q.1 / 2)⁻¹ * (-(1 / 2)) * partialV R φa q +
          (-q.1 / 2)⁻¹ * dvRA c Λ q * partialU R φa q
      let w : ℝ × ℝ → ℝ × ℝ := fun q => (q.1, -|q.2| ^ (2 * n))
      let ψ : ℝ × ℝ → ℝ := fun q => φ (w q) - φa (w q)
      let Err : ℝ × ℝ → ℝ := fun q =>
        -Fa (w q) -
          ((r (w q))⁻¹ * partialU S r (w q) - (-(w q).1 / 2)⁻¹ * (-(1 / 2))) *
            partialV S φ (w q) -
          ((r (w q))⁻¹ * partialV S r (w q) - (-(w q).1 / 2)⁻¹ * dvRA c Λ (w q)) *
            partialU S φ (w q)
      let dU := partialU D ψ
      let dV := partialV D ψ
      (∀ k : ℕ, 2 ≤ k → IsDoubleNullSolution k Λ RI Ω2 r φ) →
      IsDoubleNullSolution 2 Λ (RI ∪ Dv) Ω2 r φ →
      (∀ q ∈ Dv, 0 < r q) →
      HasCurveCData c Λ uIn RI A Ω2 r φ →
      -- `a priori estimate dV psi`
      (∫ W in VC p.1..p.2, dV (p.1, W) ^ 2) +
          (∫ u' in p.1..uC p.2, ∫ W in VC u'..p.2, |u'|⁻¹ * dV (u', W) ^ 2) ≤
        C * (|p.1| ^ (2 + (4 * N - 1) / (4 * N ^ 2)) +
          ∫ u' in p.1..uC p.2, ∫ W in VC u'..p.2,
            (κ * |u'| ^ (c ^ 2 + 1) * |dU (u', W) * dV (u', W)| +
              N * |u'|⁻¹ * |W| ^ (2 * N - 1) * |dU (u', W) * dV (u', W)| +
              N * |W| ^ (2 * N - 1) * |Err (u', W) * dV (u', W)|)) ∧
      -- `a priori estimate du psi`
      (∫ u' in p.1..uC p.2, |u'| ^ (c ^ 2) * dU (u', p.2) ^ 2) ≤
        C * (|p.1| ^ ((5 * N - 1) / (2 * N ^ 2)) +
          ∫ u' in p.1..uC p.2, ∫ W in VC u'..p.2,
            (|u'| ^ (c ^ 2 - 1) * |dU (u', W) * dV (u', W)| +
              |u'| ^ (c ^ 2) * |W| ^ (2 * N - 1) * |Err (u', W) * dU (u', W)|)) := by
  intro A hA
  obtain ⟨Ud, hUd, hDiff⟩ := hDiffEqPsi A hA
  obtain ⟨Ue, hUe, C, hC, H⟩ := energyEstimatesIIProposition_of_curveData n hn Λ hΛ A hA
  refine ⟨min Ud Ue, lt_min hUd hUe, C, hC, ?_⟩
  intro uIn huIn p hp Ω2 r φ RI R D Dv S _α κ N VC uC θC φC φa Fa w ψ Err dU dV
    hRIk hS hr hdata
  have huIn_d : uIn ∈ Set.Ico (-Ud) 0 := ⟨by linarith [huIn.1, min_le_left Ud Ue], huIn.2⟩
  have huIn_e : uIn ∈ Set.Ico (-Ue) 0 := ⟨by linarith [huIn.1, min_le_right Ud Ue], huIn.2⟩
  have hRI2 : IsDoubleNullSolution 2 Λ RI Ω2 r φ := hRIk 2 le_rfl
  obtain ⟨hψ, heq⟩ := hDiff uIn huIn_d p hp Ω2 r φ hRIk hS hr hdata
  exact H c hcn uIn huIn_e p hp Ω2 r φ Err hRI2 hS hdata hψ heq

end RootAssembly

end CriticalCollapse.Eii303
