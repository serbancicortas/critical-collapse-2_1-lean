module

public import CriticalCollapse.Proofs.Mgp282.H1Slice
public import CriticalCollapse.Proofs.Mgv242.QuarticIntegrated

@[expose] public section
namespace CriticalCollapse.Mgh1290
open Set Filter Topology MeasureTheory Mgd230 Mg155 Cont180 Mgv242 Mgp282

section
variable {k : ℕ} {Λ R : ℝ} {φd : ℝ → ℝ} {D : Set (ℝ × ℝ)}
  {Ω r φ : ℝ × ℝ → ℝ} {a : ℝ}
variable (hΛ : Λ < 0) {ρ₀ : ℝ} (hρ₀ : ρ₀ ∈ Ioc 0 R) (hm : Elem.dataMass Λ R φd ρ₀ < 1)
  (hd : IsDevelopment k Λ R φd D Ω r φ)
  (hDp : deltaP a ⊆ D) (hv : ∀ q ∈ deltaP a, 0 < partialV D r q) (ha2 : a ≤ 2 * ρ₀)
  {u₀ : ℝ} (hu : u₀ ∈ Ico 0 a) {r₁ : ℝ} (hr₁ : r₁ ∈ Ioc 0 (r (u₀, a)))
  {u₁ : ℝ} (h01 : u₀ ≤ u₁) (h1a : u₁ < a)
  (h1v : u₁ ≤ generatorV hd hDp hv hu r₁ ⟨hr₁.1.le, hr₁.2⟩)
include hΛ hρ₀ hm hd hDp hv ha2 hu hr₁ h01 h1a h1v

/-- On `[u_B(u₀), u_B(u₁)]`, the outer boundary radius `generatorRadius` along `χ(u₀, r₁)`
equals `r(t, v₁)` for `s = u_B(t)`, lies in `[0, r₁]`, and is continuous in `s`. -/
lemma generatorRadius_slice_facts :
    let v₁ := generatorV hd hDp hv hu r₁ ⟨hr₁.1.le, hr₁.2⟩
    (∀ t ∈ Icc u₀ u₁,
      generatorRadius hd hDp hv hu (uB D r t) r₁ = r (t, v₁) ∧
      0 ≤ generatorRadius hd hDp hv hu (uB D r t) r₁ ∧
      generatorRadius hd hDp hv hu (uB D r t) r₁ ≤ r₁ ∧
      generatorRadius hd hDp hv hu (uB D r t) r₁ ≤ r (t, a)) ∧
    ContinuousOn (fun s => generatorRadius hd hDp hv hu s r₁)
      (Icc (uB D r u₀) (uB D r u₁)) := by
  dsimp only
  have ha : 0 < a := hu.1.trans_lt hu.2
  have hm' := uB_strictMono hd hDp hΛ ha.le
  set s0 := uB D r u₀
  set s1 := uB D r u₁
  set v₁ := generatorV hd hDp hv hu r₁ ⟨hr₁.1.le, hr₁.2⟩
  have hv₁ := generatorV_spec hd hDp hv hu ⟨hr₁.1.le, hr₁.2⟩
  have hv₁' : sliceInverse r u₀ a r₁ = v₁ :=
    (generatorV_eq_sliceInverse hd hDp hv hu ⟨hr₁.1.le, hr₁.2⟩).symm
  have hval : ∀ t ∈ Icc u₀ u₁,
      generatorRadius hd hDp hv hu (uB D r t) r₁ = r (t, v₁) ∧
      0 ≤ generatorRadius hd hDp hv hu (uB D r t) r₁ ∧
      generatorRadius hd hDp hv hu (uB D r t) r₁ ≤ r₁ ∧
      generatorRadius hd hDp hv hu (uB D r t) r₁ ≤ r (t, a) := by
    intro t ht
    have htI : t ∈ Ico u₀ a := ⟨ht.1, ht.2.trans_lt h1a⟩
    have htv : t ≤ v₁ := ht.2.trans h1v
    have hle : r (u₀, t) ≤ r₁ := by
      rw [← hv₁.2]
      exact (radius_slice_strictMono hd hDp hv hu).monotoneOn ⟨htI.1, htI.2.le⟩ hv₁.1 htv
    have hx : r₁ ∈ Icc (r (u₀, t)) (r (u₀, a)) := ⟨hle, hr₁.2⟩
    have hEq := generatorRadius_eq hd hΛ hDp hv hu htI hx
    rw [hv₁'] at hEq
    refine ⟨hEq, ?_, ?_, ?_⟩
    · rw [hEq]
      exact slice_radius_nonneg hd hΛ hDp hv hu ⟨ht.1, htI.2.le⟩ htI.2
        ⟨htv, hv₁.1.2⟩
    · rw [hEq, ← hv₁.2]
      exact radius_decreasing hd hΛ hDp hv hu hρ₀ hm ha2 htI htv hv₁.1.2
    · rw [hEq]
      have hsub : Icc t a ⊆ Icc t a := Subset.rfl
      exact (radius_slice_strictMono hd hDp hv ⟨hu.1.trans ht.1, htI.2⟩).monotoneOn
        ⟨htv, hv₁.1.2⟩ ⟨htI.2.le, le_rfl⟩ hv₁.1.2
  refine ⟨hval, ?_⟩
  set T : ℝ → ℝ := Function.invFunOn (uB D r) (Icc 0 a)
  have hTc : ContinuousOn T (uB D r '' Icc 0 a) :=
    Gt36P.Chart.gt36_continuousOn_invFunOn isCompact_Icc (uB_continuous hd hDp hΛ ha.le)
      hm'.injOn
  have hTt : ∀ t ∈ Icc 0 a, T (uB D r t) = t := fun t ht => hm'.injOn.leftInvOn_invFunOn ht
  have hs_img : ∀ s ∈ Icc s0 s1, s ∈ uB D r '' Icc 0 a := by
    intro s hs
    obtain ⟨t, ht, hts⟩ := uB_exists_time hd hΛ hDp hv hu h01 h1a hs
    exact ⟨t, ⟨hu.1.trans ht.1, (ht.2.trans_lt h1a).le⟩, hts⟩
  have hrc : ContinuousOn r D := hd.2.2.2.2.2.1.2.2.2.1.continuousOn
  have hRc : ContinuousOn (fun s => r (T s, v₁)) (Icc s0 s1) := by
    refine hrc.comp ((hTc.mono hs_img).prodMk continuousOn_const) (fun s hs => ?_)
    obtain ⟨t, ht, hts⟩ := uB_exists_time hd hΛ hDp hv hu h01 h1a hs
    have hTs : T s = t := by rw [← hts]; exact hTt t ⟨hu.1.trans ht.1, (ht.2.trans_lt h1a).le⟩
    rw [hTs]
    exact hDp (mem_deltaP_iff.mpr ⟨hu.1.trans ht.1, ht.2.trans h1v, hv₁.1.2, ht.2.trans_lt h1a⟩)
  refine hRc.congr (fun s hs => ?_)
  obtain ⟨t, ht, hts⟩ := uB_exists_time hd hΛ hDp hv hu h01 h1a hs
  have hTs : T s = t := by rw [← hts]; exact hTt t ⟨hu.1.trans ht.1, (ht.2.trans_lt h1a).le⟩
  rw [← hts, (hval t ht).1]
  dsimp only
  rw [hts, hTs]

/-- Any function `F` that agrees on `r > 0` in `Φ(Δ_p)` with a function `G` continuous on `Φ(Δ_p)`
has `IntervalIntegrable` radial slice integrals over `s ∈ [u_B(u₀), u_B(u₁)]`. -/
lemma slice_integral_intervalIntegrable {F G : ℝ × ℝ → ℝ}
    (hG : ContinuousOn G (bondiImage D r a))
    (hFG : ∀ q ∈ bondiImage D r a, 0 < q.2 → F q = G q) :
    IntervalIntegrable
      (fun s => ∫ y in (0 : ℝ)..generatorRadius hd hDp hv hu s r₁, F (s, y))
      volume (uB D r u₀) (uB D r u₁) := by
  have ha : 0 < a := hu.1.trans_lt hu.2
  have hm' := uB_strictMono hd hDp hΛ ha.le
  set s0 := uB D r u₀
  set s1 := uB D r u₁
  have hs01 : s0 ≤ s1 := hm'.monotoneOn ⟨hu.1, hu.2.le⟩ ⟨hu.1.trans h01, h1a.le⟩ h01
  obtain ⟨hval, hRc⟩ := generatorRadius_slice_facts hΛ hρ₀ hm hd hDp hv ha2 hu hr₁ h01 h1a h1v
  set Rf : ℝ → ℝ := fun s => generatorRadius hd hDp hv hu s r₁
  set Om : Set (ℝ × ℝ) := (Icc s0 s1 ×ˢ Icc (0 : ℝ) r₁) ∩ {p | p.2 ≤ Rf p.1}
  have hOm_closed : IsClosed Om := by
    have hc : ContinuousOn (fun p : ℝ × ℝ => Rf p.1 - p.2) (Icc s0 s1 ×ˢ Icc (0 : ℝ) r₁) :=
      (hRc.comp continuousOn_fst (fun p hp => hp.1)).sub continuousOn_snd
    have hpre := hc.preimage_isClosed_of_isClosed (isClosed_Icc.prod isClosed_Icc)
      (isClosed_Ici (a := (0 : ℝ)))
    convert hpre using 2
    ext p
    simp [sub_nonneg]
  have hOm_compact : IsCompact Om :=
    (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset hOm_closed inter_subset_left
  have hbI : ∀ p ∈ Om, p ∈ bondiImage D r a := by
    rintro ⟨s, y⟩ ⟨⟨hs, hy⟩, hyR⟩
    obtain ⟨t, ht, rfl⟩ := uB_exists_time hd hΛ hDp hv hu h01 h1a hs
    have htI : t ∈ Ico u₀ a := ⟨ht.1, ht.2.trans_lt h1a⟩
    have hyR' : y ≤ r (t, a) := hyR.trans (hval t ht).2.2.2
    obtain ⟨v, -, hp, he⟩ := section_mem hΛ hd hDp hv hu htI ⟨hy.1, hyR'⟩
    exact ⟨(t, v), hp, he⟩
  have hint2 : Integrable (Om.indicator G) volume := by
    rw [integrable_indicator_iff hOm_closed.measurableSet]
    exact (hG.mono hbI).integrableOn_compact hOm_compact
  have hint1 : Integrable (fun s => ∫ y, Om.indicator G (s, y)) volume := by
    have : Integrable (Om.indicator G) ((volume : Measure ℝ).prod volume) := by
      rw [← Measure.volume_eq_prod]; exact hint2
    exact this.integral_prod_left
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hs01]
  refine hint1.integrableOn.congr_fun (fun s hs => ?_) measurableSet_Ioc
  have hs' : s ∈ Icc s0 s1 := ⟨hs.1.le, hs.2⟩
  obtain ⟨t, ht, hts⟩ := uB_exists_time hd hΛ hDp hv hu h01 h1a hs'
  have hRf0 : 0 ≤ Rf s := by rw [← hts]; exact (hval t ht).2.1
  have hRfle : Rf s ≤ r₁ := by rw [← hts]; exact (hval t ht).2.2.1
  show ∫ y, Om.indicator G (s, y) = _
  have e1 : ∀ y, Om.indicator G (s, y) = (Icc 0 (Rf s)).indicator (fun y => G (s, y)) y := by
    intro y
    by_cases hy : y ∈ Icc 0 (Rf s)
    · have : (s, y) ∈ Om := ⟨⟨hs', hy.1, hy.2.trans hRfle⟩, hy.2⟩
      rw [indicator_of_mem this, indicator_of_mem hy]
    · have : (s, y) ∉ Om := by
        rintro ⟨⟨-, h1, h2⟩, h3⟩
        exact hy ⟨h1, h3⟩
      rw [indicator_of_notMem this, indicator_of_notMem hy]
  simp_rw [e1]
  rw [integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hRf0, intervalIntegral.integral_of_le hRf0,
    intervalIntegral.integral_of_le hRf0]
  refine setIntegral_congr_fun measurableSet_Ioc (fun y hy => ?_)
  have hsec : (s, y) ∈ bondiImage D r a := hbI _ ⟨⟨hs', hy.1.le, hy.2.trans hRfle⟩, hy.2⟩
  exact (hFG (s, y) hsec hy.1).symm

/-- Fixed-slice `IntervalIntegrable` for a function agreeing on `r > 0` in `Φ(Δ_p)` with a
function continuous on `Φ(Δ_p)`. -/
lemma fixed_slice_intervalIntegrable {F G : ℝ × ℝ → ℝ}
    (hG : ContinuousOn G (bondiImage D r a))
    (hFG : ∀ q ∈ bondiImage D r a, 0 < q.2 → F q = G q)
    {t : ℝ} (ht : t ∈ Icc u₀ u₁) :
    IntervalIntegrable
      (fun y => F (uB D r t, y))
      volume 0 (generatorRadius hd hDp hv hu (uB D r t) r₁) := by
  have htI : t ∈ Ico u₀ a := ⟨ht.1, ht.2.trans_lt h1a⟩
  have hval := (generatorRadius_slice_facts hΛ hρ₀ hm hd hDp hv ha2 hu hr₁ h01 h1a h1v).1 t ht
  set b := generatorRadius hd hDp hv hu (uB D r t) r₁
  have hsec : MapsTo (fun y : ℝ => (uB D r t, y)) (Icc 0 b) (bondiImage D r a) := by
    intro y hy
    obtain ⟨v, -, hp, he⟩ := section_mem hΛ hd hDp hv hu htI ⟨hy.1, hy.2.trans hval.2.2.2⟩
    exact ⟨(t, v), hp, he⟩
  have hGc : ContinuousOn (fun y => G (uB D r t, y)) (Icc 0 b) :=
    hG.comp (continuousOn_const.prodMk continuousOn_id) hsec
  have hGi := hGc.intervalIntegrable_of_Icc (μ := volume) hval.2.1
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hval.2.1] at hGi ⊢
  refine hGi.congr_fun (fun y hy => ?_) measurableSet_Ioc
  exact (hFG (uB D r t, y) (hsec ⟨hy.1.le, hy.2⟩) hy.1).symm

end

section
variable {k : ℕ} {Λ R : ℝ} {φd : ℝ → ℝ} {D : Set (ℝ × ℝ)}
  {Ω r φ : ℝ × ℝ → ℝ} {a : ℝ}
variable (hΛ : Λ < 0) {ρ₀ : ℝ} (hρ₀ : ρ₀ ∈ Ioc 0 R) (hm : Elem.dataMass Λ R φd ρ₀ < 1)
  (hd : IsDevelopment k Λ R φd D Ω r φ)
  (hDp : deltaP a ⊆ D) (hv : ∀ q ∈ deltaP a, 0 < partialV D r q) (ha2 : a ≤ 2 * ρ₀)
include hΛ hρ₀ hm hd hDp hv ha2

/-- Fixed-slice `MG-H1#hardy-ibp` (Steps 2-3, MASS-GAP L388-398) extended to `b ∈ [0, r(t,a)]`,
so that generators arriving at `Γ` (`b = 0`) are covered uniformly. -/
lemma mgH1HardyIbp_slice_nonneg {t b : ℝ} (ht : t ∈ Ico 0 a) (hb : b ∈ Icc 0 (r (t, a))) :
    let U := bondiImage D r a
    let gb := bondiGamBar D r a
    let ps := bondiPsi D r φ a
    let s := uB D r t
    let B := gb (s, b) * ps (s, b) ^ 2 / b ^ 2
    let P := fun y => gb (s, y) * partialV U ps (s, y) ^ 2 / y
    let Q := fun y => gb (s, y) * ps (s, y) ^ 2 / y ^ 3
    let Gm := fun y => partialV U gb (s, y) * ps (s, y) ^ 2 / y ^ 2
    let T := fun y => 3 * gb (s, y) / (8 * y ^ 2) * partialV U (fun q => ps q ^ 2) (s, y)
    (B + (∫ y in 0..b, Q y) ≤ (∫ y in 0..b, P y) + ∫ y in 0..b, Gm y) ∧
    ((∫ y in 0..b, T y) = 3 / 8 * B +
      (6 * (∫ y in 0..b, Q y) - 3 * (∫ y in 0..b, Gm y)) / 8) ∧
    ((∫ y in 0..b, P y) - (∫ y in 0..b, T y) ≥
      ((∫ y in 0..b, P y) + (∫ y in 0..b, Q y)) / 8 - (∫ y in 0..b, Gm y) / 2) := by
  have ha : 0 < a := ht.1.trans_lt ht.2
  rcases eq_or_lt_of_le hb.1 with rfl | hbpos
  · dsimp only
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, div_zero,
      intervalIntegral.integral_same, add_zero, zero_add, mul_zero, sub_zero, le_refl,
      ge_iff_le]
    norm_num
  · exact mgH1HardyIbp_slice hΛ hd hρ₀ hm ha ha2 hDp hv ht ⟨hbpos, hb.2⟩

end

/-- Graph node `MG-H1#hardy-ibp` (Steps 2-3; WCC2
l.1094-1108), development form: in the `MG-GEOM` / `MG-DOMAIN` setting (`Λ < 0`, `ρ₀ ∈ (0,R]`,
`𝔪(φ_d,ρ₀) < 1`, `Δ_p(a) ⊆ D`, `∂_v r > 0` on `Δ_p(a)`, `a ≤ 2 ρ₀`),
(i) at every slice `s = u_B(t)` (`t ∈ [0, a)`) and radius `b ∈ [0, r(t,a)]`, Hardy `(H)`,
exact radial IBP, and `1/8`-coercivity hold for `P`, `Q`, `Gm`, `T`;
(ii) integrating the slice coercivity in `s ∈ [u_B(u₀), u_B(u₁)]` along `R₁(s) = r(χ(u₀, r₁)(s))`
for `u₀ ∈ [0, a)`, `r₁ ∈ (0, r(u₀, a)]`, `u₀ ≤ u₁ < a` with `u₁ ≤ generatorV ... r₁` gives
the stated lower bound for the left side of `(E-ψ)`:
`S(u₁) + ∬ (P - T) ≥ S(u₁) + (1/8) ∬ (P + Q) - (1/2) ∬ Gm`. -/
theorem mgH1HardyIbp_dev {k : ℕ} {Λ R : ℝ} {φd : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ} {a ρ₀ : ℝ}
    (hΛ : Λ < 0) (hd : IsDevelopment k Λ R φd D Ω r φ)
    (hρ₀ : ρ₀ ∈ Ioc 0 R) (hm : Elem.dataMass Λ R φd ρ₀ < 1)
    (hDp : deltaP a ⊆ D) (hv : ∀ q ∈ deltaP a, 0 < partialV D r q) (ha2 : a ≤ 2 * ρ₀) :
    let U := bondiImage D r a
    let gb := bondiGamBar D r a
    let ps := bondiPsi D r φ a
    let P : ℝ × ℝ → ℝ := fun q => gb q * partialV U ps q ^ 2 / q.2
    let Q : ℝ × ℝ → ℝ := fun q => gb q * ps q ^ 2 / q.2 ^ 3
    let Gm : ℝ × ℝ → ℝ := fun q => partialV U gb q * ps q ^ 2 / q.2 ^ 2
    let T : ℝ × ℝ → ℝ := fun q => 3 * gb q / (8 * q.2 ^ 2) * partialV U (fun q' => ps q' ^ 2) q
    (∀ t ∈ Ico 0 a, ∀ b ∈ Icc 0 (r (t, a)),
      let s := uB D r t
      let B := gb (s, b) * ps (s, b) ^ 2 / b ^ 2
      (B + (∫ y in 0..b, Q (s, y)) ≤ (∫ y in 0..b, P (s, y)) + ∫ y in 0..b, Gm (s, y)) ∧
      ((∫ y in 0..b, T (s, y)) = 3 / 8 * B +
        (6 * (∫ y in 0..b, Q (s, y)) - 3 * (∫ y in 0..b, Gm (s, y))) / 8) ∧
      ((∫ y in 0..b, P (s, y)) - (∫ y in 0..b, T (s, y)) ≥
        ((∫ y in 0..b, P (s, y)) + (∫ y in 0..b, Q (s, y))) / 8 -
          (∫ y in 0..b, Gm (s, y)) / 2)) ∧
    (∀ (u₀ : ℝ) (hu : u₀ ∈ Ico 0 a) (r₁ : ℝ) (hr₁ : r₁ ∈ Ioc 0 (r (u₀, a)))
      (u₁ : ℝ), u₀ ≤ u₁ → u₁ < a → u₁ ≤ generatorV hd hDp hv hu r₁ ⟨hr₁.1.le, hr₁.2⟩ →
      let R₁ := fun s => generatorRadius hd hDp hv hu s r₁
      let Su1 := ∫ y in (0 : ℝ)..R₁ (uB D r u₁), partialV U ps (uB D r u₁, y) ^ 2
      Su1 + (∫ s in (uB D r u₀)..(uB D r u₁), ∫ y in (0 : ℝ)..R₁ s, (P (s, y) - T (s, y))) ≥
        Su1 + 1 / 8 * (∫ s in (uB D r u₀)..(uB D r u₁),
            ∫ y in (0 : ℝ)..R₁ s, (P (s, y) + Q (s, y))) -
          1 / 2 * (∫ s in (uB D r u₀)..(uB D r u₁), ∫ y in (0 : ℝ)..R₁ s, Gm (s, y))) := by
  dsimp only
  refine ⟨fun t ht b hb => mgH1HardyIbp_slice_nonneg hΛ hρ₀ hm hd hDp hv ha2 ht hb, ?_⟩
  intro u₀ hu r₁ hr₁ u₁ h01 h1a h1v
  set U := bondiImage D r a
  set gb := bondiGamBar D r a
  set X := bondiX D r φ a
  set ps := bondiPsi D r φ a
  set P : ℝ × ℝ → ℝ := fun q => gb q * partialV U ps q ^ 2 / q.2
  set Q : ℝ × ℝ → ℝ := fun q => gb q * ps q ^ 2 / q.2 ^ 3
  set Gm : ℝ × ℝ → ℝ := fun q => partialV U gb q * ps q ^ 2 / q.2 ^ 2
  set T : ℝ × ℝ → ℝ := fun q => 3 * gb q / (8 * q.2 ^ 2) * partialV U (fun q' => ps q' ^ 2) q
  set R₁ := fun s => generatorRadius hd hDp hv hu s r₁
  set s0 := uB D r u₀
  set s1 := uB D r u₁
  have ha : 0 < a := hu.1.trans_lt hu.2
  have hm' := uB_strictMono hd hDp hΛ ha.le
  have hs01 : s0 ≤ s1 := hm'.monotoneOn ⟨hu.1, hu.2.le⟩ ⟨hu.1.trans h01, h1a.le⟩ h01
  -- Continuous extensions of P, Q, Gm, T on all of `U = bondiImage D r a`
  have hgeo := fullBondi_geometric_regularity hΛ hd ha hDp hv
  have hgc : ContinuousOn gb U := hgeo.1.continuousOn
  have hgrc : ContinuousOn (partialV U gb) U := hgeo.2.2
  have hXc : ContinuousOn X U := fun q hq =>
    (bondiX_differentiableWithinAt hΛ hd ha hDp hv hq).continuousWithinAt
  have hXrc : ContinuousOn (partialV U X) U :=
    bondiX_partialV_continuousOn (φ := φ) hΛ hd ha hDp hv
  set Pext : ℝ × ℝ → ℝ := fun q => gb q * (3 / 2 * X q + q.2 * partialV U X q) ^ 2
  set Qext : ℝ × ℝ → ℝ := fun q => gb q * X q ^ 2
  set Gmext : ℝ × ℝ → ℝ := fun q => partialV U gb q * q.2 * X q ^ 2
  set Text : ℝ × ℝ → ℝ := fun q =>
    9 / 8 * gb q * X q ^ 2 + 3 / 4 * gb q * q.2 * X q * partialV U X q
  have hPc : ContinuousOn Pext U :=
    hgc.mul (((continuousOn_const.mul hXc).add (continuousOn_snd.mul hXrc)).pow 2)
  have hQc : ContinuousOn Qext U := hgc.mul (hXc.pow 2)
  have hGmc : ContinuousOn Gmext U := (hgrc.mul continuousOn_snd).mul (hXc.pow 2)
  have hTc : ContinuousOn Text U :=
    ((continuousOn_const.mul hgc).mul (hXc.pow 2)).add
      ((((continuousOn_const.mul hgc).mul continuousOn_snd).mul hXc).mul hXrc)
  have hPeq : ∀ q ∈ U, 0 < q.2 → P q = Pext q := by
    intro q hq hq0
    dsimp only [P, Pext]
    rw [mul_div_assoc, psi_deriv_sq_div hΛ hd hDp hv hq hq0]
  have hQeq : ∀ q ∈ U, 0 < q.2 → Q q = Qext q := by
    intro q hq hq0
    dsimp only [Q, Qext]
    rw [bondiPsi_sq (D := D) (r := r) (φ := φ) (a := a) hq0.le]
    have hq0' := hq0.ne'
    field_simp
    rfl
  have hGmeq : ∀ q ∈ U, 0 < q.2 → Gm q = Gmext q := by
    intro q hq hq0
    dsimp only [Gm, Gmext]
    rw [bondiPsi_sq (D := D) (r := r) (φ := φ) (a := a) hq0.le]
    have hq0' := hq0.ne'
    field_simp
    rfl
  have hTeq : ∀ q ∈ U, 0 < q.2 → T q = Text q := by
    intro q hq hq0
    dsimp only [T, Text]
    have hd2 := (mgH1Transport_density_two hΛ hd ha hDp hv).1 q hq hq0
    calc
      3 * gb q / (8 * q.2 ^ 2) * partialV U (fun q' => ps q' ^ 2) q
        = 3 / 8 * gb q * (partialV U (fun q' => ps q' ^ 2) q / q.2 ^ 2) := by ring
      _ = 3 / 8 * gb q * (3 * X q ^ 2 + 2 * q.2 * X q * partialV U X q) := by rw [hd2]
      _ = 9 / 8 * gb q * X q ^ 2 + 3 / 4 * gb q * q.2 * X q * partialV U X q := by ring
  have hPi : IntervalIntegrable (fun s => ∫ y in 0..R₁ s, P (s, y)) volume s0 s1 :=
    slice_integral_intervalIntegrable hΛ hρ₀ hm hd hDp hv ha2 hu hr₁ h01 h1a h1v hPc hPeq
  have hQi : IntervalIntegrable (fun s => ∫ y in 0..R₁ s, Q (s, y)) volume s0 s1 :=
    slice_integral_intervalIntegrable hΛ hρ₀ hm hd hDp hv ha2 hu hr₁ h01 h1a h1v hQc hQeq
  have hGmi : IntervalIntegrable (fun s => ∫ y in 0..R₁ s, Gm (s, y)) volume s0 s1 :=
    slice_integral_intervalIntegrable hΛ hρ₀ hm hd hDp hv ha2 hu hr₁ h01 h1a h1v hGmc hGmeq
  have hTi : IntervalIntegrable (fun s => ∫ y in 0..R₁ s, T (s, y)) volume s0 s1 :=
    slice_integral_intervalIntegrable hΛ hρ₀ hm hd hDp hv ha2 hu hr₁ h01 h1a h1v hTc hTeq
  -- Rewrite `∫ y, (P - T)` and `∫ y, (P + Q)` as difference/sum of integrals
  have hsub_eq : (∫ s in s0..s1, ∫ y in 0..R₁ s, (P (s, y) - T (s, y))) =
      (∫ s in s0..s1, ∫ y in 0..R₁ s, P (s, y)) - ∫ s in s0..s1, ∫ y in 0..R₁ s, T (s, y) := by
    rw [← intervalIntegral.integral_sub hPi hTi]
    refine intervalIntegral.integral_congr (fun s hs => ?_)
    rw [uIcc_of_le hs01] at hs
    obtain ⟨t, ht, rfl⟩ := uB_exists_time hd hΛ hDp hv hu h01 h1a hs
    have hPs := fixed_slice_intervalIntegrable hΛ hρ₀ hm hd hDp hv ha2 hu hr₁ h01 h1a h1v hPc hPeq ht
    have hTs := fixed_slice_intervalIntegrable hΛ hρ₀ hm hd hDp hv ha2 hu hr₁ h01 h1a h1v hTc hTeq ht
    exact intervalIntegral.integral_sub hPs hTs
  have hadd_eq : (∫ s in s0..s1, ∫ y in 0..R₁ s, (P (s, y) + Q (s, y))) =
      (∫ s in s0..s1, ∫ y in 0..R₁ s, P (s, y)) + ∫ s in s0..s1, ∫ y in 0..R₁ s, Q (s, y) := by
    rw [← intervalIntegral.integral_add hPi hQi]
    refine intervalIntegral.integral_congr (fun s hs => ?_)
    rw [uIcc_of_le hs01] at hs
    obtain ⟨t, ht, rfl⟩ := uB_exists_time hd hΛ hDp hv hu h01 h1a hs
    have hPs := fixed_slice_intervalIntegrable hΛ hρ₀ hm hd hDp hv ha2 hu hr₁ h01 h1a h1v hPc hPeq ht
    have hQs := fixed_slice_intervalIntegrable hΛ hρ₀ hm hd hDp hv ha2 hu hr₁ h01 h1a h1v hQc hQeq ht
    exact intervalIntegral.integral_add hPs hQs
  -- Pointwise slice coercivity for all s ∈ [s0, s1]
  have hmono := intervalIntegral.integral_mono_on hs01
    ((((hPi.add hQi).const_mul (1 / 8 : ℝ))).sub (hGmi.const_mul (1 / 2 : ℝ)))
    (hPi.sub hTi) (fun s hs => ?_)
  swap
  · obtain ⟨t, ht, rfl⟩ := uB_exists_time hd hΛ hDp hv hu h01 h1a hs
    have htI : t ∈ Ico 0 a := ⟨hu.1.trans ht.1, ht.2.trans_lt h1a⟩
    have hval := (generatorRadius_slice_facts hΛ hρ₀ hm hd hDp hv ha2 hu hr₁ h01 h1a h1v).1 t ht
    have hb : R₁ (uB D r t) ∈ Icc 0 (r (t, a)) := ⟨hval.2.1, hval.2.2.2⟩
    have hslice := (mgH1HardyIbp_slice_nonneg hΛ hρ₀ hm hd hDp hv ha2 htI hb).2.2
    dsimp only at hslice ⊢
    linarith only [hslice]
  rw [intervalIntegral.integral_sub ((hPi.add hQi).const_mul _) (hGmi.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add hPi hQi, intervalIntegral.integral_sub hPi hTi] at hmono
  rw [hsub_eq, hadd_eq]
  linarith only [hmono]

/-- Graph node `MG-H1#hardy-ibp` (Steps 2-3; WCC2
l.1094-1108), in the `MG-CENTRE-REDUCTION` / `MG-DOMAIN` setting of `MG-H1`:
for `D` maximal, `Λ < 0`, `ρ₀ ∈ (0, R]`, `𝔪(φ_d, ρ₀) < 1`, `u* = a`,
(i) at every slice `s = u_B(t)` (`t ∈ [0, u*)`) and `b ∈ [0, r(t, u*)]`, Hardy `(H)`,
exact radial IBP, and `1/8`-coercivity hold;
(ii) integrating in `s ∈ [u_B(u₀), u_B(u₁)]` along `R₁(s) = r(χ(u₀, r₁)(s))` gives the stated
lower bound for the left side of `(E-ψ)`:
`S(u₁) + ∬ (P - T) ≥ S(u₁) + (1/8) ∬ (P + Q) - (1/2) ∬ Gm`. -/
theorem mgH1HardyIbp {k : ℕ} {Λ R : ℝ} {φd : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hmax : IsMaximalDevelopment k Λ R φd D Ω r φ) (hΛ : Λ < 0)
    {ρ₀ : ℝ} (hρ₀ : ρ₀ ∈ Ioc 0 R) (hm : Elem.dataMass Λ R φd ρ₀ < 1)
    {a vp : ℝ}
    (haFirst : IsLeast {u | ∃ v, (u, v) ∈ (domainOfDependence R \ D) ∩
      {q : ℝ × ℝ | q.2 ≤ 2 * ρ₀}} a)
    (hvFirst : IsLeast {v | (a, v) ∈ (domainOfDependence R \ D) ∩
      {q : ℝ × ℝ | q.2 ≤ 2 * ρ₀}} vp) :
    let hd := hmax.1
    let hcentre := Fs224.mgCentreReduction hmax hΛ hρ₀ hm haFirst hvFirst
    let hDp : deltaP a ⊆ D := fun _ hq => (hcentre.2.2.2.1 hq).1
    let hv : ∀ q ∈ deltaP a, 0 < partialV D r q := fun q hq =>
      ((Mg155.mgReg_regularRegion hΛ hd hρ₀ hm).2.2 q
        (hcentre.2.2.2.1 hq).1 (hcentre.2.2.2.1 hq).2).1
    let U := bondiImage D r a
    let gb := bondiGamBar D r a
    let ps := bondiPsi D r φ a
    let P : ℝ × ℝ → ℝ := fun q => gb q * partialV U ps q ^ 2 / q.2
    let Q : ℝ × ℝ → ℝ := fun q => gb q * ps q ^ 2 / q.2 ^ 3
    let Gm : ℝ × ℝ → ℝ := fun q => partialV U gb q * ps q ^ 2 / q.2 ^ 2
    let T : ℝ × ℝ → ℝ := fun q => 3 * gb q / (8 * q.2 ^ 2) * partialV U (fun q' => ps q' ^ 2) q
    (∀ t ∈ Ico 0 a, ∀ b ∈ Icc 0 (r (t, a)),
      let s := uB D r t
      let B := gb (s, b) * ps (s, b) ^ 2 / b ^ 2
      (B + (∫ y in 0..b, Q (s, y)) ≤ (∫ y in 0..b, P (s, y)) + ∫ y in 0..b, Gm (s, y)) ∧
      ((∫ y in 0..b, T (s, y)) = 3 / 8 * B +
        (6 * (∫ y in 0..b, Q (s, y)) - 3 * (∫ y in 0..b, Gm (s, y))) / 8) ∧
      ((∫ y in 0..b, P (s, y)) - (∫ y in 0..b, T (s, y)) ≥
        ((∫ y in 0..b, P (s, y)) + (∫ y in 0..b, Q (s, y))) / 8 -
          (∫ y in 0..b, Gm (s, y)) / 2)) ∧
    (∀ (u₀ : ℝ) (hu : u₀ ∈ Ico 0 a) (r₁ : ℝ) (hr₁ : r₁ ∈ Ioc 0 (r (u₀, a)))
      (u₁ : ℝ), u₀ ≤ u₁ → u₁ < a → u₁ ≤ generatorV hd hDp hv hu r₁ ⟨hr₁.1.le, hr₁.2⟩ →
      let R₁ := fun s => generatorRadius hd hDp hv hu s r₁
      let Su1 := ∫ y in (0 : ℝ)..R₁ (uB D r u₁), partialV U ps (uB D r u₁, y) ^ 2
      Su1 + (∫ s in (uB D r u₀)..(uB D r u₁), ∫ y in (0 : ℝ)..R₁ s, (P (s, y) - T (s, y))) ≥
        Su1 + 1 / 8 * (∫ s in (uB D r u₀)..(uB D r u₁),
            ∫ y in (0 : ℝ)..R₁ s, (P (s, y) + Q (s, y))) -
          1 / 2 * (∫ s in (uB D r u₀)..(uB D r u₁), ∫ y in (0 : ℝ)..R₁ s, Gm (s, y))) := by
  intro hd hcentre hDp hv
  exact mgH1HardyIbp_dev hΛ hd hρ₀ hm hDp hv hcentre.2.2.2.2.1

end CriticalCollapse.Mgh1290
