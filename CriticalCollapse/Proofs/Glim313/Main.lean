module

public import CriticalCollapse.Proofs.RiiOwnerB.C0XClosedSource
public import CriticalCollapse.Proofs.RiiOwnerB.BootstrapClosure
public import CriticalCollapse.Proofs.RiiOwnerA.A3Gamma
public import CriticalCollapse.Proofs.RiiOwnerA.GlobalFinalBounds
public import CriticalCollapse.Proofs.SmallB151.RegionIIGeom
public import CriticalCollapse.Section4.ConeC0Minus
public import CriticalCollapse.Section4.GammaA
public import CriticalCollapse.Section4.UCurve
public import CriticalCollapse.Model.PartialU
public import CriticalCollapse.Model.PartialV

@[expose] public section

namespace CriticalCollapse.Glim313

open Set Filter Topology MeasureTheory DoubleNull Riixi300

/-- Analytic helper for RII-GLIM (RII-MAIN-GAPS §5.6): a uniform relative
error survives a nonzero-denominator limit, with exactly the same constant. -/
theorem relativeError_limit {ι : Type*} {l : Filter ι} [NeBot l]
    {g d : ι → ℝ} {g₀ d₀ E : ℝ} (hg : Tendsto g l (𝓝 g₀))
    (hd : Tendsto d l (𝓝 d₀)) (hd₀ : d₀ ≠ 0)
    (hrep : ∀ᶠ i in l, ∃ e : ℝ, |e| ≤ E ∧ g i = (d i)⁻¹ * (1 + e)) :
    ∃ e : ℝ, |e| ≤ E ∧ g₀ = d₀⁻¹ * (1 + e) := by
  have hdn : ∀ᶠ i in l, d i ≠ 0 := hd.eventually_ne hd₀
  have hb : ∀ᶠ i in l, |g i * d i - 1| ≤ E := by
    filter_upwards [hrep, hdn] with i hi hdi
    obtain ⟨e, he, hr⟩ := hi
    rw [hr]
    convert he using 1
    congr 1
    field_simp
    ring
  refine ⟨g₀ * d₀ - 1, le_of_tendsto (((hg.mul hd).sub tendsto_const_nhds).abs) hb, ?_⟩
  field_simp
  ring

/-- Analytic helper for RII-GLIM and #c0-minus-limits (main-2026-12-04.tex L.1608–1609;
RII-MAIN-GAPS §5.6): pass the actual A8 denominator to V=0 on the frozen
Region II domain. -/
theorem gammaLimit_of_A8_clauses {n : ℕ} (hn : 1 ≤ n) {c Λ uIn C : ℝ}
    (hΛ : Λ < 0) {γ : ℝ × ℝ → ℝ}
    (hγ : ContinuousOn γ (regionIIV n c Λ uIn ∪ coneC0Minus uIn))
    (hA8 : ∀ p ∈ regionIIV n c Λ uIn, ∃ e : ℝ,
      |e| ≤ C * |p.1| ^ (2 - alphaC c) ∧
      γ p = ((4 : ℝ) ^ (2 * c ^ 2 - 1 / 2) * |p.2| ^ (2 * (n : ℝ) - 1) *
        |p.1| ^ (-c ^ 2) + |Λ| / (4 * (c ^ 2 + 2)) * |p.1| ^ 2)⁻¹ * (1 + e))
    {u : ℝ} (hu : u ∈ Ico uIn 0) :
    Tendsto (fun V : ℝ => γ (u, V)) (𝓝[<] 0) (𝓝 (γ (u, 0))) ∧
      ∃ e : ℝ, |e| ≤ C * |u| ^ (2 - alphaC c) ∧
        γ (u, 0) = 4 * (c ^ 2 + 2) * |Λ|⁻¹ * |u| ^ (-2 : ℝ) * (1 + e) := by
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hpow : 0 < 2 * (n : ℝ) - 1 := by linarith
  have hvC : coordV n (vCurve c Λ u) < 0 :=
    SmallB151.coordV_neg (by
      unfold vCurve
      have hL : 0 < |Λ| := abs_pos.2 hΛ.ne
      have hU : 0 < |u| := abs_pos.2 hu.2.ne
      exact neg_neg_of_pos (by positivity))
  have hevent : ∀ᶠ V : ℝ in 𝓝[<] 0, (u, V) ∈ regionIIV n c Λ uIn := by
    have hlow : ∀ᶠ V : ℝ in 𝓝[<] 0, coordV n (vCurve c Λ u) < V :=
      (eventually_gt_nhds hvC).filter_mono nhdsWithin_le_nhds
    filter_upwards [hlow, self_mem_nhdsWithin] with V hlow hV
    exact (SmallB151.regionIIV_iff hn c Λ uIn (u, V)).2 ⟨hu.1, hu.2, hlow.le, hV⟩
  have hline : Tendsto (fun V : ℝ => (u, V)) (𝓝[<] 0)
      (𝓝[regionIIV n c Λ uIn ∪ coneC0Minus uIn] (u, 0)) := by
    apply tendsto_nhdsWithin_iff.2
    exact ⟨tendsto_const_nhds.prodMk_nhds nhdsWithin_le_nhds,
      hevent.mono fun _ h => Or.inl h⟩
  have hlim := (hγ (u, 0) (Or.inr ⟨hu.1, hu.2, rfl⟩)).tendsto.comp hline
  refine ⟨hlim, ?_⟩
  let d : ℝ → ℝ := fun V => (4 : ℝ) ^ (2 * c ^ 2 - 1 / 2) *
    |V| ^ (2 * (n : ℝ) - 1) * |u| ^ (-c ^ 2) + |Λ| / (4 * (c ^ 2 + 2)) * |u| ^ 2
  let d₀ : ℝ := |Λ| / (4 * (c ^ 2 + 2)) * |u| ^ 2
  have hd₀ : 0 < d₀ := by
    dsimp [d₀]
    exact mul_pos (div_pos (abs_pos.2 hΛ.ne) (by positivity))
      (sq_pos_of_pos (abs_pos.2 hu.2.ne))
  have hdc : Continuous d := by
    dsimp [d]
    exact (((Real.continuous_rpow_const hpow.le).comp continuous_abs).const_mul _).mul
      continuous_const |>.add continuous_const
  have hd : Tendsto d (𝓝[<] 0) (𝓝 d₀) := by
    convert hdc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds using 1
    simp [d, d₀, Real.zero_rpow hpow.ne']
  obtain ⟨e, he, hr⟩ := relativeError_limit hlim hd hd₀.ne'
    (E := C * |u| ^ (2 - alphaC c))
    (hevent.mono fun V hV => by simpa only [d, Function.comp_apply] using hA8 (u, V) hV)
  refine ⟨e, he, ?_⟩
  rw [hr]
  congr 1
  dsimp [d₀]
  rw [Real.rpow_neg (abs_nonneg u), Real.rpow_two]
  field_simp

/-- Graph node RII-GLIM (RII-MAIN-GAPS §5.6, main-2026-12-04.tex L.1586–1611):
the complete C0X and A3 conclusions imply the boundary asymptotic, with the
unchanged A8 constant. Both named inputs retain every source clause. -/
theorem riiGlim_of_inputs (n : ℕ) (hn : 4 ≤ n) (Λ C0 C8 : ℝ)
    (hΛ : Λ < 0) (c uIn : ℝ)
    (r γ Ω2 : ℝ × ℝ → ℝ)
    (hRiiC0X :
      0 < C0 ∧
      ∃ r0 γ0 h0 Ω0 q0 : ℝ × ℝ → ℝ,
        let R := regionIIV n c Λ uIn
        let S := R ∪ coneC0Minus uIn
        EqOn r0 r R ∧
        ContinuousOn γ0 S ∧ ContinuousOn h0 S ∧
        ContinuousOn Ω0 S ∧ ContinuousOn q0 S ∧
        EqOn γ0 γ R ∧ EqOn h0 (partialV R r) R ∧
        EqOn Ω0 Ω2 R ∧ EqOn q0 (partialU R (partialV R r)) R ∧
        (∀ p ∈ coneC0Minus uIn, 0 < γ0 p ∧ 0 < h0 p ∧ 0 < Ω0 p) ∧
        (∀ p ∈ S,
          (C0⁻¹ * |p.1| ≤ r0 p ∧ r0 p ≤ C0 * |p.1|) ∧
          (C0⁻¹ * (|p.1| ^ 2 + |p.2| ^ (2 * (n : ℝ) - 1) * |p.1| ^ (-c ^ 2))⁻¹ ≤ γ0 p ∧
            γ0 p ≤ C0 * (|p.1| ^ 2 + |p.2| ^ (2 * (n : ℝ) - 1) * |p.1| ^ (-c ^ 2))⁻¹) ∧
          (C0⁻¹ * (|p.1| ^ (c ^ 2 + 2) + |p.2| ^ (2 * (n : ℝ) - 1)) ≤ h0 p ∧
            h0 p ≤ C0 * (|p.1| ^ (c ^ 2 + 2) + |p.2| ^ (2 * (n : ℝ) - 1))) ∧
          (C0⁻¹ * |p.1| ^ (c ^ 2) ≤ Ω0 p ∧ Ω0 p ≤ C0 * |p.1| ^ (c ^ 2))))
    (hImproveA3Gamma :
      0 < C8 ∧
      let R := regionIIV n c Λ uIn
      let α := alphaC c
      let γC : ℝ → ℝ := fun u => γ (u, coordV n (vCurve c Λ u))
      let ξ : ℝ × ℝ → ℝ := fun p => γ p / γC p.1
      let I : ℝ × ℝ → ℝ := fun p => (ξ p - 1) * |p.1| ^ (1 - α) -
        (c ^ 2 + α) / |p.1| - partialU R (fun q => Real.log (ξ q)) p
      let J : ℝ × ℝ → ℝ := fun p => ∫ t in uCurve c Λ (-|p.2| ^ (2 * n))..p.1, -I (t, p.2)
      ∀ p ∈ R,
        (∃ eC : ℝ, |eC| ≤ C8 * |p.1| ^ (2 - α) ∧
          (1 + eC) / γ p = (ξ p * (4 / |Λ| * |p.1| ^ (-α)))⁻¹) ∧
        (ξ p * (4 / |Λ| * |p.1| ^ (-α)))⁻¹ =
          (4 : ℝ) ^ (2 * c ^ 2 - 1 / 2) *
            (|p.2| ^ (2 * (n : ℝ) - 1) / |p.1| ^ (c ^ 2)) *
            Real.exp ((|uCurve c Λ (-|p.2| ^ (2 * n))| ^ (2 - α) -
              |p.1| ^ (2 - α)) / (2 - α) - J p) -
          |Λ| / 4 * ∫ t in uCurve c Λ (-|p.2| ^ (2 * n))..p.1,
            (|t| ^ (c ^ 2 + 1) / |p.1| ^ (c ^ 2)) *
              Real.exp ((|t| ^ (2 - α) - |p.1| ^ (2 - α)) / (2 - α) + J (t, p.2) - J p) ∧
        (∃ e₁ : ℝ, |e₁| ≤ C8 * |p.1| ^ (2 - α) ∧
          γ p = ((4 : ℝ) ^ (2 * c ^ 2 - 1 / 2) * |p.2| ^ (2 * (n : ℝ) - 1) *
            |p.1| ^ (-c ^ 2) + |Λ| / (4 * (c ^ 2 + 2)) * |p.1| ^ 2)⁻¹ * (1 + e₁)) ∧
        (∃ e₂ : ℝ, |e₂| ≤ C8 * |p.1| ^ (2 - α) ∧
          γ p = gammaA c Λ (p.1, -|p.2| ^ (2 * n)) * (1 + e₂)) ∧
        |γ p - gammaA c Λ (p.1, -|p.2| ^ (2 * n))| ≤
          (1 / 2) * |p.1| ^ ((2 - α) / 2) *
            (|p.2| ^ (2 * (n : ℝ) - 1) * |p.1| ^ (-c ^ 2) + |p.1| ^ 2)⁻¹) :
    0 < C8 ∧ ∃ γ0 : ℝ × ℝ → ℝ,
      ContinuousOn γ0 (regionIIV n c Λ uIn ∪ coneC0Minus uIn) ∧
      EqOn γ0 γ (regionIIV n c Λ uIn) ∧
      ∀ u ∈ Ico uIn 0,
        Tendsto (fun V : ℝ => γ (u, V)) (𝓝[<] 0) (𝓝 (γ0 (u, 0))) ∧
        ∃ e : ℝ, |e| ≤ C8 * |u| ^ (2 - alphaC c) ∧
          γ0 (u, 0) = 4 * (c ^ 2 + 2) * |Λ|⁻¹ * |u| ^ (-2 : ℝ) * (1 + e) := by
  obtain ⟨_, r0, γ0, h0, Ω0, q0, _, hγ0, _, _, _, hγeq, _⟩ := hRiiC0X
  refine ⟨hImproveA3Gamma.1, γ0, hγ0, hγeq, ?_⟩
  have hA8 : ∀ p ∈ regionIIV n c Λ uIn, ∃ e : ℝ,
      |e| ≤ C8 * |p.1| ^ (2 - alphaC c) ∧
      γ0 p = ((4 : ℝ) ^ (2 * c ^ 2 - 1 / 2) * |p.2| ^ (2 * (n : ℝ) - 1) *
        |p.1| ^ (-c ^ 2) + |Λ| / (4 * (c ^ 2 + 2)) * |p.1| ^ 2)⁻¹ * (1 + e) := by
    intro p hp
    rw [hγeq hp]
    exact (hImproveA3Gamma.2 p hp).2.2.1
  intro u hu
  obtain ⟨hlim, he⟩ := gammaLimit_of_A8_clauses (by omega : 1 ≤ n) hΛ hγ0 hA8 hu
  refine ⟨hlim.congr' ?_, he⟩
  have hvC : coordV n (vCurve c Λ u) < 0 :=
    SmallB151.coordV_neg (by
      unfold vCurve
      have hL : 0 < |Λ| := abs_pos.2 hΛ.ne
      have hU : 0 < |u| := abs_pos.2 hu.2.ne
      exact neg_neg_of_pos (by positivity :
        0 < (4 : ℝ) ^ zC c * |Λ| ^ (1 / c ^ 2) * |u| ^ (1 + alphaC c / c ^ 2)))
  have hev : ∀ᶠ V : ℝ in 𝓝[<] 0, coordV n (vCurve c Λ u) < V :=
    (eventually_gt_nhds hvC).filter_mono nhdsWithin_le_nhds
  filter_upwards [hev, self_mem_nhdsWithin] with V hV hV0
  exact hγeq ((SmallB151.regionIIV_iff (by omega : 1 ≤ n) c Λ uIn (u, V)).2
    ⟨hu.1, hu.2, hV.le, hV0⟩)

/-- Graph node P:main-proposition-region-ii#c0-minus-limits (main-2026-12-04.tex
L.1608–1609, RII-MAIN-GAPS §5.6): the complete RII-GLIM conclusion gives
one boundary error function, uniformly bounded with the same constant. -/
theorem c0MinusLimits_of_inputs (n : ℕ) (Λ C8 : ℝ) (c uIn : ℝ)
    (γ : ℝ × ℝ → ℝ)
    (hRiiGlim :
      0 < C8 ∧ ∃ γ0 : ℝ × ℝ → ℝ,
        ContinuousOn γ0 (regionIIV n c Λ uIn ∪ coneC0Minus uIn) ∧
        EqOn γ0 γ (regionIIV n c Λ uIn) ∧
        ∀ u ∈ Ico uIn 0,
          Tendsto (fun V : ℝ => γ (u, V)) (𝓝[<] 0) (𝓝 (γ0 (u, 0))) ∧
          ∃ e : ℝ, |e| ≤ C8 * |u| ^ (2 - alphaC c) ∧
            γ0 (u, 0) = 4 * (c ^ 2 + 2) * |Λ|⁻¹ * |u| ^ (-2 : ℝ) * (1 + e)) :
    0 < C8 ∧ ∃ γ0 : ℝ × ℝ → ℝ, ∃ e : ℝ → ℝ,
      ContinuousOn γ0 (regionIIV n c Λ uIn ∪ coneC0Minus uIn) ∧
      EqOn γ0 γ (regionIIV n c Λ uIn) ∧
      ∀ u ∈ Ico uIn 0,
        |e u| ≤ C8 * |u| ^ (2 - alphaC c) ∧
        γ0 (u, 0) = 4 * (c ^ 2 + 2) * |Λ|⁻¹ * |u| ^ (-2 : ℝ) * (1 + e u) ∧
        Tendsto (fun V : ℝ => γ (u, V)) (𝓝[<] 0)
          (𝓝 (4 * (c ^ 2 + 2) * |Λ|⁻¹ * |u| ^ (-2 : ℝ) * (1 + e u))) := by
  classical
  obtain ⟨hC, γ0, hγ0, heq, hlim⟩ := hRiiGlim
  let e : ℝ → ℝ := fun u => if hu : u ∈ Ico uIn 0 then
    Classical.choose (hlim u hu).2 else 0
  refine ⟨hC, γ0, e, hγ0, heq, ?_⟩
  intro u hu
  have he := Classical.choose_spec (hlim u hu).2
  have hev : e u = Classical.choose (hlim u hu).2 := by simp only [e, dite_eq_left hu]
  rw [hev]
  exact ⟨he.1, he.2, he.2 ▸ (hlim u hu).1⟩

/-- Helper lemma: on `regionIIV`, `partialU` of `fun q => f (Eiib299.chartW n q)`
agrees with `partialU` of `f` on `regionII` whenever `f` is differentiable on `regionII`. -/
private lemma partialU_chartW_regionII {n : ℕ} (hn : 4 ≤ n) {c Λ uIn : ℝ}
    (hc : c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n)) (hΛ : Λ < 0)
    {f : ℝ × ℝ → ℝ} (hf : DifferentiableOn ℝ f (regionII c Λ uIn))
    {p : ℝ × ℝ} (hp : p ∈ regionIIV n c Λ uIn) :
    partialU (regionIIV n c Λ uIn) (fun q => f (Eiib299.chartW n q)) p =
      partialU (regionII c Λ uIn) f (Eiib299.chartW n p) := by
  have hn1 : 1 ≤ n := by omega
  have hP := (RiiOwnerB.regionIIV_calculus hn hc hΛ (uIn := uIn)).1
  have hneg : ∀ q ∈ regionIIV n c Λ uIn, q.2 < 0 := fun q hq =>
    ((SmallB151.regionIIV_iff hn1 c Λ uIn q).1 hq).2.2.2
  have hmap : MapsTo (Eiib299.chartW n) (regionIIV n c Λ uIn) (regionII c Λ uIn) := by
    rintro q ⟨z, hz, rfl⟩
    simpa only [Eiib299.chartW, SmallB151.negPow_coordV hn1 hz.2.2.2.le] using hz
  exact (RiiOwnerB.chart_partials hP hneg hmap hf hp).1

/-- Graph node RII-GLIM (RII-MAIN-GAPS §5.6, main-2026-12-04.tex L.1586–1611):
the C0-minus limit of `γ` and its uniform relative error bound with respect
to `4(c^2 + 2)|Λ|⁻¹|u|⁻²` hold for every actual source centre-data solution,
with standing curve-data constant `A > 0` preceding `U, C8 > 0`.
Instantiates `RiiOwnerB.riiC0BAndC0X_of_centerData` (RII-C0X) and
`RiiOwnerA.improveA3Gamma` (`#improve-A3-gamma`) into `riiGlim_of_inputs`. -/
theorem riiGlim (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0)
    (A : ℝ) (hA : 0 < A) :
    ∃ U > 0, ∃ C8 > 0, ∀ c : ℝ, c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n) →
      ∀ uIn ∈ Ico (-U) 0, ∀ Ω2 r φ : ℝ × ℝ → ℝ,
      let D := {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 < 0}
      IsDoubleNullSolution 2 Λ D Ω2 r φ → HasCenterData D (phiCenterLog c) Ω2 r φ →
      HasCurveCData c Λ uIn (regionI c Λ uIn) A Ω2 r φ →
      let P := regionIIV n c Λ uIn
      let R : ℝ × ℝ → ℝ := fun p => r (Eiib299.chartW n p)
      let O : ℝ × ℝ → ℝ := fun p =>
        (2 * (n : ℝ) * |p.2| ^ (2 * (n : ℝ) - 1)) * Ω2 (Eiib299.chartW n p)
      let γ : ℝ × ℝ → ℝ := fun p => O p / partialV P R p
      0 < C8 ∧ ∃ γ0 : ℝ × ℝ → ℝ,
        ContinuousOn γ0 (P ∪ coneC0Minus uIn) ∧
        EqOn γ0 γ P ∧
        ∀ u ∈ Ico uIn 0,
          Tendsto (fun V : ℝ => γ (u, V)) (𝓝[<] 0) (𝓝 (γ0 (u, 0))) ∧
          ∃ e : ℝ, |e| ≤ C8 * |u| ^ (2 - alphaC c) ∧
            γ0 (u, 0) = 4 * (c ^ 2 + 2) * |Λ|⁻¹ * |u| ^ (-2 : ℝ) * (1 + e) := by
  obtain ⟨U_X, hU_X, C₀, hC₀, HX⟩ := RiiOwnerB.riiC0BAndC0X_of_centerData n hn Λ hΛ A hA
  obtain ⟨U_A3, hU_A3, C₈, hC₈, HA3⟩ := RiiOwnerA.improveA3Gamma n hn Λ hΛ A hA
  obtain ⟨U_G, hU_G, HG⟩ := RiiOwnerB.globalBootstrap_of_centerData n hn Λ hΛ A hA
  obtain ⟨U_T, hU_T, HT⟩ := RiiOwnerA.bootstrapQII_geometric_sublevels n hn Λ hΛ
  obtain ⟨U_A, hU_A, HA⟩ := RiiOwnerA.approximate_field_contDiff n hn Λ hΛ A hA
  obtain ⟨U_C, hU_C, HC⟩ := Rii283.scalarApproxOnCurveC_curve_inputs n hn Λ hΛ A hA
  obtain ⟨U, hU, HU⟩ := RiiOwnerA.common_positive_cutoff [U_X, U_A3, U_G, U_T, U_A, U_C] (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption)
  refine ⟨U, hU, C₈, hC₈, ?_⟩
  intro c hc uIn huIn Ω2 r φ D hSol hData hCurve P R O γ
  have hu_mem : ∀ X ∈ [U_X, U_A3, U_G, U_T, U_A, U_C], uIn ∈ Ico (-X) 0 :=
    fun X hX => ⟨by linarith [huIn.1, HU X hX], huIn.2⟩
  obtain ⟨HC0B, HC0X⟩ := HX c hc uIn (hu_mem U_X (by simp)) Ω2 r φ hSol hData hCurve
  obtain ⟨hRI, _, hRII, hcurve, hhalf⟩ := HG c hc uIn (hu_mem U_G (by simp)) Ω2 r φ hSol hData hCurve
  -- Instantiate RII-C0X
  let C0 : ℝ := max C₀ 4
  have hC0 : 0 < C0 := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hRiiC0X :
      0 < C0 ∧
      ∃ r0 γ0 h0 Ω0 q0 : ℝ × ℝ → ℝ,
        let R' := regionIIV n c Λ uIn
        let S := R' ∪ coneC0Minus uIn
        EqOn r0 R R' ∧
        ContinuousOn γ0 S ∧ ContinuousOn h0 S ∧
        ContinuousOn Ω0 S ∧ ContinuousOn q0 S ∧
        EqOn γ0 γ R' ∧ EqOn h0 (partialV R' R) R' ∧
        EqOn Ω0 O R' ∧ EqOn q0 (partialU R' (partialV R' R)) R' ∧
        (∀ p ∈ coneC0Minus uIn, 0 < γ0 p ∧ 0 < h0 p ∧ 0 < Ω0 p) ∧
        (∀ p ∈ S,
          (C0⁻¹ * |p.1| ≤ r0 p ∧ r0 p ≤ C0 * |p.1|) ∧
          (C0⁻¹ * (|p.1| ^ 2 + |p.2| ^ (2 * (n : ℝ) - 1) * |p.1| ^ (-c ^ 2))⁻¹ ≤ γ0 p ∧
            γ0 p ≤ C0 * (|p.1| ^ 2 + |p.2| ^ (2 * (n : ℝ) - 1) * |p.1| ^ (-c ^ 2))⁻¹) ∧
          (C0⁻¹ * (|p.1| ^ (c ^ 2 + 2) + |p.2| ^ (2 * (n : ℝ) - 1)) ≤ h0 p ∧
            h0 p ≤ C0 * (|p.1| ^ (c ^ 2 + 2) + |p.2| ^ (2 * (n : ℝ) - 1))) ∧
          (C0⁻¹ * |p.1| ^ (c ^ 2) ≤ Ω0 p ∧ Ω0 p ≤ C0 * |p.1| ^ (c ^ 2))) := by
    obtain ⟨R_X, G₀, V₀, W₀, M₀, hR_X, eR_X, hR_Xb, hG₀, eG₀, hG₀pos,
      hV₀, eV₀, hV₀pos, hW₀, eW₀, hW₀pos, hM₀, eM₀, hXbounds⟩ := HC0X
    have hC0i_4 : C0⁻¹ ≤ 1 / 4 := by
      simpa only [one_div] using inv_anti₀ (by norm_num : (0 : ℝ) < 4) (le_max_right C₀ 4)
    have hC0i_C₀ : C0⁻¹ ≤ C₀⁻¹ := inv_anti₀ hC₀ (le_max_left C₀ 4)
    have hC₀_C0 : C₀ ≤ C0 := le_max_left C₀ 4
    have h1_C0 : (1 : ℝ) ≤ C0 := (by norm_num : (1 : ℝ) ≤ 4).trans (le_max_right C₀ 4)
    have hn1 : 1 ≤ n := by omega
    have hO_pos : ∀ p ∈ P, 0 < O p := by
      intro p hp
      have hp_iff := (SmallB151.regionIIV_iff hn1 c Λ uIn p).1 hp
      have hx : 0 < |p.1| := abs_pos.mpr hp_iff.2.1.ne
      exact lt_of_lt_of_le (by positivity) (HC0B.1 p hp).2.2.2.1.1
    refine ⟨hC0, R_X, G₀, V₀, (fun p => W₀ p ^ 2), M₀, eR_X, hG₀, hV₀, hW₀.pow 2, hM₀,
      eG₀, eV₀, ?_, eM₀, ?_, ?_⟩
    · intro p hp
      dsimp only
      rw [eW₀ hp]
      exact Real.sq_sqrt (hO_pos p hp).le
    · intro p hp
      exact ⟨hG₀pos p (Or.inr hp), hV₀pos p (Or.inr hp), sq_pos_of_pos (hW₀pos p (Or.inr hp))⟩
    · intro p hp
      obtain ⟨hr1, hr2, _⟩ := hR_Xb p hp
      obtain ⟨⟨hg1, hg2⟩, ⟨hv1, hv2⟩, ⟨hw1, hw2⟩⟩ := hXbounds p hp
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
      · exact (mul_le_mul_of_nonneg_right hC0i_4 (abs_nonneg p.1)).trans (by linarith only [hr1])
      · exact hr2.trans (by nlinarith only [h1_C0, abs_nonneg p.1])
      · exact (mul_le_mul_of_nonneg_right hC0i_C₀ (by positivity)).trans hg1
      · exact hg2.trans (mul_le_mul_of_nonneg_right hC₀_C0 (by positivity))
      · exact (mul_le_mul_of_nonneg_right hC0i_C₀ (by positivity)).trans hv1
      · exact hv2.trans (mul_le_mul_of_nonneg_right hC₀_C0 (by positivity))
      · exact (mul_le_mul_of_nonneg_right hC0i_C₀ (by positivity)).trans hw1
      · exact hw2.trans (mul_le_mul_of_nonneg_right hC₀_C0 (by positivity))
  -- Chart geometry and transported A3 conclusion
  have hn1 : 1 ≤ n := by omega
  have hcB := Phia285.canonicalParameter_bounds hn hc
  have hcne : c ≠ 0 := hcB.2.2
  have hc0 : 0 < c ^ 2 := sq_pos_of_ne_zero hcne
  have hP_calc := RiiOwnerB.regionIIV_calculus hn hc hΛ (uIn := uIn)
  have hneg : ∀ q ∈ P, q.2 < 0 := fun q hq =>
    ((SmallB151.regionIIV_iff hn1 c Λ uIn q).1 hq).2.2.2
  have hQR : MapsTo (Eiib299.chartW n) P (regionII c Λ uIn) := by
    rintro q ⟨z, hz, rfl⟩
    simpa only [Eiib299.chartW, SmallB151.negPow_coordV hn1 hz.2.2.2.le] using hz
  have hR_uDiff : UniqueDiffOn ℝ (regionII c Λ uIn) := Phias301.regionII_uniqueDiffOn hcne hΛ
  have hRID : regionI c Λ uIn ⊆ D := fun q hq =>
    ⟨hq.1, hq.2.2.1, hq.2.2.2.trans_lt (xi_vCurve_neg_of_neg hcne hΛ hq.2.1)⟩
  have hRD : regionII c Λ uIn ⊆ D := fun q hq =>
    ⟨hq.1, (hcurve q.1 ⟨hq.1, hq.2.1⟩).le.trans hq.2.2.1, hq.2.2.2⟩
  have hmapD : MapsTo (Eiib299.chartW n) P D := fun q hq => hRD (hQR hq)
  have hrv_P_pos : ∀ w ∈ P, 0 < partialV P R w := by
    intro w hw
    have hw_iff := (SmallB151.regionIIV_iff hn1 c Λ uIn w).1 hw
    have hx : 0 < |w.1| := abs_pos.mpr hw_iff.2.1.ne
    exact lt_of_lt_of_le (by positivity) (HC0B.1 w hw).2.2.1.1
  have hJ_cast : ((2 * n - 1 : ℕ) : ℝ) = 2 * (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ 2 * n)]; push_cast; rfl
  have hγ_chart : ∀ w ∈ P, γ w = Ω2 (Eiib299.chartW n w) / partialV D r (Eiib299.chartW n w) ∧
      0 < partialV D r (Eiib299.chartW n w) := by
    intro w hw
    have hder := (RiiOwnerB.chart_partials hP_calc.1 hneg hmapD
      (hSol.2.2.2.1.differentiableOn (by norm_num)) hw).2
    rw [← Real.rpow_natCast, hJ_cast] at hder
    have hJpos : 0 < 2 * (n : ℝ) * |w.2| ^ (2 * (n : ℝ) - 1) := by
      have hN : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
      have hW : 0 < |w.2| := abs_pos.mpr (hneg w hw).ne
      positivity
    have hdrv_pos : 0 < partialV D r (Eiib299.chartW n w) := by
      have hv := hrv_P_pos w hw
      rw [hder] at hv
      exact (pos_iff_pos_of_mul_pos hv).1 hJpos
    refine ⟨?_, hdrv_pos⟩
    dsimp only [γ, O]
    rw [hder]
    exact mul_div_mul_left _ _ hJpos.ne'
  have hdrv_RII_pos : ∀ z ∈ regionII c Λ uIn, 0 < partialV D r z := by
    intro z hz
    have hwP : (z.1, coordV n z.2) ∈ P := ⟨z, hz, rfl⟩
    have hcw : Eiib299.chartW n (z.1, coordV n z.2) = z := by
      ext
      · rfl
      · exact SmallB151.negPow_coordV hn1 hz.2.2.2.le
    simpa only [hcw] using (hγ_chart _ hwP).2
  let γ_D : ℝ × ℝ → ℝ := fun z => Ω2 z / partialV D r z
  let γC_D : ℝ → ℝ := fun u => γ_D (u, vCurve c Λ u)
  let ξ_D : ℝ × ℝ → ℝ := fun z => γ_D z / γC_D z.1
  have hC_in_RII : ∀ u ∈ Ico uIn 0, (u, vCurve c Λ u) ∈ regionII c Λ uIn := fun u hu =>
    ⟨hu.1, hu.2, le_rfl, xi_vCurve_neg_of_neg hcne hΛ hu.2⟩
  have hC_in_P : ∀ u ∈ Ico uIn 0, (u, coordV n (vCurve c Λ u)) ∈ P := fun u hu =>
    ⟨(u, vCurve c Λ u), hC_in_RII u hu, rfl⟩
  have hγC_eq : ∀ u ∈ Ico uIn 0, γ (u, coordV n (vCurve c Λ u)) = γC_D u := by
    intro u hu
    have hcw : Eiib299.chartW n (u, coordV n (vCurve c Λ u)) = (u, vCurve c Λ u) := by
      ext
      · rfl
      · exact SmallB151.negPow_coordV hn1 (SmallB151.vCurve_nonpos c Λ u)
    simpa only [hcw] using (hγ_chart _ (hC_in_P u hu)).1
  have hξ_eq : ∀ w ∈ P, γ w / γ (w.1, coordV n (vCurve c Λ w.1)) = ξ_D (Eiib299.chartW n w) := by
    intro w hw
    have hw_iff := (SmallB151.regionIIV_iff hn1 c Λ uIn w).1 hw
    dsimp only [ξ_D, γC_D, γ_D]
    rw [(hγ_chart w hw).1, hγC_eq w.1 ⟨hw_iff.1, hw_iff.2.1⟩]
    rfl
  have hlog_RII : ContDiffOn ℝ 1 (fun z => Real.log (ξ_D z)) (regionII c Λ uIn) := by
    have hrv2 : ContDiffOn ℝ 2 (partialV D r) D :=
      DoubleNull.contDiffOn_partialV (n := 2) hSol.2.2.2.1 hSol.2.1
    have hγD_pos : ∀ z ∈ regionII c Λ uIn, 0 < γ_D z := fun z hz =>
      div_pos (hSol.2.2.2.2.2.1 z (hRD hz)) (hdrv_RII_pos z hz)
    have hγC_pos : ∀ z ∈ regionII c Λ uIn, 0 < γC_D z.1 := fun z hz =>
      hγD_pos _ (hC_in_RII z.1 ⟨hz.1, hz.2.1⟩)
    have hξ_pos : ∀ z ∈ regionII c Λ uIn, 0 < ξ_D z := fun z hz =>
      div_pos (hγD_pos z hz) (hγC_pos z hz)
    have hγD_cd : ContDiffOn ℝ 1 γ_D (regionII c Λ uIn) :=
      ((hSol.2.2.1.of_le (by norm_num)).mono hRD).div ((hrv2.of_le (by norm_num)).mono hRD)
        (fun z hz => (hdrv_RII_pos z hz).ne')
    have hvc_cd : ContDiffOn ℝ 1 (vCurve c Λ) (Ico uIn 0) :=
      (vCurve_contDiffOn hcne).mono (fun u hu => hu.2)
    have hmap_C : ContDiffOn ℝ 1 (fun z : ℝ × ℝ => (z.1, vCurve c Λ z.1)) (regionII c Λ uIn) :=
      contDiffOn_fst.prodMk (hvc_cd.comp contDiffOn_fst (fun z hz => ⟨hz.1, hz.2.1⟩))
    have hγC_cd : ContDiffOn ℝ 1 (fun z => γC_D z.1) (regionII c Λ uIn) :=
      hγD_cd.comp hmap_C (fun z hz => hC_in_RII z.1 ⟨hz.1, hz.2.1⟩)
    exact (hγD_cd.div hγC_cd (fun z hz => (hγC_pos z hz).ne')).log
      (fun z hz => (hξ_pos z hz).ne')
  -- Energy preparation for improveA3Gamma
  let RI := regionI c Λ uIn
  let θC : ℝ → ℝ := fun v => Real.sqrt (r (uCurve c Λ v, v)) *
    partialV RI φ (uCurve c Λ v, v) / partialV RI r (uCurve c Λ v, v)
  let φC : ℝ → ℝ := fun u => φ (u, vCurve c Λ u)
  let φa := phiA c Λ θC φC
  have hφa : ContDiffOn ℝ 2 φa (regionII c Λ uIn) :=
    HA c hc uIn (hu_mem U_A (by simp)) Ω2 r φ hRI hCurve
  have hψ : ContDiffOn ℝ 2 (fun q => φ (Eiib299.chartW n q) - φa (Eiib299.chartW n q)) P :=
    (RiiOwnerA.mixed_pullback_sub hP_calc.1 hSol.2.1 hR_uDiff hneg hmapD hQR
      hSol.2.2.2.2.1 hφa).1
  have hδ := Riia291.choiceDelta_parameters hn hc
  have hImproveA3Gamma :
      0 < C₈ ∧
      let R' := regionIIV n c Λ uIn
      let α := alphaC c
      let γC : ℝ → ℝ := fun u => γ (u, coordV n (vCurve c Λ u))
      let ξ : ℝ × ℝ → ℝ := fun p => γ p / γC p.1
      let I : ℝ × ℝ → ℝ := fun p => (ξ p - 1) * |p.1| ^ (1 - α) -
        (c ^ 2 + α) / |p.1| - partialU R' (fun q => Real.log (ξ q)) p
      let J : ℝ × ℝ → ℝ := fun p => ∫ t in uCurve c Λ (-|p.2| ^ (2 * n))..p.1, -I (t, p.2)
      ∀ p ∈ R',
        (∃ eC : ℝ, |eC| ≤ C₈ * |p.1| ^ (2 - α) ∧
          (1 + eC) / γ p = (ξ p * (4 / |Λ| * |p.1| ^ (-α)))⁻¹) ∧
        (ξ p * (4 / |Λ| * |p.1| ^ (-α)))⁻¹ =
          (4 : ℝ) ^ (2 * c ^ 2 - 1 / 2) *
            (|p.2| ^ (2 * (n : ℝ) - 1) / |p.1| ^ (c ^ 2)) *
            Real.exp ((|uCurve c Λ (-|p.2| ^ (2 * n))| ^ (2 - α) -
              |p.1| ^ (2 - α)) / (2 - α) - J p) -
          |Λ| / 4 * ∫ t in uCurve c Λ (-|p.2| ^ (2 * n))..p.1,
            (|t| ^ (c ^ 2 + 1) / |p.1| ^ (c ^ 2)) *
              Real.exp ((|t| ^ (2 - α) - |p.1| ^ (2 - α)) / (2 - α) + J (t, p.2) - J p) ∧
        (∃ e₁ : ℝ, |e₁| ≤ C₈ * |p.1| ^ (2 - α) ∧
          γ p = ((4 : ℝ) ^ (2 * c ^ 2 - 1 / 2) * |p.2| ^ (2 * (n : ℝ) - 1) *
            |p.1| ^ (-c ^ 2) + |Λ| / (4 * (c ^ 2 + 2)) * |p.1| ^ 2)⁻¹ * (1 + e₁)) ∧
        (∃ e₂ : ℝ, |e₂| ≤ C₈ * |p.1| ^ (2 - α) ∧
          γ p = gammaA c Λ (p.1, -|p.2| ^ (2 * n)) * (1 + e₂)) ∧
        |γ p - gammaA c Λ (p.1, -|p.2| ^ (2 * n))| ≤
          (1 / 2) * |p.1| ^ ((2 - α) / 2) *
            (|p.2| ^ (2 * (n : ℝ) - 1) * |p.1| ^ (-c ^ 2) + |p.1| ^ 2)⁻¹ := by
    refine ⟨hC₈, ?_⟩
    intro R' α γC ξ I J p hp
    let q : ℝ × ℝ := Eiib299.chartW n p
    have hq : q ∈ regionII c Λ uIn := hQR hp
    let E := regionIIBootXi c Λ uIn q.1 q.2
    let D' := RI ∪ E
    have hLD : D' ⊆ D := union_subset hRID (fun z hz => hRD hz.1)
    have hL : UniqueDiffOn ℝ D' :=
      RiiOwnerA.riiBc_source_union_uniqueDiff hcne hΛ hq hRI.2.1 hcurve
    have hSolL : IsDoubleNullSolution 2 Λ D' Ω2 r φ :=
      Model2.isDoubleNullSolution_mono hSol hLD hL
    have hvEq : ∀ z ∈ D', partialV D' r z = partialV D r z := fun z hz =>
      Model2.partialV_subset hLD hL hz (hSol.2.2.2.1.differentiableOn (by norm_num) z (hLD hz))
    have hgeo := fun z (hz : z ∈ E) => HT c hc uIn (hu_mem U_T (by simp))
      D P Ω2 r φ φa z hz.1 ((hhalf z hz.1 2).trans (by norm_num)) ((hhalf z hz.1 3).trans (by norm_num))
    have hBoot : ∀ z ∈ E,
        |Ω2 z / partialV D' r z - gammaA c Λ z| ≤
          |z.1| ^ ((2 - alphaC c) / 2) * (|z.2| ^ (c ^ 2) * |z.1| ^ (-c ^ 2) + |z.1| ^ 2)⁻¹ ∧
        |partialV D' r z - dvRA c Λ z| ≤
          |z.1| ^ ((2 - alphaC c) / 2) * (1 + |z.1| ^ (c ^ 2 + 2) * |z.2| ^ (-c ^ 2)) := by
      intro z hz
      simpa only [hvEq z (Or.inr hz)] using (hgeo z hz).2.2
    have hEnergy := RiiOwnerA.bootstrapQII_energy_sublevels hn hc hΛ hq hP_calc.1 hψ
      (fun z hz => ⟨z, hz.1, rfl⟩)
      (fun z hz => ⟨(hhalf z hz.1 0).trans (by norm_num), (hhalf z hz.1 1).trans (by norm_num)⟩)
    have hq_self : q ∈ E := ⟨hq, le_rfl,
      (xi_vCurve_le_iff_le_uCurve hcne hΛ hq.2.1 hq.2.2.2).1 hq.2.2.1, le_rfl⟩
    obtain ⟨hc1, hc2, hc3, hc4, hc5⟩ := HA3 c hc uIn (hu_mem U_A3 (by simp))
      Ω2 r φ q.1 q.2 hq hSolL hCurve hBoot (Riia291.delta1 n) (Riia291.delta2 n)
      hδ.2.1 hδ.2.2.1 hEnergy q hq_self
    -- Identify D'-fields with D-fields and chart fields
    let γ' := Model2.renormLapse D' Ω2 r
    let γC' : ℝ → ℝ := fun u => γ' (u, vCurve c Λ u)
    let ξ' : ℝ × ℝ → ℝ := fun z => γ' z / γC' z.1
    let I' : ℝ × ℝ → ℝ := fun z =>
      (ξ' z - 1) * |z.1| ^ (1 - α) - (c ^ 2 + α) / |z.1| -
        partialU D' (fun w => Real.log (ξ' w)) z
    let J' : ℝ × ℝ → ℝ := fun z => ∫ t in uCurve c Λ z.2..z.1, -I' (t, z.2)
    have hγ'_eq : ∀ z ∈ D', γ' z = γ_D z := by
      intro z hz
      dsimp only [γ', Model2.renormLapse, γ_D]
      rw [hvEq z hz]
    have hC_in_D' : ∀ u ∈ Ico uIn 0, (u, vCurve c Λ u) ∈ D' := fun u hu =>
      Or.inl ⟨hu.1, hu.2, (hcurve u hu).le, le_rfl⟩
    have hξ'_eq : ∀ z ∈ D', ξ' z = ξ_D z := by
      intro z hz
      have hz_u : z.1 ∈ Ico uIn 0 := by
        rcases hz with hz | hz
        · exact ⟨hz.1, hz.2.1⟩
        · exact ⟨hz.1.1, hz.1.2.1⟩
      dsimp only [ξ', γC', ξ_D, γC_D]
      rw [hγ'_eq z hz, hγ'_eq (z.1, vCurve c Λ z.1) (hC_in_D' z.1 hz_u)]
    have hγp : γ p = γ' q := (hγ_chart p hp).1.trans (hγ'_eq q (Or.inr hq_self)).symm
    have hξp : ξ p = ξ' q := by
      dsimp only [ξ, γC]
      rw [hξ_eq p hp, hξ'_eq q (Or.inr hq_self)]
    have hpow_wt : |q.2| ^ (c ^ 2) = |p.2| ^ (2 * (n : ℝ) - 1) :=
      (RiiOwnerB.canonical_chart_weight hn1 hc (hneg p hp)).1
    have hcg : RiiX2.curveGamma |Λ| α q.1 = 4 / |Λ| * |p.1| ^ (-α) := rfl
    have hq_le : q.1 ≤ uCurve c Λ q.2 :=
      (xi_vCurve_le_iff_le_uCurve hcne hΛ hq.2.1 hq.2.2.2).1 hq.2.2.1
    have hJ_eq : ∀ t ∈ Icc q.1 (uCurve c Λ q.2), J (t, p.2) = J' (t, q.2) := by
      intro t ht
      rcases eq_or_lt_of_le hq_le with hdeg | hlt
      · have ht_eq : t = q.1 := le_antisymm (ht.2.trans hdeg.symm.le) ht.1
        subst ht_eq
        dsimp only [J, J']
        change ∫ s in uCurve c Λ q.2..q.1, -I (s, p.2) = ∫ s in uCurve c Λ q.2..q.1, -I' (s, q.2)
        rw [← hdeg, intervalIntegral.integral_same, intervalIntegral.integral_same]
      · have hE_calc := Riixi300.regionIIBootXi_calculus hcne hΛ hq hlt
        let U_open : Set (ℝ × ℝ) := {z : ℝ × ℝ | z.1 < 0 ∧ vCurve c Λ z.1 < z.2}
        have hvc_cont : Continuous (vCurve c Λ) := by
          unfold vCurve
          have hpos_exp : 0 ≤ 1 + alphaC c / c ^ 2 := by unfold alphaC; positivity
          exact ((continuous_abs.rpow_const (fun _ => Or.inr hpos_exp)).const_mul _).neg
        have hU_open : IsOpen U_open :=
          (isOpen_Iio.preimage continuous_fst).inter (isOpen_lt (hvc_cont.comp continuous_fst) continuous_snd)
        have hU_disj : Disjoint U_open RI := by
          rw [Set.disjoint_left]
          intro z hzU hzRI
          exact hzU.2.not_ge hzRI.2.2.2
        have hDU_eq : D' ∩ U_open = E ∩ U_open := by
          ext z
          constructor
          · rintro ⟨hzD, hzU⟩
            rcases hzD with hzRI | hzE
            · exact False.elim (hU_disj.notMem_of_mem_left hzU hzRI)
            · exact ⟨hzE, hzU⟩
          · rintro ⟨hzE, hzU⟩
            exact ⟨Or.inr hzE, hzU⟩
        have hI_eq : ∀ s ∈ Ico q.1 (uCurve c Λ q.2), I (s, p.2) = I' (s, q.2) := by
          intro s hs
          have hsE : (s, q.2) ∈ E :=
            A3g306.mem_regionIIBootXi_slice hcne hΛ hq hq_self ⟨hs.1, hs.2.le⟩
          have hsP : (s, p.2) ∈ P :=
            (RiiOwnerB.regionIIV_horizontal hn hc hΛ hp).2 s ⟨hs.1, hs.2.le⟩
          have hs_neg : s < 0 := hs.2.trans (xi_uCurve_neg_of_neg hcne hΛ hq.2.2.2)
          have hvc_lt : vCurve c Λ s < q.2 := by
            have huC_neg : uCurve c Λ q.2 < 0 := xi_uCurve_neg_of_neg hcne hΛ hq.2.2.2
            have habs : |uCurve c Λ q.2| < |s| := by
              rw [abs_of_neg huC_neg, abs_of_neg hs_neg]
              linarith [hs.2]
            have hexp : 0 < 1 + alphaC c / c ^ 2 := by unfold alphaC; positivity
            have hpow_lt : |uCurve c Λ q.2| ^ (1 + alphaC c / c ^ 2) < |s| ^ (1 + alphaC c / c ^ 2) :=
              Real.rpow_lt_rpow (abs_nonneg _) habs hexp
            have hv_lt : vCurve c Λ s < vCurve c Λ (uCurve c Λ q.2) := by
              unfold vCurve
              have hcK : 0 < (4 : ℝ) ^ zC c * |Λ| ^ (1 / c ^ 2) := by
                have hL : 0 < |Λ| := abs_pos.mpr hΛ.ne
                positivity
              nlinarith [mul_lt_mul_of_pos_left hpow_lt hcK]
            rwa [SmallB151.vCurve_uCurve hc0.ne' hΛ.ne hq.2.2.2.le] at hv_lt
          have hsU : (s, q.2) ∈ U_open := ⟨hs_neg, hvc_lt⟩
          have hDU_deriv : partialU D' (fun w => Real.log (ξ' w)) (s, q.2) =
              partialU E (fun w => Real.log (ξ' w)) (s, q.2) := by
            dsimp only [partialU]
            rw [← fderivWithin_inter (hU_open.mem_nhds hsU), hDU_eq,
              fderivWithin_inter (hU_open.mem_nhds hsU)]
          have hE_deriv : partialU E (fun w => Real.log (ξ' w)) (s, q.2) =
              partialU E (fun w => Real.log (ξ_D w)) (s, q.2) :=
            partialU_congr (fun w hw => congrArg Real.log (hξ'_eq w (Or.inr hw))) hsE
          have hERII_deriv : partialU E (fun w => Real.log (ξ_D w)) (s, q.2) =
              partialU (regionII c Λ uIn) (fun w => Real.log (ξ_D w)) (s, q.2) :=
            Model2.partialU_subset (fun _ hw => hw.1) hE_calc.1 hsE
              (hlog_RII.differentiableOn (by norm_num) _ hsE.1)
          have hP_deriv : partialU P (fun w => Real.log (ξ w)) (s, p.2) =
              partialU P (fun w => Real.log (ξ_D (Eiib299.chartW n w))) (s, p.2) :=
            partialU_congr (fun w hw => congrArg Real.log (hξ_eq w hw)) hsP
          have hP_RII_deriv : partialU P (fun w => Real.log (ξ_D (Eiib299.chartW n w))) (s, p.2) =
              partialU (regionII c Λ uIn) (fun w => Real.log (ξ_D w)) (s, q.2) := by
            simpa only [q, Eiib299.chartW] using
              partialU_chartW_regionII hn hc hΛ (hlog_RII.differentiableOn (by norm_num)) hsP
          dsimp only [I, I']
          change (ξ (s, p.2) - 1) * |s| ^ (1 - α) - (c ^ 2 + α) / |s| -
              partialU P (fun w => Real.log (ξ w)) (s, p.2) =
            (ξ' (s, q.2) - 1) * |s| ^ (1 - α) - (c ^ 2 + α) / |s| -
              partialU D' (fun w => Real.log (ξ' w)) (s, q.2)
          rw [hDU_deriv, hE_deriv, hERII_deriv, hP_deriv, hP_RII_deriv]
          have hξs : ξ (s, p.2) = ξ' (s, q.2) := by
            dsimp only [ξ, γC]
            rw [hξ_eq (s, p.2) hsP, hξ'_eq (s, q.2) (Or.inr hsE)]
            rfl
          rw [hξs]
        have hne_ae : ∀ᵐ s : ℝ ∂volume, s ≠ uCurve c Λ q.2 := by rw [ae_iff]; simp
        have hae : ∀ᵐ s : ℝ ∂volume, s ∈ uIoc (uCurve c Λ q.2) t →
            -I (s, p.2) = -I' (s, q.2) := by
          filter_upwards [hne_ae] with s hs_ne hs_mem
          rw [uIoc_of_ge ht.2] at hs_mem
          exact congrArg Neg.neg (hI_eq s ⟨ht.1.trans hs_mem.1.le, lt_of_le_of_ne hs_mem.2 hs_ne⟩)
        dsimp only [J, J']
        change ∫ s in uCurve c Λ q.2..t, -I (s, p.2) = ∫ s in uCurve c Λ q.2..t, -I' (s, q.2)
        exact intervalIntegral.integral_congr_ae hae
    have hJp : J p = J' q := by
      have h := hJ_eq q.1 ⟨le_rfl, hq_le⟩
      change J (p.1, p.2) = J' (q.1, q.2) at h
      simpa only [Prod.mk.eta] using h
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [hγp, hξp, ← hcg]
      exact hc1
    · have hne_ae : ∀ᵐ t : ℝ ∂volume, t ≠ uCurve c Λ q.2 := by rw [ae_iff]; simp
      have hout : (∫ t in uCurve c Λ (-|p.2| ^ (2 * n))..p.1,
          (|t| ^ (c ^ 2 + 1) / |p.1| ^ (c ^ 2)) *
            Real.exp ((|t| ^ (2 - α) - |p.1| ^ (2 - α)) / (2 - α) + J (t, p.2) - J p)) =
          ∫ t in uCurve c Λ q.2..q.1,
            (|t| ^ (c ^ 2 + 1) / |q.1| ^ (c ^ 2)) *
              Real.exp ((|t| ^ (2 - α) - |q.1| ^ (2 - α)) / (2 - α) + J' (t, q.2) - J' q) := by
        apply intervalIntegral.integral_congr_ae
        filter_upwards [hne_ae] with t ht_ne ht_mem
        change t ∈ uIoc (uCurve c Λ q.2) q.1 at ht_mem
        rw [uIoc_of_ge hq_le] at ht_mem
        have hJt := hJ_eq t ⟨ht_mem.1.le, ht_mem.2⟩
        rw [hJt, hJp]
        rfl
      rw [hξp, ← hcg, ← hpow_wt, hout, hJp]
      exact hc2
    · rw [hγp, ← hpow_wt]
      exact hc3
    · rw [hγp]
      exact hc4
    · rw [hγp, ← hpow_wt]
      exact hc5
  exact riiGlim_of_inputs n hn Λ C0 C₈ hΛ c uIn R γ O hRiiC0X hImproveA3Gamma

/-- Graph node P:main-proposition-region-ii#c0-minus-limits
(main-2026-12-04.tex L.1608–1609, RII-MAIN-GAPS §5.6):
from the actual source centre-data solution, `γ` extends continuously to `C₀⁻`
and satisfies `γ(u, 0) = lim_{V → 0⁻} γ(u, V) = 4(c^2 + 2)|Λ|⁻¹|u|⁻²(1 + e(u))`
with a single uniformly bounded error function `|e(u)| ≤ C8 |u|^{2 - α}`.
Instantiates `riiGlim` into `c0MinusLimits_of_inputs`. -/
theorem c0MinusLimits (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0)
    (A : ℝ) (hA : 0 < A) :
    ∃ U > 0, ∃ C8 > 0, ∀ c : ℝ, c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n) →
      ∀ uIn ∈ Ico (-U) 0, ∀ Ω2 r φ : ℝ × ℝ → ℝ,
      let D := {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 < 0}
      IsDoubleNullSolution 2 Λ D Ω2 r φ → HasCenterData D (phiCenterLog c) Ω2 r φ →
      HasCurveCData c Λ uIn (regionI c Λ uIn) A Ω2 r φ →
      let P := regionIIV n c Λ uIn
      let R : ℝ × ℝ → ℝ := fun p => r (Eiib299.chartW n p)
      let O : ℝ × ℝ → ℝ := fun p =>
        (2 * (n : ℝ) * |p.2| ^ (2 * (n : ℝ) - 1)) * Ω2 (Eiib299.chartW n p)
      let γ : ℝ × ℝ → ℝ := fun p => O p / partialV P R p
      0 < C8 ∧ ∃ γ0 : ℝ × ℝ → ℝ, ∃ e : ℝ → ℝ,
        ContinuousOn γ0 (P ∪ coneC0Minus uIn) ∧
        EqOn γ0 γ P ∧
        ∀ u ∈ Ico uIn 0,
          |e u| ≤ C8 * |u| ^ (2 - alphaC c) ∧
          γ0 (u, 0) = 4 * (c ^ 2 + 2) * |Λ|⁻¹ * |u| ^ (-2 : ℝ) * (1 + e u) ∧
          Tendsto (fun V : ℝ => γ (u, V)) (𝓝[<] 0)
            (𝓝 (4 * (c ^ 2 + 2) * |Λ|⁻¹ * |u| ^ (-2 : ℝ) * (1 + e u))) := by
  obtain ⟨U, hU, C8, hC8, H⟩ := riiGlim n hn Λ hΛ A hA
  refine ⟨U, hU, C8, hC8, ?_⟩
  intro c hc uIn huIn Ω2 r φ D hSol hData hCurve P R O γ
  exact c0MinusLimits_of_inputs n Λ C8 c uIn γ
    (H c hc uIn huIn Ω2 r φ hSol hData hCurve)

end CriticalCollapse.Glim313
