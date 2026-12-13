module

public import CriticalCollapse.Proofs.RiiOwnerA.SourceChartInputs
public import CriticalCollapse.Proofs.RiiOwnerA.EnergyRestriction
public import CriticalCollapse.Proofs.RiiOwnerA.BulkPieces

@[expose] public section

namespace CriticalCollapse.RiiOwnerA

open Set MeasureTheory DoubleNull Riixi300

/-- Graph nodes P:main-proposition-region-ii#improve-A1-dV-energy and
#improve-A2-du-energy (arXiv v1 L.1691–1734): all seven A1 and six A2 bulk
bounds for the actual solution, actual frozen approximate scalar and actual Fa.
The common constants precede both signs, fields, corners and energy exponents.
All fixed-carrier regularity, coefficient, and flux inputs are proved internally. -/
theorem actual_energy_bulk_pieces (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0)
    (A : ℝ) (hA : 0 < A) :
    ∃ U > 0, ∃ C > 0,
      ∀ c : ℝ, c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n) → ∀ uIn ∈ Ico (-U) 0,
      ∀ Ω2 r φ : ℝ × ℝ → ℝ, ∀ uTilde vTilde : ℝ,
      (uTilde, vTilde) ∈ regionII c Λ uIn →
      let E := regionIIBootXi c Λ uIn uTilde vTilde
      let D := regionI c Λ uIn ∪ E
      IsDoubleNullSolution 2 Λ D Ω2 r φ →
      HasCurveCData c Λ uIn (regionI c Λ uIn) A Ω2 r φ →
      (∀ p ∈ E,
        |Ω2 p / partialV D r p - CriticalCollapse.gammaA c Λ p| ≤
          |p.1| ^ ((2 - alphaC c) / 2) * (|p.2| ^ (c ^ 2) * |p.1| ^ (-c ^ 2) + |p.1| ^ 2)⁻¹ ∧
        |partialV D r p - CriticalCollapse.dvRA c Λ p| ≤
          |p.1| ^ ((2 - alphaC c) / 2) * (1 + |p.1| ^ (c ^ 2 + 2) * |p.2| ^ (-c ^ 2))) →
      ∀ δ₁ δ₂ : ℝ, 2 - alphaC c < δ₁ → 0 < δ₂ →
      (∀ p ∈ E,
        let V := coordV n p.2
        let R := regionIIRect n c Λ uIn p.1 V
        let RI := regionI c Λ uIn
        let θC : ℝ → ℝ := fun v => Real.sqrt (r (uCurve c Λ v, v)) *
          partialV RI φ (uCurve c Λ v, v) / partialV RI r (uCurve c Λ v, v)
        let φC : ℝ → ℝ := fun u => φ (u, vCurve c Λ u)
        let φa := phiA c Λ θC φC
        let ψ : ℝ × ℝ → ℝ := fun q => φ (Eiib299.chartW n q) - φa (Eiib299.chartW n q)
        ((∫ W in coordV n (vCurve c Λ p.1)..V, partialV R ψ (p.1, W) ^ 2) +
          (∫ t in p.1..uCurve c Λ (-|V| ^ (2 * n)),
            ∫ W in coordV n (vCurve c Λ t)..V, |t|⁻¹ * partialV R ψ (t, W) ^ 2) ≤ |p.1| ^ δ₁) ∧
        (∀ W ∈ Icc (coordV n (vCurve c Λ p.1)) V,
          (∫ t in p.1..uCurve c Λ (-|W| ^ (2 * n)), |t| ^ (c ^ 2) * partialU R ψ (t, W) ^ 2) ≤ |p.1| ^ δ₂)) →
      ∀ p ∈ E,
      let P := regionIIRect n c Λ uIn p.1 (coordV n p.2)
      let RI := regionI c Λ uIn
      let θC : ℝ → ℝ := fun v => Real.sqrt (r (uCurve c Λ v, v)) *
        partialV RI φ (uCurve c Λ v, v) / partialV RI r (uCurve c Λ v, v)
      let φC : ℝ → ℝ := fun u => φ (u, vCurve c Λ u)
      let φa := phiA c Λ θC φC
      let R := regionII c Λ uIn
    let w := Eiib299.chartW n
    let ψ : ℝ × ℝ → ℝ := fun q => φ (w q) - φa (w q)
    let Fa : ℝ × ℝ → ℝ := fun q =>
      2 * partialU R (partialV R φa) q + (-q.1 / 2)⁻¹ * (-(1 / 2)) * partialV R φa q +
        (-q.1 / 2)⁻¹ * dvRA c Λ q * partialU R φa q
    let weight : ℝ × ℝ → ℝ := fun q => |q.2| ^ (2 * n - 1)
    let F : ℝ × ℝ → ℝ := fun q => weight q * Fa (w q)
    let eU := partialU P ψ
    let eV := partialV P ψ
    Riia291.regionIntegral n c Λ p.1 (coordV n p.2) (fun q => |q.1| ^ (c ^ 2 + 1) * |eU q * eV q|) ≤
        C * |p.1| ^ ((δ₁ + δ₂ + c ^ 2 + 5 - alphaC c) / 2) ∧
    Riia291.regionIntegral n c Λ p.1 (coordV n p.2) (fun q => |q.1|⁻¹ * |q.2| ^ (2 * (n : ℝ) - 1) * |eU q * eV q|) ≤
        C * |p.1| ^ ((δ₁ + δ₂ + c ^ 2 + 1 + alphaC c) / 2) ∧
    Riia291.regionIntegral n c Λ p.1 (coordV n p.2) (fun q => |F q * eV q|) ≤
        C * |p.1| ^ (δ₁ / 2 + 1 + (4 * (n : ℝ) - 1) / (8 * (n : ℝ) ^ 2)) ∧
    Riia291.regionIntegral n c Λ p.1 (coordV n p.2) (fun q => |q.1| ^ (c ^ 2) * eV q ^ 2) ≤
        C * |p.1| ^ (δ₁ + c ^ 2 + 1) ∧
    Riia291.regionIntegral n c Λ p.1 (coordV n p.2) (fun q => |q.1| ^ (c ^ 2 - 1 / 2) * |q.2| ^ ((n : ℝ) - 1) * |eV q|) ≤
        C * |p.1| ^ ((δ₁ + 3 * c ^ 2 + alphaC c + 1) / 2) ∧
    Riia291.regionIntegral n c Λ p.1 (coordV n p.2) (fun q => (|q.1| ^ (1 - alphaC c) * |q.2| ^ (2 * (n : ℝ) - 1) + |q.1| ^ (c ^ 2 + 3 - alphaC c)) * |eU q * eV q|) ≤
        C * |p.1| ^ ((δ₁ + δ₂ + c ^ 2 + 5 - alphaC c) / 2) ∧
    Riia291.regionIntegral n c Λ p.1 (coordV n p.2) (fun q => (|q.1| ^ (-alphaC c) * |q.2| ^ (2 * (n : ℝ) - 1) + |q.1| ^ (c ^ 2 + 2 - alphaC c)) * |eV q|) ≤
        C * |p.1| ^ ((δ₁ + 4 + 2 * c ^ 2 - alphaC c) / 2) ∧
    Riia291.regionIntegral n c Λ p.1 (coordV n p.2) (fun q => |q.1| ^ (c ^ 2 - 1) * |eU q * eV q|) ≤
        C * |p.1| ^ ((δ₁ + δ₂ + c ^ 2 + 1 - alphaC c) / 2) ∧
    Riia291.regionIntegral n c Λ p.1 (coordV n p.2) (fun q => |q.1| ^ (c ^ 2) * |F q * eU q|) ≤
        C * |p.1| ^ (δ₂ / 2 + c ^ 2 + 2 - alphaC c) ∧
    Riia291.regionIntegral n c Λ p.1 (coordV n p.2) (fun q => |q.1| ^ (2 * c ^ 2 - 1 / 2) * |q.2| ^ ((n : ℝ) - 1) * |eU q|) ≤
        C * |p.1| ^ (δ₂ / 2 + 2 * c ^ 2 + 1) ∧
    Riia291.regionIntegral n c Λ p.1 (coordV n p.2) (fun q => |q.1| ^ (2 * c ^ 2) * |eU q * eV q|) ≤
        C * |p.1| ^ ((δ₁ + δ₂ + 3 * c ^ 2 + 3 - alphaC c) / 2) ∧
    Riia291.regionIntegral n c Λ p.1 (coordV n p.2) (fun q => (|q.1| ^ (c ^ 2 + 1 - alphaC c) * |q.2| ^ (2 * (n : ℝ) - 1) + |q.1| ^ (2 * c ^ 2 + 3 - alphaC c)) * eU q ^ 2) ≤
        C * |p.1| ^ (δ₂ + 3 - alphaC c + c ^ 2) ∧
    Riia291.regionIntegral n c Λ p.1 (coordV n p.2) (fun q => (|q.1| ^ (c ^ 2 - alphaC c) * |q.2| ^ (2 * (n : ℝ) - 1) + |q.1| ^ (2 * c ^ 2 + 2 - alphaC c)) * |eU q|) ≤
        C * |p.1| ^ ((δ₂ + 3 * c ^ 2 + 5 - 2 * alphaC c) / 2) := by
  obtain ⟨UI, hUI, L, hL, HI⟩ := actual_source_chart_inputs n hn Λ hΛ A hA
  obtain ⟨UW, hUW, HW⟩ := differenceEquationPsi_bootstrap_chart n hn Λ hΛ A hA
  obtain ⟨C, hC, HC⟩ := energy_bulk_pieces_uniform n hn Λ hΛ L hL
  obtain ⟨U, hU, HU⟩ := common_positive_cutoff [1, UI, UW] (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    all_goals first | exact one_pos | assumption)
  refine ⟨U, hU, C, hC, ?_⟩
  intro c hc uIn huIn Ω2 r φ uTilde vTilde hTilde E D hSol hData hBoot δ₁ δ₂ hδ₁ hδ₂ hEnergy
  have huI : uIn ∈ Ico (-UI) 0 := ⟨by linarith [huIn.1, HU UI (by simp)], huIn.2⟩
  have huW : uIn ∈ Ico (-UW) 0 := ⟨by linarith [huIn.1, HU UW (by simp)], huIn.2⟩
  have HI' := HI c hc uIn huI Ω2 r φ uTilde vTilde hTilde hSol hData hBoot δ₁ δ₂ hδ₁ hδ₂ hEnergy
  have HW' := HW c hc uIn huW Ω2 r φ uTilde vTilde hTilde hSol hData hBoot
  intro p hp P RI θC φC φa R w ψ Fa weight F eU eV
  let V := coordV n p.2
  have hn1 : 1 ≤ n := by omega
  have hpP : (p.1, V) ∈ regionIIV n c Λ uIn := ⟨p, hp.1, rfl⟩
  have hpG := (SmallB151.regionIIV_iff hn1 c Λ uIn (p.1, V)).1 hpP
  have hx1 : |p.1| ≤ 1 := by
    rw [abs_of_neg hp.1.2.1]; linarith [hp.1.1, huIn.1, HU 1 (by simp)]
  rcases lt_or_eq_of_le hpG.2.2.1 with hnd | hdeg
  · have hgeom := SmallB151.regionIIRect_geometry hn hc hΛ hpP hnd
    obtain ⟨hF, _, _, _, _, hbounds⟩ := HI' p hp hnd
    obtain ⟨hψ, _⟩ := HW' p hp hnd
    have heU : ContinuousOn eU P := (contDiffOn_partialU (n := 1) hψ hgeom.1).continuousOn
    have heV : ContinuousOn eV P := (contDiffOn_partialV (n := 1) hψ hgeom.1).continuousOn
    have hE := hEnergy p hp
    have hflux0 : 0 ≤ ∫ W in coordV n (vCurve c Λ p.1)..V, partialV P ψ (p.1, W) ^ 2 := by
      apply intervalIntegral.integral_nonneg hnd.le
      intro W hW; positivity
    have hA1 : Riia291.regionIntegral n c Λ p.1 V (fun q => |q.1|⁻¹ * partialV P ψ q ^ 2) ≤
        |p.1| ^ δ₁ := by
      dsimp only [Riia291.regionIntegral]
      linarith [hE.1]
    have hFlux := bootstrap_energy_fixed_flux hn hc hΛ hpP hnd hψ (δ := δ₁) (by
      intro t ht
      have htP : (t, V) ∈ P := hgeom.2.2.2.1 V
        (by rw [uIcc_of_le hnd.le]; exact ⟨hnd.le, le_rfl⟩)
        t (by rw [uIcc_of_le (by linarith [ht.1, ht.2] : p.1 ≤ uCurve c Λ (-|V| ^ (2 * n)))]; exact ht)
      have hmap := Rii283.Bulk.chart_rect_mapsTo_boot hn hc hΛ hTilde hp htP
      have H := (hEnergy (Eiib299.chartW n (t, V)) hmap).1
      simpa only [Eiib299.chartW, SmallB151.coordV_negPow hn1 hpG.2.2.2.le,
      Riia291.regionIntegral] using H)
    exact HC c hc uIn p.1 V δ₁ δ₂ hpP hnd hx1 F eU eV hF heU heV
      (fun q hq => (hbounds q hq).1) hA1 hE.2 hδ₁ hFlux
  · have hz := (SmallB151.regionIIRect_degenerate hn hc hΛ hpP hdeg).2
    have hzero (f : ℝ × ℝ → ℝ) : Riia291.regionIntegral n c Λ p.1 (coordV n p.2) f = 0 := by
      unfold Riia291.regionIntegral
      rw [hz, intervalIntegral.integral_same]
    simp only [hzero]
    exact ⟨by positivity, by positivity, by positivity, by positivity, by positivity,
      by positivity, by positivity, by positivity, by positivity, by positivity,
      by positivity, by positivity, by positivity⟩

end CriticalCollapse.RiiOwnerA
