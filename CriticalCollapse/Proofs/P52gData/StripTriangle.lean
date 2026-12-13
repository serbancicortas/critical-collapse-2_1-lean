module

public import CriticalCollapse.Proofs.Model2.BNC03
public import CriticalCollapse.Proofs.C3Gauge.Normalized
public import CriticalCollapse.Proofs.LocPos.Positivity
public import CriticalCollapse.Proofs.GtCt14.Uniqueness

@[expose] public section

namespace CriticalCollapse.P52gData

open Set CentreExt DoubleNull Gt05b

/--, K1–K4, on a nondegenerate closed triangle.
The fields are ordered `(Ω²,r,φ)`. Regularity is C² within the triangle;
neither C³ radius regularity nor positive off-centre radius is assumed. -/
structure TriangleClass (Λ a b : ℝ) (F : ℝ → ℝ)
    (Ω r φ : ℝ × ℝ → ℝ) : Prop where
  lapseRegular : ContDiffOn ℝ 2 Ω (centreTriangle a b)
  radiusRegular : ContDiffOn ℝ 2 r (centreTriangle a b)
  scalarRegular : ContDiffOn ℝ 2 φ (centreTriangle a b)
  lapsePositive : ∀ p ∈ centreTriangle a b, 0 < Ω p
  equations : ∀ p ∈ centreTriangle a b,
    2 * r p * partialU (centreTriangle a b) (partialV (centreTriangle a b) φ) p =
      -(partialU (centreTriangle a b) r p * partialV (centreTriangle a b) φ p) -
        partialV (centreTriangle a b) r p * partialU (centreTriangle a b) φ p ∧
    2 * partialU (centreTriangle a b) (partialV (centreTriangle a b) r) p =
      Λ * Ω p * r p ∧
    2 * partialU (centreTriangle a b)
        (partialV (centreTriangle a b) (fun q => Real.log (Ω q))) p =
      -2 * partialU (centreTriangle a b) φ p * partialV (centreTriangle a b) φ p + Λ * Ω p ∧
    partialU (centreTriangle a b)
        (fun q => (Ω q)⁻¹ * partialU (centreTriangle a b) r q) p =
      -((Ω p)⁻¹ * r p * partialU (centreTriangle a b) φ p ^ 2) ∧
    partialV (centreTriangle a b)
        (fun q => (Ω q)⁻¹ * partialV (centreTriangle a b) r q) p =
      -((Ω p)⁻¹ * r p * partialV (centreTriangle a b) φ p ^ 2)
  centreRadius : ∀ t ∈ Icc a b, r (t,t) = 0
  centreOutgoing : ∀ t ∈ Icc a b, partialV (centreTriangle a b) r (t,t) = 1/2
  centreLapse : ∀ t ∈ Icc a b, Ω (t,t) = 1
  centreScalar : ∀ t ∈ Icc a b, φ (t,t) = F t

/-- Graph node STRIP-UNIQ: BNC-03 upgrades
the C² radius to C³, giving exactly the frozen C² solution carrier. -/
theorem TriangleClass.toSolution {Λ a b : ℝ} {F : ℝ → ℝ}
    {Ω r φ : ℝ × ℝ → ℝ} (hab : a < b) (h : TriangleClass Λ a b F Ω r φ) :
    IsDoubleNullSolution 2 Λ (centreTriangle a b) Ω r φ := by
  exact Model2.bnc03_isDoubleNullSolution_two (uniqueDiffOn_centreTriangle hab)
    (fun _ hp => mem_closure_interior_centreTriangle hab hp)
    h.lapseRegular h.radiusRegular h.scalarRegular h.lapsePositive h.equations

/-- Graph node STRIP-UNIQ (review R-1, derivation L.76–96):
the radius lower bound is a consequence of the centre data and wave equation. -/
theorem TriangleClass.radiusLower {Λ a b : ℝ} {F : ℝ → ℝ}
    {Ω r φ : ℝ × ℝ → ℝ} (hΛ : Λ < 0) (h : TriangleClass Λ a b F Ω r φ) :
    ∀ p ∈ centreTriangle a b, (p.2-p.1)/2 ≤ r p ∧ (p.1 < p.2 → 0 < r p) := by
  intro p hp
  have hb := LocPos.locexPos h.radiusRegular hΛ.le h.lapseRegular.continuousOn
    (fun q hq => (h.lapsePositive q hq).le)
    (fun q hq => (h.equations q hq).2.1) h.centreRadius h.centreOutgoing p hp
  exact ⟨hb.2.1, hb.2.2.2.2⟩

/-- Graph node STRIP-UNIQ: the regular-centre
carrier is derived from the C² equations and normalized centre data. -/
theorem TriangleClass.regularCentre {Λ a b : ℝ} {F : ℝ → ℝ}
    {Ω r φ : ℝ × ℝ → ℝ} (hΛ : Λ < 0) (h : TriangleClass Λ a b F Ω r φ) :
    HasRegularCentreOn Λ (centreTriangle a b) centerLine Ω r := by
  refine ⟨?_, ?_, ?_⟩
  · intro p hp
    have he : p.1 = p.2 := hp.2
    have ep : p = (p.1,p.1) := Prod.ext rfl he.symm
    rw [ep]
    exact h.centreRadius p.1 ⟨hp.1.1, he ▸ hp.1.2.2⟩
  · intro p hp
    exact (h.radiusLower hΛ p hp.1).2 (lt_of_le_of_ne hp.1.2.1 hp.2)
  · intro p hp
    have he : p.1 = p.2 := hp.2
    have hz : r p = 0 := by
      have ep : p = (p.1,p.1) := Prod.ext rfl he.symm
      rw [ep]
      exact h.centreRadius p.1 ⟨hp.1.1, he ▸ hp.1.2.2⟩
    have hab : a < b := by
      exact LocPos.locexPos_triangle_nontrivial (a0 := 1/2) (by norm_num)
        (fun t ht => (h.centreOutgoing t ht).ge) hp.1
    have ht : p.1 ∈ Icc a b := ⟨hp.1.1, he ▸ hp.1.2.2⟩
    have ep : p = (p.1,p.1) := Prod.ext rfl he.symm
    have hv : partialV (centreTriangle a b) r p = 1/2 := by
      rw [ep]; exact h.centreOutgoing p.1 ht
    have hsum := Ode3.partialU_add_partialV_eq_zero_of_const_on_diagonal
      (show DifferentiableWithinAt ℝ r (centreTriangle a b) (p.1,p.1) from by
        rw [← ep]
        exact h.radiusRegular.differentiableOn (by norm_num) p hp.1)
      (fun t ht => h.centreRadius t ⟨ht.1, ht.2.2⟩)
      (by
        have hs : {t : ℝ | (t,t) ∈ centreTriangle a b} = Icc a b := by
          ext t; simp [centreTriangle]
        rw [hs]
        exact uniqueDiffOn_Icc hab p.1 ht)
      (by rw [← ep]; exact uniqueDiffOn_centreTriangle hab p hp.1)
      (by rw [← ep]; exact hp.1)
    have hu : partialU (centreTriangle a b) r p = -(1/2 : ℝ) := by
      rw [← ep] at hsum
      linarith
    have hΩ : Ω p = 1 := by rw [ep]; exact h.centreLapse p.1 ht
    norm_num [hawkingMass, hz, hu, hv, hΩ]

/-- Graph node STRIP-UNIQ: the exact C²
triangle class maps to the landed GT-CT-14 class, with the prescribed datum F. -/
theorem TriangleClass.toClassUJ {Λ a δ : ℝ} {F : ℝ → ℝ}
    {Ω r φ : ℝ × ℝ → ℝ} (hΛ : Λ < 0) (hδ : 0 < δ)
    (h : TriangleClass Λ a (a+δ) F Ω r φ) :
    (pullbackRhoT r, (fun q => Real.log (pullbackRhoT Ω q)), pullbackRhoT φ) ∈
      Loc4.classUJ Λ F a δ := by
  have hmem := (C3Gauge.loc4Gauge_classUJ hΛ hδ
    (h.toSolution (by linarith)) (h.regularCentre hΛ) h.centreOutgoing h.centreLapse).2
  rcases hmem with ⟨hr, hw, hf, hp, heφ, her, hew, hc⟩
  refine ⟨hr, hw, hf, hp, heφ, her, hew, ?_⟩
  intro q hq
  rcases hc q hq with ⟨h1,h2,h3,h4,h5,h6⟩
  refine ⟨h1,h2,h3,h4,?_,h6⟩
  rw [h5]
  exact h.centreScalar q.2 ⟨by linarith [hq.1.2.2.1, hq.1.1],
    by linarith [hq.1.2.2.2, hq.1.1]⟩

/-- Graph node STRIP-UNIQ: two C² solutions
with the same normalized centre data coincide on an arbitrary closed triangle.
No global smoothness or off-centre radius positivity is an input. -/
theorem stripUniq_triangle {Λ a b : ℝ} {F : ℝ → ℝ}
    {Ω₁ r₁ φ₁ Ω₂ r₂ φ₂ : ℝ × ℝ → ℝ} (hΛ : Λ < 0) (hab : a < b)
    (h₁ : TriangleClass Λ a b F Ω₁ r₁ φ₁)
    (h₂ : TriangleClass Λ a b F Ω₂ r₂ φ₂) :
    EqOn Ω₁ Ω₂ (centreTriangle a b) ∧ EqOn r₁ r₂ (centreTriangle a b) ∧
      EqOn φ₁ φ₂ (centreTriangle a b) := by
  have he : a+(b-a)=b := by ring
  have h₁' : TriangleClass Λ a (a+(b-a)) F Ω₁ r₁ φ₁ := by rw [he]; exact h₁
  have h₂' : TriangleClass Λ a (a+(b-a)) F Ω₂ r₂ φ₂ := by rw [he]; exact h₂
  obtain ⟨hr, hΩ, hφ⟩ := GtCt14.gtCt14_uniqueness (show 0 < b-a by linarith)
    (h₁'.toClassUJ hΛ (by linarith)) (h₂'.toClassUJ hΛ (by linarith))
  have hmap : ∀ p ∈ centreTriangle a b, rhoTMap p ∈ Loc4.deltaJ a (b-a) := by
    intro p hp
    rw [← gt05_rhoTDomain_centreTriangle]
    change rhoTInv (rhoTMap p) ∈ centreTriangle a b
    simpa only [rhoTInv_rhoTMap] using hp
  refine ⟨?_, ?_, ?_⟩
  · intro p hp
    have hl := hΩ (hmap p hp)
    simp only [pullbackRhoT_apply, rhoTInv_rhoTMap] at hl
    exact Real.log_injOn_pos (h₁.lapsePositive p hp) (h₂.lapsePositive p hp) hl
  · intro p hp
    simpa only [pullbackRhoT_apply, rhoTInv_rhoTMap] using hr (hmap p hp)
  · intro p hp
    simpa only [pullbackRhoT_apply, rhoTInv_rhoTMap] using hφ (hmap p hp)

end CriticalCollapse.P52gData
