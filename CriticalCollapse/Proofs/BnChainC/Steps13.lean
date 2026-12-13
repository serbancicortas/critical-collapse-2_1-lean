module

public import CriticalCollapse.Proofs.BnChainC.ScalarPolygon

@[expose] public section

set_option autoImplicit false

namespace CriticalCollapse.BnChainC

open Set Bnc181 CentreExt

/-- Graph node BNC-08#steps-1-3:
assemble all four claimed pure-u bounds on the actual source
polygons with one constant fixed before epsilon and the point.
The scalar Gronwall, lapse centre datum/transport and two radius
identities are all instantiated. Input rows are explicitly analytic
rows to be supplied by (D), BNCD-U1 and the near-centre export;
they are not presented as complete named predecessor conclusions. -/
theorem bnc08_steps13_on_polygon
    {Λ a δ m C A L : ℝ} {J : Set ℝ} {c X : ℝ → ℝ}
    {Ω r φ : ℝ → ℝ × ℝ → ℝ}
    (hδ : 0 < δ) (hm : 0 < m) (hC : 0 ≤ C) (hA : 0 ≤ A) (hL : 0 ≤ L)
    (hleft : ∀ ε ∈ J, a < c ε) (hright : ∀ ε ∈ J, c ε < X ε)
    (hspan : ∀ ε ∈ J, X ε-a ≤ L)
    (hs : ∀ ε ∈ J, IsDoubleNullSolution 3 Λ (bnc04Domain a (c ε) (X ε)) (Ω ε) (r ε) (φ ε))
    (hnorm : ∀ ε ∈ J, Model2.IsCenterNormalized (centreTriangle a (c ε)) (r ε))
    (hΩ : ∀ ε ∈ J, ∀ t ∈ Icc a (c ε), Ω ε (t,t)=1)
    (hrad : ∀ ε ∈ J, ∀ p ∈ bnc04Domain a (c ε) (X ε), m*(p.2-p.1) ≤ r ε p)
    (hrows : ∀ ε ∈ J, ∀ p ∈ bnc04Domain a (c ε) (X ε),
      |r ε p| ≤ C ∧ |partialU (bnc04Domain a (c ε) (X ε)) (r ε) p| ≤ C ∧
      |partialV (bnc04Domain a (c ε) (X ε)) (r ε) p| ≤ C ∧
      |partialU (bnc04Domain a (c ε) (X ε)) (φ ε) p| ≤ C ∧
      |partialV (bnc04Domain a (c ε) (X ε)) (φ ε) p| ≤ C ∧
      |partialU (bnc04Domain a (c ε) (X ε)) (fun q => Real.log (Ω ε q)) p| ≤ C ∧
      |partialU (bnc04Domain a (c ε) (X ε)) (partialV (bnc04Domain a (c ε) (X ε)) (φ ε)) p| ≤ C ∧
      |partialU (bnc04Domain a (c ε) (X ε)) (partialV (bnc04Domain a (c ε) (X ε)) (r ε)) p| ≤ C ∧
      |partialU (bnc04Domain a (c ε) (X ε)) (Ω ε) p| ≤ C)
    (hnear : ∀ ε ∈ J, ∀ p ∈ bnc04Domain a (c ε) (X ε), p.2-p.1 ≤ δ →
      |partialU (bnc04Domain a (c ε) (X ε)) (partialU (bnc04Domain a (c ε) (X ε)) (φ ε)) p| ≤ A) :
    ∃ B > 0, ∀ ε ∈ J, ∀ p ∈ bnc04Domain a (c ε) (X ε),
      |partialU (bnc04Domain a (c ε) (X ε)) (partialU (bnc04Domain a (c ε) (X ε)) (r ε)) p| ≤ B ∧
      |partialU (bnc04Domain a (c ε) (X ε)) (partialU (bnc04Domain a (c ε) (X ε))
        (partialU (bnc04Domain a (c ε) (X ε)) (r ε))) p| ≤ B ∧
      |partialU (bnc04Domain a (c ε) (X ε)) (partialU (bnc04Domain a (c ε) (X ε)) (φ ε)) p| ≤ B ∧
      |partialU (bnc04Domain a (c ε) (X ε)) (partialU (bnc04Domain a (c ε) (X ε))
        (fun q => Real.log (Ω ε q))) p| ≤ B := by
  have scalar := bnc08_second_scalar_on_polygon hδ hm hC hA hleft hright hspan hs hrad
    (fun ε hε p hp _ => by
      obtain ⟨hr,hru,hrv,hpu,hpv,hwu,hpuv,hruv,_⟩ := hrows ε hε p hp
      exact ⟨hr,hru,hrv,hpu,hpv,hwu,hpuv,hruv⟩) hnear
  let S := max A (gronwallBound A (C/(2*(m*δ))) ((C^3+C^4+4*C^2)/(2*(m*δ))) L)
  have hS : 0 ≤ S := scalar.1
  let M := max C S
  let W := C^2+|Λ|/2+(2*M^2+|Λ|/2*M)*L
  have hM : 0 ≤ M := hC.trans (le_max_left _ _)
  have hW : 0 ≤ W := by dsimp only [W]; positivity
  have lapse := bnc08_second_lapse_on_polygon hC hleft hright hspan hs hnorm hΩ scalar.2
    (fun ε hε p hp => by
      obtain ⟨_,_,_,hpu,hpv,_,hpuv,_,hΩu⟩ := hrows ε hε p hp
      exact ⟨hpv,hpu,hpuv,hΩu⟩)
  let H := max C (max S W)
  have hCH : C ≤ H := le_max_left _ _
  have hSH : S ≤ H := (le_max_left _ _).trans (le_max_right _ _)
  have hWH : W ≤ H := (le_max_right _ _).trans (le_max_right _ _)
  have hH : 0 ≤ H := hC.trans hCH
  let B := 1+H+H^2+4*H^3+H^4
  have hB : 0 < B := by dsimp only [B]; positivity
  have hHB : H ≤ B := by
    dsimp only [B]
    linarith [sq_nonneg H,pow_nonneg hH 3,pow_nonneg hH 4]
  have hR2B : H^2+H^3 ≤ B := by
    dsimp only [B]
    nlinarith [pow_nonneg hH 3,pow_nonneg hH 4]
  have hR3B : H^2+4*H^3+H^4 ≤ B := by dsimp only [B]; linarith
  refine ⟨B,hB,?_⟩
  intro ε hε p hp
  obtain ⟨hr,hru,_,hpu,_,hwu,_,_,_⟩ := hrows ε hε p hp
  have hpp : |partialU (bnc04Domain a (c ε) (X ε))
      (partialU (bnc04Domain a (c ε) (X ε)) (φ ε)) p| ≤ H :=
    (scalar.2 ε hε p hp).trans hSH
  have hww : |partialU (bnc04Domain a (c ε) (X ε))
      (partialU (bnc04Domain a (c ε) (X ε)) (fun q => Real.log (Ω ε q))) p| ≤ H :=
    (lapse ε hε p hp).trans hWH
  have radius := bnc08_radius_bounds (hs ε hε) hp hH
    (hr.trans hCH) (hru.trans hCH) (hpu.trans hCH) (hwu.trans hCH) hpp hww
  exact ⟨radius.1.trans hR2B,radius.2.trans hR3B,hpp.trans hHB,hww.trans hHB⟩

end CriticalCollapse.BnChainC
