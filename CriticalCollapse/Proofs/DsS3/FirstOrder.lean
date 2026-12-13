module

public import CriticalCollapse.Proofs.SideS3.WeightedTriangle
public import CriticalCollapse.Proofs.ZClass.Basic

/-! # C3X-DS: operator carriers and the sup and centre clauses
Source: L.235–268.
The Boolean choices enumerate exactly S/D and the two coordinate partials.
-/

@[expose] public section
namespace CriticalCollapse.DsS3
open Real Set MeasureTheory intervalIntegral Filter Topology
  CriticalCollapse.Abel CriticalCollapse.SideS CriticalCollapse.SideS2
  CriticalCollapse.SideS3 CriticalCollapse.D1K0

/--: the choice of sideways operator, `true` for S and `false` for D. -/
noncomputable def sideOperator (isS : Bool) (G : ℝ × ℝ → ℝ) : ℝ × ℝ → ℝ :=
  if isS then sideS G else sideD G

/--: the choice of first partial, `true` for ρ and `false` for t,
using the frozen within-domain differential. -/
noncomputable def firstPartial (D : Set (ℝ × ℝ)) (radial : Bool)
    (f : ℝ × ℝ → ℝ) : ℝ × ℝ → ℝ :=
  if radial then partialU D f else partialV D f

/-- Graph node C3X-DS (L.242, L.244): each of the four first partials has
sup bound `(2/3)δ‖G‖₀` and vanishes on Γ, under continuity alone. -/
theorem c3xDS_sup_and_center {t₀ δ : ℝ} (hδ : 0 < δ)
    (isS radial : Bool) {G : ℝ × ℝ → ℝ}
    (hG : ContinuousOn G (sideTriangle t₀ δ)) :
    (∀ p ∈ sideTriangle t₀ δ,
      |firstPartial (sideTriangle t₀ δ) radial (sideOperator isS G) p| ≤
        (2/3)*δ*sideC0Norm t₀ δ G) ∧
    (∀ t : ℝ, (0,t) ∈ sideTriangle t₀ δ →
      firstPartial (sideTriangle t₀ δ) radial (sideOperator isS G) (0,t) = 0) := by
  have hb : ∀ p ∈ sideTriangle t₀ δ,
      |firstPartial (sideTriangle t₀ δ) radial (sideOperator isS G) p| ≤
        (4/3)*p.1*sideC0Norm t₀ δ G := by
    intro p hp
    have hM : 0 ≤ sideC0Norm t₀ δ G := (abs_nonneg _).trans (abs_le_sideC0Norm hG hp)
    have hs := (gtCtS3a_oneDerivative hG).2 p hp
    change |partialV (sideTriangle t₀ δ) (sideS G) p| ≤ _ ∧
      |partialU (sideTriangle t₀ δ) (sideS G) p| ≤ _ at hs
    have hd := gtCtD1_k0_firstOrderBound t₀ hδ hG
      (fun q hq => abs_le_sideC0Norm hG hq) hp
    cases isS <;> cases radial <;> simp only [sideOperator,firstPartial,Bool.false_eq_true,
      ite_false,ite_true]
    · nlinarith [mul_nonneg hp.1 hM]
    · nlinarith [mul_nonneg hp.1 hM]
    · exact hs.1
    · nlinarith [mul_nonneg hp.1 hM]
  refine ⟨fun p hp => (hb p hp).trans ?_,?_⟩
  · have hM : 0 ≤ sideC0Norm t₀ δ G := (abs_nonneg _).trans (abs_le_sideC0Norm hG hp)
    nlinarith [mul_le_mul_of_nonneg_right hp.2.1 hM]
  · intro t ht
    have hz := hb (0,t) ht
    simp only [mul_zero,zero_mul] at hz
    exact abs_nonpos_iff.mp hz

/-- Graph node C3X-DS (L.242): the literal supremum over the triangle satisfies
the source's sup bound for each of the four derivatives. -/
theorem c3xDS_supNorm {t₀ δ : ℝ} (hδ : 0 < δ)
    (isS radial : Bool) {G : ℝ × ℝ → ℝ}
    (hG : ContinuousOn G (sideTriangle t₀ δ)) :
    sideC0Norm t₀ δ (firstPartial (sideTriangle t₀ δ) radial (sideOperator isS G)) ≤
      (2/3)*δ*sideC0Norm t₀ δ G := by
  apply csSup_le
  · refine ⟨_,⟨(0,t₀),?_,rfl⟩⟩
    exact ⟨le_rfl,by linarith,by simp,by linarith⟩
  · rintro a ⟨p,hp,rfl⟩
    exact (c3xDS_sup_and_center hδ isS radial hG).1 p hp

end CriticalCollapse.DsS3
