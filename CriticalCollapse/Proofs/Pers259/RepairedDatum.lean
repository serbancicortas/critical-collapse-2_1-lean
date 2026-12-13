module

public import CriticalCollapse.Proofs.Pers259.InverseRadius
public import CriticalCollapse.Proofs.Pers259.FarDatum

@[expose] public section
namespace CriticalCollapse.Pers259.Repaired
open Set CentreExt CextO CextO2 BdBondi DoubleNull YClass Pers251
open scoped ENNReal

/--: the area-radius datum is defined only on the image of
`χ(v)=r(u,v)`, using the unique preimage in the source cone segment. -/
noncomputable def areaRadiusDatum' (r φ : ℝ × ℝ → ℝ) (u b : ℝ)
    (_hinj : InjOn (fun v => r (u,v)) (Icc u b)) :
    {x : ℝ // ∃ v ∈ Icc u b, r (u,v) = x} → ℝ :=
  fun x => φ (u, Classical.choose x.2)

/-- Graph node GT-CT-PERS-L#J-open: the chosen inverse
belongs to the source interval and has the prescribed radius. -/
theorem areaRadiusDatum_preimage {r : ℝ × ℝ → ℝ} {u b : ℝ}
    (x : {x : ℝ // ∃ v ∈ Icc u b, r (u,v) = x}) :
    Classical.choose x.2 ∈ Icc u b ∧ r (u, Classical.choose x.2) = x.1 :=
  Classical.choose_spec x.2

/-- Graph node GT-CT-PERS-L#J-open: any preimage gives
the same value, so the source datum is independent of the choice of inverse. -/
theorem areaRadiusDatum_choice_independent {r φ : ℝ × ℝ → ℝ} {u b : ℝ}
    (hinj : InjOn (fun v => r (u,v)) (Icc u b))
    (x : {x : ℝ // ∃ v ∈ Icc u b, r (u,v) = x})
    {v : ℝ} (hv : v ∈ Icc u b) (he : r (u,v) = x.1) :
    areaRadiusDatum' r φ u b hinj x = φ (u,v) := by
  have hs := areaRadiusDatum_preimage x
  have h : Classical.choose x.2 = v := hinj hs.1 hv (hs.2.trans he.symm)
  simp only [areaRadiusDatum',h]

/-- Graph node GT-CT-PERS-L#J-open: the inverse equation
on every point of the original cone segment, including both endpoints. -/
theorem areaRadiusDatum_inverse {r φ : ℝ × ℝ → ℝ} {u b : ℝ}
    (hinj : InjOn (fun v => r (u,v)) (Icc u b)) {v : ℝ} (hv : v ∈ Icc u b) :
    areaRadiusDatum' r φ u b hinj ⟨r (u,v),v,hv,rfl⟩ = φ (u,v) :=
  areaRadiusDatum_choice_independent hinj _ hv rfl

/-- Graph node GT-CT-PERS-L#J-open: injectivity proofs
do not affect the image-indexed datum. -/
theorem areaRadiusDatum_proof_independent {r φ : ℝ × ℝ → ℝ} {u b : ℝ}
    (h₁ h₂ : InjOn (fun v => r (u,v)) (Icc u b)) :
    areaRadiusDatum' r φ u b h₁ = areaRadiusDatum' r φ u b h₂ := rfl

/-- Graph node GT-CT-PERS-L#J-open: under the source
hypotheses the radius image is exactly the closed area-radius interval. -/
theorem coneRadius_image {Λ R a K u b : ℝ} {d : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hK : 0 < K) (hdev : IsDevelopment 2 Λ R d D Ω r φ)
    (hb : LowerBounds K (lowerRegion a D) D Ω r φ)
    (hub : u ≤ b) (hsub : centreTriangle u b ⊆ lowerRegion a D) :
    (fun v => r (u,v)) '' Icc u b = Icc 0 (r (u,b)) := by
  have hs := hdev.2.2.2.2.2.1
  have hseg : ∀ v ∈ Icc u b, (u,v) ∈ D := fun v hv =>
    (hsub ⟨le_rfl,hv.1,hv.2⟩).2.2.2
  have hc : ContinuousOn (fun v => r (u,v)) (Icc u b) :=
    hs.2.2.2.1.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn hseg
  have hzero : r (u,u) = 0 :=
    (hdev.2.2.2.2.2.2.1 (u,u) (hseg u ⟨le_rfl,hub⟩)).2.mpr rfl
  simpa only [hzero] using hc.image_Icc_of_monotoneOn hub
    (gtCtPersL_jOpen_coneRadius_strictMono hK hdev hb
      (fun v hv => hsub ⟨le_rfl,hv.1,hv.2⟩)).monotoneOn

/--, Y_alpha([0,R]): an interval function belongs to Y
when it has a total representative in the frozen within-interval Y class. The
representative carries no specified values outside the source interval. -/
def MemYOn (α R : ℝ) (f : Icc (0:ℝ) R → ℝ) : Prop :=
  ∃ F : ℝ → ℝ, MemY α R F ∧ ∀ x, F x.1 = f x

/-- Graph node GT-CT-PERS-L#J-open: every representative
of the same interval function has the same Y membership. -/
theorem memYOn_iff_representative {α R : ℝ} {f : Icc (0:ℝ) R → ℝ}
    {F : ℝ → ℝ} (hF : ∀ x, F x.1 = f x) :
    MemYOn α R f ↔ MemY α R F := by
  constructor
  · rintro ⟨G,hG,hEq⟩
    apply Pers259.memY_congr hG
    intro x hx
    exact (hF ⟨x,hx⟩).trans (hEq ⟨x,hx⟩).symm
  · intro h
    exact ⟨F,h,hF⟩

/--: the same image datum on its equal source interval.
The equality is proved from the development and lower bounds by `coneRadius_image`. -/
noncomputable def areaRadiusDatumInterval (r φ : ℝ × ℝ → ℝ) (u b : ℝ)
    (hinj : InjOn (fun v => r (u,v)) (Icc u b))
    (himage : (fun v => r (u,v)) '' Icc u b = Icc 0 (r (u,b))) :
    Icc (0:ℝ) (r (u,b)) → ℝ :=
  fun x => areaRadiusDatum' r φ u b hinj ⟨x.1, by
    have hx : x.1 ∈ (fun v => r (u,v)) '' Icc u b := by rw [himage]; exact x.2
    exact hx⟩

/-- Graph node GT-CT-PERS-L#J-open: a representative
of the repaired datum satisfies the source cone-data equation. -/
theorem representative_modelDatum {r φ : ℝ × ℝ → ℝ} {u b : ℝ}
    (hinj : InjOn (fun v => r (u,v)) (Icc u b))
    (himage : (fun v => r (u,v)) '' Icc u b = Icc 0 (r (u,b)))
    {F : ℝ → ℝ} (hF : ∀ x, F x.1 = areaRadiusDatumInterval r φ u b hinj himage x)
    {v : ℝ} (hv : v ∈ Icc u b) : φ (u,v) = F (r (u,v)) := by
  have hx : r (u,v) ∈ Icc 0 (r (u,b)) := by rw [← himage]; exact ⟨v,hv,rfl⟩
  rw [hF ⟨r (u,v),hx⟩]
  exact (areaRadiusDatum_choice_independent hinj _ hv rfl).symm

end CriticalCollapse.Pers259.Repaired
