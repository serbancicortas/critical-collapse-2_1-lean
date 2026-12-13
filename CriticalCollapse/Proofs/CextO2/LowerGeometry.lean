module

public import CriticalCollapse.Proofs.BdBondi.Persistence
public import CriticalCollapse.Proofs.CextO.Assembly

@[expose] public section

namespace CriticalCollapse.CextO2

open Set CentreExt BdBondi

/-- Graph node GT-CT-CEXT-O: the displayed conjunction (K) is
exactly the landed lower-order bound carrier, with derivatives within D. -/
theorem lowerBounds_of_source {K : ℝ} {S D : Set (ℝ × ℝ)}
    {Ω r φ : ℝ × ℝ → ℝ}
    (hK : ∀ p ∈ S, |partialU D φ p| + |partialV D φ p| ≤ K ∧
      K⁻¹ ≤ Ω p ∧ Ω p ≤ K ∧
      K⁻¹ ≤ partialV D r p ∧ partialV D r p ≤ K ∧
      K⁻¹ ≤ -partialU D r p ∧ -partialU D r p ≤ K) :
    LowerBounds K S D Ω r φ :=
  ⟨fun p hp => (hK p hp).1, fun p hp => (hK p hp).2.1,
    fun p hp => (hK p hp).2.2.1, fun p hp => (hK p hp).2.2.2.1,
    fun p hp => (hK p hp).2.2.2.2.1, fun p hp => (hK p hp).2.2.2.2.2.1,
    fun p hp => (hK p hp).2.2.2.2.2.2⟩

/-- Graph node CTX-PERS#step0: integrating the
positive v derivative from the regular centre gives r >= (v-u)/K. -/
theorem ctxPersStep0_radius_lower {Λ R a K : ℝ} {d : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hdev : IsDevelopment 2 Λ R d D Ω r φ)
    (hb : LowerBounds K (lowerRegion a D) D Ω r φ)
    {p : ℝ × ℝ} (hp : p ∈ lowerRegion a D) :
    (p.2-p.1)/K ≤ r p := by
  have hs := hdev.2.2.2.2.2.1
  have hseg : ∀ s ∈ Icc p.1 p.2, (p.1,s) ∈ lowerRegion a D := by
    intro s hss
    exact ctxPersP1_past hdev hp hp.1 hss.1 le_rfl hss.2
  have hd : ∀ s ∈ Icc p.1 p.2,
      HasDerivWithinAt (fun s => r (p.1,s)) (partialV D r (p.1,s)) (Icc p.1 p.2) s := by
    intro s hss
    have hline : HasDerivWithinAt (fun t : ℝ => ((p.1,t) : ℝ × ℝ))
        (0,1) (Icc p.1 p.2) s := by
      simpa using ((hasDerivAt_const s p.1).prodMk (hasDerivAt_id s)).hasDerivWithinAt
    exact ((hs.2.2.2.1.differentiableOn (by norm_num) _ (hseg s hss).2.2.2).hasFDerivWithinAt).comp_hasDerivWithinAt s hline (fun t ht => (hseg t ht).2.2.2)
  have hm : MonotoneOn (fun s => r (p.1,s) - K⁻¹*s) (Icc p.1 p.2) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
      (fun s hss => ((hd s hss).continuousWithinAt.sub
        (continuousWithinAt_const.mul continuousWithinAt_id)))
    · intro s hss
      exact ((hd s (interior_subset hss)).sub
        ((hasDerivWithinAt_id s (Icc p.1 p.2)).const_mul K⁻¹)).mono interior_subset
    · intro s hss
      simpa using sub_nonneg.mpr (hb.radiusVLower _ (hseg s (interior_subset hss)))
  have hh := hm (left_mem_Icc.mpr hp.2.1) (right_mem_Icc.mpr hp.2.1) hp.2.1
  have hc : r (p.1,p.1) = 0 :=
    (hdev.2.2.2.2.2.2.1 _ (hseg p.1 (left_mem_Icc.mpr hp.2.1)).2.2.2).2.mpr rfl
  change r (p.1,p.1) - K⁻¹*p.1 ≤ r p - K⁻¹*p.2 at hh
  rw [hc] at hh
  rw [div_eq_mul_inv]
  nlinarith

/-- Graph node GT-CT-CEXT-O, lower-order input to its persistence route
: P1 is discharged by the landed
result, on the actual punctured T and the actual half-open centre gauge. -/
theorem gtCtCextO_lowerGeometry {Λ R K : ℝ} {d : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hdev : IsDevelopment 2 Λ R d D Ω r φ)
    (ho : CextO.topVertex R ∉ D) (hfill : CextO.puncturedTriangle R ⊆ D)
    (hb : LowerBounds K (CextO.puncturedTriangle R) D Ω r φ) :
    (∀ p ∈ CextO.puncturedTriangle R,
      |partialV D (fun p => Real.log (Ω p)) p| +
      |partialU D (fun p => Real.log (Ω p)) p| +
      (|partialU D (partialU D r) p| + |partialU D (partialV D r) p| +
       |partialV D (partialU D r) p| + |partialV D (partialV D r) p|) ≤
        geometryBound K (2*R) |Λ|) ∧
    (let g := Gt05b.centreGauge D r 0;
      ContDiffOn ℝ 2 g (Ico 0 (2*R)) ∧
      (∀ t ∈ Ico 0 (2*R),
        derivWithin (derivWithin g (Ico 0 (2*R))) (Ico 0 (2*R)) t =
        2 * derivWithin (fun s => partialV D r (s,s)) (Ico 0 (2*R)) t) ∧
      gaugeC2Norm (Ico 0 (2*R)) g ≤ gaugeBound K (2*R) |Λ|) := by
  exact ctxPersP1_open (by linarith [hdev.1]) hdev ho hfill hb

end CriticalCollapse.CextO2
