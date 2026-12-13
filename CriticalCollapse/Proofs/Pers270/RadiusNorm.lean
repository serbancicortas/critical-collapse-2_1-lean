module

public import CriticalCollapse.Proofs.Pers270.TraceBounds
public import CriticalCollapse.Proofs.Pers259.ConeTrace

@[expose] public section
namespace CriticalCollapse.Pers270
open Set CentreExt CextO CextO2 BdBondi DoubleNull ZClass
open _root_.CriticalCollapse.Inv
open scoped ENNReal

/-- Graph node CTX-PERS, area-radius clause: the
translated cone derivatives are the within-triangle pure v derivatives. -/
theorem coneRadius_derivatives {b u : ℝ} {r : ℝ × ℝ → ℝ}
    (hb : 0 < b) (hu : u ∈ Ico 0 b)
    (hr : ContDiffOn ℝ 3 r (centreTriangle 0 b)) :
    ∀ j ≤ 3, ∀ x ∈ Icc 0 (b-u),
      iteratedDerivWithin j (fun x => r (u,u+x)) (Icc 0 (b-u)) x =
        ((partialV (centreTriangle 0 b))^[j] r) (u,u+x) := by
  intro j hj x hx
  have hm : MapsTo (fun x : ℝ => ((u,u+x) : ℝ × ℝ)) (Icc 0 (b-u)) (centreTriangle 0 b) :=
    fun x hx => ⟨hu.1,by linarith [hx.1],by linarith [hx.2]⟩
  have hl : ∀ x : ℝ, HasDerivAt (fun x : ℝ => ((u,u+x) : ℝ × ℝ)) (0,1) x :=
    fun x => by simpa using (hasDerivAt_const x u).prodMk ((hasDerivAt_const x u).add (hasDerivAt_id x))
  have he := iteratedDerivWithin_comp_affine (uniqueDiffOn_centreTriangle hb) hr hl
    (sub_pos.mpr hu.2) hm j hj x hx
  change iteratedDerivWithin j (fun x => r (u,u+x)) (Icc 0 (b-u)) x =
    fieldPartial j (centreTriangle 0 b) r (u,u+x) (fun _ => 1) at he
  rw [C3Ab3Full.fieldPartial_eq_word (uniqueDiffOn_centreTriangle hb) hr j hj _ _ (hm hx)] at he
  have hDt : Flat.flatDt (centreTriangle 0 b) = partialV (centreTriangle 0 b) := rfl
  interval_cases j
  · simp
  all_goals simpa [C3Ab3Full.fieldWord,List.ofFn_succ,Flat.flatWordDerivative,hDt,Loc4b.pd,
      Function.iterate_succ_apply] using he

/-- Graph node CTX-PERS, area-radius clause: every
cone-radius map has an explicit C3 cap from P1 and the uniform model top2
bound. The cap is independent of the cone vertex and endpoint. -/
theorem ctxPers_radius_norm {Λ R a α K b C u : ℝ} {d : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hdev : IsDevelopment 2 Λ R d D Ω r φ)
    (hb : LowerBounds K (lowerRegion a D) D Ω r φ)
    (ha : 0 ≤ a) (hK : 0 ≤ K) (hb0 : 0 < b)
    (hsub : centreTriangle 0 b ⊆ lowerRegion a D)
    (hC : 0 ≤ C) (hTop : truncatedTopTwo α b Ω r φ ≤ ENNReal.ofReal C)
    (hu : u ∈ Ico 0 b) :
    YClass.ckNorm 3 (b-u) (fun x => r (u,u+x)) ≤
      a*K+K+|geometryBound K a (|Λ|)|+C := by
  let Q := centreTriangle 0 b
  have hQD : Q ⊆ D := fun p hp => (hsub hp).2.2.2
  have hrD := hdev.2.2.2.2.2.1.2.2.2.1
  have hr := hrD.mono hQD
  have hQ := uniqueDiffOn_centreTriangle hb0
  have hacc : Q ⊆ closure (interior Q) := fun _ hp => mem_closure_interior_centreTriangle hb0 hp
  apply YClass.ckNorm_le (by positivity)
  intro j hj x hx
  rw [coneRadius_derivatives hb0 hu hr j hj x hx]
  have hp : (u,u+x) ∈ Q := ⟨hu.1,by linarith [hx.1],by linarith [hx.2]⟩
  have hpL := hsub hp
  interval_cases j
  · exact (ctxPersP1_radius_bound hdev hb hpL).trans (by nlinarith [abs_nonneg (geometryBound K a |Λ|)])
  · simp only [Function.iterate_one]
    rw [Model2.partialV_subset hQD hQ hp (hrD.differentiableOn (by norm_num) _ hpL.2.2.2)]
    exact (ctxPersP1_radiusFirst_bounds hdev hb hpL).2.trans (by nlinarith [abs_nonneg (geometryBound K a |Λ|),mul_nonneg ha hK])
  · change |secondPartials Q r 2 (u,u+x)| ≤ _
    rw [secondPartials_subset hQD hQ hdev.2.2.2.2.2.1.2.1 (hrD.of_le (by norm_num)) 2 hp]
    have hg := ctxPersP1_geometry hdev hb hpL
    have hg' : |partialV D (partialV D r) (u,u+x)| ≤ geometryBound K a |Λ| := by
      linarith [abs_nonneg (partialU D (partialU D r) (u,u+x)),
        abs_nonneg (partialU D (partialV D r) (u,u+x)),
        abs_nonneg (partialV D (partialU D r) (u,u+x)),
        abs_nonneg (partialV D (fun p => Real.log (Ω p)) (u,u+x)),
        abs_nonneg (partialU D (fun p => Real.log (Ω p)) (u,u+x))]
    exact hg'.trans ((le_abs_self _).trans (by nlinarith [mul_nonneg ha hK]))
  · have hm : rhoTMap (u,u+x) ∈ rhoTDomain Q := by
      change rhoTInv (rhoTMap (u,u+x)) ∈ Q
      rw [rhoTInv_rhoTMap]
      exact hp
    have hh := (topTwo_point_abs_bounds hC hTop hm).2.2
    have ht := (null_third_abs_bound hQ hacc hr hp hh).2
    simpa only [Function.iterate_succ_apply,Function.iterate_zero,Function.id_def] using
      ht.trans (show C ≤ a*K+K+|geometryBound K a (|Λ|)|+C by nlinarith [mul_nonneg ha hK,abs_nonneg (geometryBound K a |Λ|)])

end CriticalCollapse.Pers270
