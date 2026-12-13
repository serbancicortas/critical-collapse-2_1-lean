module

public import CriticalCollapse.Proofs.C3Fwd.RegionIIFourthExtraction
public import CriticalCollapse.Proofs.C3Fwd.MatchingCurveJet
public import CriticalCollapse.Proofs.C3Fwd.RegionIICurvePower

@[expose] public section
namespace CriticalCollapse.C3Fwd
open Set B0 Elem Upg277

/-- Graph node H4-RII, fixed-cone extraction (H4-CHECK L165–204).
Convert the signed transport identity on the frozen Region II domain
to a fourth derivative on the closed outgoing interval. The data on
the matching curve and the physical source integral are used with
their separate coefficients, independent of the point on the cone. -/
theorem h4Area_regionIIFourth_on_cone
    {n : ℕ} (hn : 4 ≤ n) {Λ uIn V0 u UF A E : ℝ}
    (hΛ : Λ < 0) (hV0 : 0 < V0) (hu : u ∈ Ico uIn 0) (hu1 : |u| ≤ 1)
    (hshape : u < b0vC n Λ u)
    (hUF : 0 < UF) (huF : -UF ≤ u) (hA : 0 ≤ A) (hE : 0 ≤ E)
    {Ω r φ : ℝ × ℝ → ℝ}
    (hsol : IsDoubleNullSolution 3 Λ (b0P n uIn V0) Ω r φ)
    (hDsol : IsDoubleNullSolution 5 Λ (toUV n '' B0.regionII n Λ uIn) Ω r φ)
    (hpos : ∀ p ∈ toUV n '' B0.regionII n Λ uIn, 0 < r p)
    (hEdge : 0 < r (u,0))
    (hInit : let D := toUV n '' B0.regionII n Λ uIn
      ∀ t ∈ Ico uIn 0,
        |((partialV D)^[3] (fun p => Real.sqrt (r p)*partialV D φ p))
          (t,b0VC n Λ t)| ≤ A*|b0VC n Λ t|^((n:ℝ)-4))
    (hInt : let D := toUV n '' B0.regionII n Λ uIn
      let curve := fun V => uCurve (b0c n) Λ (-|V|^(2*n))
      ∀ V ∈ Ico (b0VC n Λ u) 0,
        (∫ t in u..curve V,
          |((partialV D)^[3] (fun q => partialV D r q*partialU D φ q/
            (2*Real.sqrt (r q)))) (t,V)|) ≤
          E*(((h4RiiMonomials n).map
            (fun m => if 0 < m.1+1 then |u|^(m.1+1) else 1)).sum+|V|^(h4RiiBeta n))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ V ∈ Ico (b0VC n Λ u) 0,
      |iteratedDerivWithin 4 (fun W => φ (u,W)) (Icc (b0VC n Λ u) 0) V| ≤
        C*(1+|V|^(CextO.forwardHolderExponent n-1)) := by
  let D := toUV n '' B0.regionII n Λ uIn
  let a := b0VC n Λ u
  let curve := fun V => uCurve (b0c n) Λ (-|V|^(2*n))
  have hn1 : 1 ≤ n := by omega
  have ha : a < 0 := b0Vchart_neg (b0vC_neg n hΛ hu.2)
  have hAxis : b0VGamma n u ≤ a :=
    (b0Vchart_le_iff hn1 hu.2 (b0vC_neg n hΛ hu.2)).2 hshape.le
  have ha1 : -1 ≤ a :=
    (neg_le_neg (Real.rpow_le_one (abs_nonneg _) hu1 (by positivity))).trans hAxis
  have hcone : ∀ V ∈ Ico a 0, (u,V) ∈ D :=
    fun _ hv => (reg41_region_iff hn1 hΛ).2 ⟨hu.1,hu.2,hv.1,hv.2⟩
  have hmap : MapsTo (fun v => (u,v)) (Icc a 0) (b0P n uIn V0) :=
    fun _ hv => ⟨hu.1,hu.2,hAxis.trans hv.1,hv.2.trans hV0.le⟩
  have hr4 := hsol.2.2.2.1.comp (contDiffOn_const.prodMk contDiffOn_id) hmap
  have hφ3 := hsol.2.2.2.2.1.comp (contDiffOn_const.prodMk contDiffOn_id) hmap
  have hclosed : ∀ V ∈ Icc a 0, 0 < r (u,V) := by
    intro V hV
    rcases hV.2.lt_or_eq with hlt | rfl
    · exact hpos _ (hcone V ⟨hV.1,hlt⟩)
    · exact hEdge
  have hd : D = regionIIV n (b0c n) Λ uIn := (B0ChainA.hyp51_frozen_chart hn Λ uIn).1
  have hRay (V) (hV : V ∈ Ico a 0) :
      u ≤ curve V ∧ ∀ t ∈ Icc u (curve V), (t,V) ∈ D := by
    simpa only [curve,hd] using
      RiiOwnerB.regionIIV_horizontal hn (b0c_sq_eq n hn) hΛ (hd ▸ hcone V hV)
  have hMatch : ∀ V ∈ Ico a 0,
      |((partialV D)^[3] (fun p => Real.sqrt (r p)*partialV D φ p))
        (curve V,V)| ≤ A*|V|^((n:ℝ)-4) := by
    intro V hV
    have hC := (hRay V hV).2 (curve V) ⟨(hRay V hV).1,le_rfl⟩
    have hGeom := (reg41_region_iff hn1 hΛ).1 hC
    have hVC : b0VC n Λ (curve V) = V := by
      rw [(B0ChainA.hyp51_frozen_chart hn Λ uIn).2]
      exact SmallB151.VC_uC n hn1 (sq_pos_of_pos (b0Par_c_pos n hn)).ne'
        hΛ.ne hV.2.le
    simpa only [hVC] using hInit (curve V) ⟨hGeom.1,hGeom.2.1⟩
  let K := ((h4RiiMonomials n).map (fun m => if 0 < m.1+1 then |u|^(m.1+1) else 1)).sum
  have hK : 0 ≤ K := List.sum_nonneg (fun x hx => by
    obtain ⟨m,_,rfl⟩ := List.mem_map.mp hx
    split_ifs <;> positivity)
  exact h4Rii_bound_for_pasting hn <|
    h4Rii_of_inputs hn ha1 ha huF hUF hA hE hK hDsol
      (reg41_subset_closure_interior hn1 hΛ) hpos hcone
      (fun V hV => (hRay V hV).1) (fun V hV => (hRay V hV).2)
      hr4 hφ3 hclosed hMatch hInt

end CriticalCollapse.C3Fwd
