module

public import CriticalCollapse.Proofs.H4Glue.PaperFactors
public import CriticalCollapse.Proofs.H4Glue.BookkeepingCone
public import CriticalCollapse.Proofs.H4Glue.RegionIIPredecessor
public import CriticalCollapse.Proofs.B0ChainC.BackgroundSource

@[expose] public section
namespace CriticalCollapse.H4Glue
open Set MeasureTheory Upg277

/-- Graph node H4-RII#exponent-bookkeeping, analytic substitution helper
(H4MG-CLOSE L15–69): the complete printed pointwise table yields the physical
integral and exponent certificates. This helper exposes estimates rather than
naming them as a predecessor; the source root instantiates them from B0-BG. -/
theorem h4Rii_bookkeeping_source_estimates
    {n : ℕ} (hn : 4 ≤ n) {Λ uin u C c0 : ℝ}
    (hΛ : Λ < 0) (hu : u ∈ Ico uin 0) (huin1 : |uin| ≤ 1)
    (hP1 : |uin| < Elem.b0K n Λ ^ (-(1/(Elem.b0c n^2+1))))
    (hC : 2 ≤ C) (hc0 : 0 < c0)
    (hsmall : C*|uin|^((2*(n:ℝ)-1)/(2*(n:ℝ))+1) ≤ 1/4)
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    {curve : ℝ → ℝ}
    (hRegion : D = B0.toUV n '' B0.regionII n Λ uin)
    (hcurveDef : ∀ V, curve V = uCurve (Elem.b0c n) Λ (-|V|^(2*n)))
    (hD : D ⊆ closure (interior D))
    (hcurve : ∀ V ∈ Ico (B0.b0VC n Λ u) 0, u ≤ curve V)
    (hcurve0 : ∀ V ∈ Ico (B0.b0VC n Λ u) 0, curve V < 0)
    (hray : ∀ V ∈ Ico (B0.b0VC n Λ u) 0, ∀ t ∈ Icc u (curve V), (t,V) ∈ D)
    (hcomparability : ∀ V ∈ Ico (B0.b0VC n Λ u) 0,
      c0*|V|^(4*(n:ℝ)^2/(6*(n:ℝ)-1)) ≤ |curve V|)
    (hsol : IsDoubleNullSolution 4 Λ D Ω r φ)
    (hrows : ∀ p ∈ D,
        let c2 := (2*(n:ℝ)-1)/(2*(n:ℝ))
        |r p+p.1/2| ≤ C*|p.1|^(c2+2) ∧
        |partialU D r p+1/2| ≤ C*|p.1|^2 ∧
        let dU := partialU D
        let dV := partialV D
        let γV := fun q => Ω q / dV r q
        let lΩV := fun q => Real.log (Ω q);
        C⁻¹ * |p.1| ≤ r p ∧ r p ≤ C * |p.1| ∧
        C⁻¹ * (|p.1| ^ 2 + |p.2| ^ (2 * (n:ℝ) - 1) * |p.1| ^ (-c2))⁻¹ ≤ γV p ∧
        γV p ≤ C * (|p.1| ^ 2 + |p.2| ^ (2 * (n:ℝ) - 1) * |p.1| ^ (-c2))⁻¹ ∧
        C⁻¹ * (|p.1| ^ (c2 + 2) + |p.2| ^ (2 * (n:ℝ) - 1)) ≤ dV r p ∧
        dV r p ≤ C * (|p.1| ^ (c2 + 2) + |p.2| ^ (2 * (n:ℝ) - 1)) ∧
        C⁻¹ * |p.1| ^ (c2) ≤ Ω p ∧ Ω p ≤ C * |p.1| ^ (c2) ∧
        -- `du phi leading asymptotic`
        |dU φ p - (Real.sqrt c2 / |p.1|)| ≤ C * |p.1| ^ (1-c2*(c2+1)) ∧
        -- `bound for dV phi II`
        |dV φ p| ≤ C * (|p.2| ^ ((n:ℝ) - 1) * |p.1| ^ (-(1 / 2) : ℝ) + |p.1| ^ (c2 + 1)) ∧
        |dU (dV φ) p| ≤ C * (|p.2| ^ ((n:ℝ) - 1) * |p.1| ^ (-(3 / 2) : ℝ) + |p.1| ^ (c2)) ∧
        -- `bound for du Omega II`
        |dU lΩV p| ≤ C * |p.1| ^ (-1 : ℝ) ∧
        -- `bound for dV Omega II`
        |dV lΩV p| + |dV lΩV (curve p.2, p.2)| ≤
          C * (|p.1| ^ (c2 + 1) + |p.2| ^ ((n:ℝ) - 1) * |curve p.2| ^ (-(1 / 2) : ℝ)) ∧
        -- `bound for dV2 r II`
        |dV (dV r) p| ≤ C * (|p.1| ^ (2 * c2 + 3) +
          |p.1| ^ (c2 + 2) * |p.2| ^ ((n:ℝ) - 1) * |curve p.2| ^ (-(1 / 2) : ℝ) +
          |p.2| ^ (2 * (n:ℝ) - 2)) ∧
        -- L.1732
        |dU (dU r) p| ≤ C * |p.1| ∧
        -- `bound for dV2 phi II`
        |Real.sqrt (r p) * dV (dV φ) p| ≤ C * (|p.2| ^ ((n:ℝ) - 2) + |p.1| ^ (2 * c2 + 5 / 2)) ∧
        |dU (dV (dV φ)) p| ≤
          C * (|p.1| ^ (-(3 / 2) : ℝ) * |p.2| ^ ((n:ℝ) - 2) + |p.1| ^ (2 * c2 + 1)) ∧
        -- `bound for dudV Omega II`
        |dU (dV lΩV) p| ≤ C * (|p.1| ^ (c2) + |p.2| ^ ((n:ℝ) - 1) * |p.1| ^ (-(3 / 2) : ℝ)) ∧
        -- `bound for dV2 Omega II`
        |dV (dV lΩV) p| ≤
          C * (|p.1| ^ (2 * c2 + 2) + |p.2| ^ ((n:ℝ) - 2) * |curve p.2| ^ (-(1 / 2) : ℝ)) ∧
        -- `bound for 3 der of r II`
        |dU (dU (dV r)) p| ≤ C * |p.1| ^ (c2) ∧
        |dU (dV (dV r)) p| ≤ C * (|p.1| ^ (2 * c2 + 2) +
          |p.2| ^ ((n:ℝ) - 1) * |curve p.2| ^ (-(1 / 2) : ℝ) * |p.1| ^ (c2 + 1)) ∧
        -- `bound for dV3 r II`
        |dV (dV (dV r)) p| ≤ C * (|p.1| ^ (3 * c2 + 4) +
          |p.1| ^ (c2 + 2) * |p.2| ^ ((n:ℝ) - 2) * |curve p.2| ^ (-(1 / 2) : ℝ) +
          |p.2| ^ (2 * (n:ℝ) - 3)) ∧
        -- `bound for dV3 phi II`
        |Real.sqrt (r p) * dV (dV (dV φ)) p| ≤
          C * (|p.1| ^ (3 * c2 + 7 / 2) + |p.2| ^ ((n:ℝ) - 3) +
          |p.2| ^ ((n:ℝ) - 2) * |curve p.2| ^ (-(1 / 2) : ℝ) * |p.1| ^ (c2 + 3 / 2)) ∧
        -- `bound for dV3 Omega II`
        |dV (dV (dV lΩV)) p| ≤ C * (|p.1| ^ (3 * c2 + 3) +
          |p.2| ^ ((n:ℝ) - 2) * |curve p.2| ^ (-(1 / 2) : ℝ) + |p.2| ^ ((n:ℝ) - 3) * |p.1| ^ (-(1 / 2) : ℝ)) ∧
        -- `bound for dV4 r II`
        |dV (dV (dV (dV r))) p| ≤ C * (|p.1| ^ (4 * c2 + 5) +
          |p.1| ^ (c2 + 2) * |p.2| ^ ((n:ℝ) - 2) * |curve p.2| ^ (-(1 / 2) : ℝ) + |p.2| ^ ((n:ℝ) - 3))) :
    (∃ E : ℝ, 0 < E ∧ ∀ V ∈ Ico (B0.b0VC n Λ u) 0,
      (∫ t in u..curve V, |((partialV D)^[3]
        (fun p => partialV D r p*partialU D φ p/(2*Real.sqrt (r p)))) (t,V)|) ≤
        E*((((h4RiiMonomials n).map
          (fun m => if 0 < m.1+1 then |u|^(m.1+1) else 1)).sum)+|V|^(h4RiiBeta n))) ∧
    (∀ N : ℝ, 4 ≤ N → ∀ m ∈ h4RiiMonomials N,
      m.1+1 ≠ 0 ∧ (m ≠ (-(3/2),N-3,0) → 0 ≤ h4RiiIntegratedExponent N m)) ∧
    (∀ N : ℝ, 4 ≤ N →
      (-(3/2),N-3,0) ∈ h4RiiMonomials N ∧
      h4RiiIntegratedExponent N (-(3/2),N-3,0) = (4*N^2-19*N+3)/(6*N-1)) ∧
    (∃ B : ℝ, 0 < B ∧ ∀ V ∈ Ico (B0.b0VC n Λ u) 0,
      (∫ t in u..curve V, |((partialV D)^[3]
        (fun p => partialV D r p*partialU D φ p/(2*Real.sqrt (r p)))) (t,V)|) ≤
        B*(1+|V|^(min (0:ℝ) (h4RiiBeta n)))) := by
  let c2 := (2*(n:ℝ)-1)/(2*(n:ℝ))
  let B := 10*(1+|Λ|)*C^2
  have hnreal : (4:ℝ) ≤ n := by exact_mod_cast hn
  have hc2 : 0 ≤ c2 := by dsimp only [c2]; apply div_nonneg <;> linarith only [hnreal]
  have hc21 : c2 ≤ 1 := by
    dsimp only [c2]
    exact (div_le_one (by positivity : 0 < 2*(n:ℝ))).2 (by linarith)
  have hC0 : 0 ≤ C := by linarith only [hC]
  have hB : 2 ≤ B := by
    dsimp only [B]
    nlinarith only [hC,abs_nonneg Λ,mul_nonneg (abs_nonneg Λ) (sq_nonneg C)]
  have hgeom : ∀ p ∈ D, uin ≤ p.1 ∧ p.1 < 0 ∧ p.2 < 0 := by
    intro p hp
    rw [hRegion] at hp
    obtain ⟨q,hq,rfl⟩ := hp
    exact ⟨hq.1,hq.2.1,B0.b0Vchart_neg hq.2.2.2⟩
  have hpoint : ∀ p ∈ D,
      |p.1|/4 ≤ r p ∧
    let C := B;
      |(partialU D φ p)| ≤ C*(sourceMonomial |p.1| |p.2| |curve p.2| (-1,0,0)+sourceMonomial |p.1| |p.2| |curve p.2| (1-c2*(c2+1),0,0)) ∧
      |(((partialV D)^[1] r) p)| ≤ C*(sourceMonomial |p.1| |p.2| |curve p.2| (c2+2,0,0)+sourceMonomial |p.1| |p.2| |curve p.2| (0,2*(n:ℝ)-1,0)) ∧
      |(((partialV D)^[2] r) p)| ≤ C*(sourceMonomial |p.1| |p.2| |curve p.2| (2*c2+3,0,0)+sourceMonomial |p.1| |p.2| |curve p.2| (c2+2,(n:ℝ)-1,-1/2)+sourceMonomial |p.1| |p.2| |curve p.2| (0,2*(n:ℝ)-2,0)) ∧
      |(((partialV D)^[3] r) p)| ≤ C*(sourceMonomial |p.1| |p.2| |curve p.2| (3*c2+4,0,0)+sourceMonomial |p.1| |p.2| |curve p.2| (c2+2,(n:ℝ)-2,-1/2)+sourceMonomial |p.1| |p.2| |curve p.2| (0,2*(n:ℝ)-3,0)) ∧
      |(partialU D r p)| ≤ C*(sourceMonomial |p.1| |p.2| |curve p.2| (0,0,0)) ∧
      |(((partialV D)^[1] (partialU D r)) p)| ≤ C*(sourceMonomial |p.1| |p.2| |curve p.2| (c2+1,0,0)) ∧
      |(((partialV D)^[2] (partialU D r)) p)| ≤ C*(sourceMonomial |p.1| |p.2| |curve p.2| (2*c2+2,0,0)+sourceMonomial |p.1| |p.2| |curve p.2| (c2+1,(n:ℝ)-1,-1/2)) ∧
      |(((partialV D)^[1] φ) p)| ≤ C*(sourceMonomial |p.1| |p.2| |curve p.2| (-1/2,(n:ℝ)-1,0)+sourceMonomial |p.1| |p.2| |curve p.2| (c2+1,0,0)) ∧
      |(((partialV D)^[1] (partialU D φ)) p)| ≤ C*(sourceMonomial |p.1| |p.2| |curve p.2| (-3/2,(n:ℝ)-1,0)+sourceMonomial |p.1| |p.2| |curve p.2| (c2,0,0)) ∧
      |(((partialV D)^[2] φ) p)| ≤ C*(sourceMonomial |p.1| |p.2| |curve p.2| (-1/2,(n:ℝ)-2,0)+sourceMonomial |p.1| |p.2| |curve p.2| (2*c2+2,0,0)) ∧
      |(((partialV D)^[2] (partialU D φ)) p)| ≤ C*(sourceMonomial |p.1| |p.2| |curve p.2| (-3/2,(n:ℝ)-2,0)+sourceMonomial |p.1| |p.2| |curve p.2| (2*c2+1,0,0)) ∧
      |(((partialV D)^[3] φ) p)| ≤ C*(sourceMonomial |p.1| |p.2| |curve p.2| (3*c2+3,0,0)+sourceMonomial |p.1| |p.2| |curve p.2| (-1/2,(n:ℝ)-3,0)+sourceMonomial |p.1| |p.2| |curve p.2| (c2+1,(n:ℝ)-2,-1/2)) ∧
      |r p| ≤ C*(sourceMonomial |p.1| |p.2| |curve p.2| ((1),(0),(0))) ∧
      |((partialV D)^[1] (fun q => Real.log (Ω q))) p| ≤ C*(sourceMonomial |p.1| |p.2| |curve p.2| ((c2 + 1),(0),(0))+sourceMonomial |p.1| |p.2| |curve p.2| ((0),(n - 1),(-1/2))) ∧
      |((partialV D)^[2] (fun q => Real.log (Ω q))) p| ≤ C*(sourceMonomial |p.1| |p.2| |curve p.2| ((2*c2 + 2),(0),(0))+sourceMonomial |p.1| |p.2| |curve p.2| ((0),(n - 2),(-1/2))) ∧
      |((partialV D)^[3] (fun q => Real.log (Ω q))) p| ≤ C*(sourceMonomial |p.1| |p.2| |curve p.2| ((3*c2 + 3),(0),(0))+sourceMonomial |p.1| |p.2| |curve p.2| ((0),(n - 2),(-1/2))+sourceMonomial |p.1| |p.2| |curve p.2| ((-1/2),(n - 3),(0))) := by
    intro p hp
    have hg := hgeom p hp
    have hUin : |p.1| ≤ |uin| := by
      rw [abs_of_neg hg.2.1,abs_of_neg (hg.1.trans_lt hg.2.1)]
      linarith only [hg.1]
    have hs : C*|p.1|^(c2+1) ≤ 1/4 :=
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) hUin (by positivity)) hC0).trans hsmall
    have hcv : curve p.2 < 0 := by
      rw [hcurveDef]
      unfold uCurve
      apply neg_neg_of_pos
      have hΛ0 : 0 < |Λ| := abs_pos.mpr hΛ.ne
      have hvpow : 0 < abs (-|p.2|^(2*n)) := by
        rw [abs_neg,abs_of_pos (pow_pos (abs_pos.mpr hg.2.2.ne) _)]
        exact pow_pos (abs_pos.mpr hg.2.2.ne) _
      positivity
    exact h4Rii_paper_pointwise_to_factors hsol hD hp hc2 hc21 hC hg.2.1
      (hUin.trans huin1) hg.2.2 hcv hs
      ⟨(hrows p hp).1,(hrows p hp).2.1⟩ (hrows p hp).2.2
  apply h4Rii_bookkeeping_fixed_cone_of_source_rows hn hΛ hu
    (show |u| ≤ 1 by
      have huin0 := hu.1.trans_lt hu.2
      rw [abs_of_neg huin0] at huin1
      rw [abs_of_neg hu.2]
      linarith only [huin1,hu.1]) hP1 hB hc0 hsol hD
  · intro p hp
    exact (div_pos (abs_pos.mpr (hgeom p hp).2.1.ne) (by norm_num : (0:ℝ)<4)).trans_le (hpoint p hp).1
  · exact hcurve
  · exact hcurve0
  · exact hray
  · exact hcomparability
  · intro V hV t ht
    exact (hpoint (t,V) (hray V hV t ht)).1
  · intro V hV t ht
    exact (hpoint (t,V) (hray V hV t ht)).2

end CriticalCollapse.H4Glue
