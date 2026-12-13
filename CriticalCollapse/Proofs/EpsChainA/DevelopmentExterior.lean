module

public import CriticalCollapse.Proofs.EpsChainA.DevelopmentGlobalRadius
public import CriticalCollapse.Proofs.EpsChainA.ExteriorRadius
public import CriticalCollapse.Proofs.EpsChainA.GammaLower

@[expose] public section
namespace CriticalCollapse.EpsChainA
open Set

/-- P:future-non-collapsing-proposition#du-r-epsilon-exterior and
#hawking-mass-on-c-eps (L2353–2357): the actual frozen development satisfies
both exterior error clauses and the mass formula on the closed barred cone.
The complete interior-node input retains its integral and uniform error on
all its labels. The remaining size input is an explicitly analytic
restriction. Gamma's lower bound, vertex normalization, and incoming matching
are derived. There are no additional future fields, charts, regularity or
geometry hypotheses. -/
theorem futureNonCollapsingProposition_exterior_development_of_backgroundSizes
    {Λ R u A VC V0 eps q K CI width vC : ℝ} {psi : ℝ → ℝ}
    {DB DBI D : Set (ℝ × ℝ)}
    {O r phi OI rI OE rE phiE : ℝ × ℝ → ℝ}
    (hu : u < 0) (hu1 : |u| ≤ 1) (hq : q ≤ 1) (hK : 0 ≤ K)
    (heps : eps ∈ Icc (0 : ℝ) 1) (hAVC : A ≤ VC) (hVCV0 : VC ≤ V0)
    (hAV0 : A < V0) (hWidth : V0-VC ≤ width) (huvC : u ≤ vC)
    (hB : IsDoubleNullSolution 2 Λ DB O r phi)
    (h : IsDevelopment 2 Λ R psi D OE rE phiE)
    (hCone : ∀ t ∈ Icc A V0, (u,t) ∈ DB)
    (hRange : ∀ t ∈ Icc A V0, r (u,t) ∈ Icc (0 : ℝ) R)
    (hData : ∀ t ∈ Icc A V0, psi (r (u,t)) = (1-eps)*phi (u,t))
    (hPos : ∀ t ∈ Icc A V0, 0 < partialV DB r (u,t))
    (hGammaVertex : O (u,A)/partialV DB r (u,A) = 2) (hR0 : r (u,A) = 0)
    (hRadiusMatch : r (u,VC) = rI (u,vC))
    (hDuRInterior : ∀ v ∈ Icc u vC,
      partialU D rE (0,2*rI (u,v)) = -1/2+
        (∫ t in u..v, Λ/2*(2 : ℝ)^(eps*(2-eps))*
          (OI (u,t)/partialV DBI rI (u,t))^((1-eps)^2)*rI (u,t)*partialV DBI rI (u,t)) ∧
      |partialU D rE (0,2*rI (u,v))+1/2| ≤ CI*|u|^2)
    (hBackgroundSizes : ∀ V ∈ Icc VC V0,
      |r (u,V)| ≤ K*|u| ∧ O (u,V) ≤ K*|u|^q) :
    (∀ V ∈ Icc VC V0, ∃ eI eE : ℝ,
      partialU D rE (0,2*r (u,V)) = -1/2+
        (∫ t in VC..V, Λ/2*(2 : ℝ)^(eps*(2-eps))*
          (O (u,t)/partialV DB r (u,t))^((1-eps)^2)*r (u,t)*partialV DB r (u,t))+eI ∧
      |eI| ≤ CI*|u|^2 ∧ partialU D rE (0,2*r (u,V)) = -1/2+eE ∧
      |eE| ≤ (CI+|Λ| *K^2*width)*|u|^(q+1)) ∧
    ∃ e : ℝ → ℝ, ∀ V ∈ Icc VC V0,
      |e V| ≤ (4*(CI+|Λ| *K^2*width))*|u|^(q+1) ∧
      hawkingMass Λ D OE rE (0,2*r (u,V)) =
        ((-2+e V)/(O (u,V)/partialV DB r (u,V)))*(2 : ℝ)^(-eps*(2-eps))*
          (O (u,V)/partialV DB r (u,V))^(eps*(2-eps))-Λ*(r (u,V))^2+1 := by
  have hbase : A ∈ Icc A V0 := ⟨le_rfl,hAV0.le⟩
  have hseg : Icc VC V0 ⊆ Icc A V0 := Icc_subset_Icc_left hAVC
  have hgPos : ∀ t ∈ Icc A V0, 0 < O (u,t)/partialV DB r (u,t) :=
    fun t ht => div_pos (hB.2.2.2.2.2.1 _ (hCone t ht)) (hPos t ht)
  have hLower := coneGamma_lower_bound (convex_Icc A V0) hbase hgPos
    (fun t ht => solution_logGamma_derivative_c2 hB hCone hPos ht)
    (fun t ht => div_nonneg (mul_nonneg (hRange t ht).1 (sq_nonneg _)) (hPos t ht).le)
  have hgamma : ∀ t ∈ Icc A V0, 2 ≤ O (u,t)/partialV DB r (u,t) := by
    intro t ht
    simpa only [hGammaVertex] using hLower t ht ht.1
  have hTransport := development_incomingRadius_between hAV0 hB h hCone hRange hData
    hPos hGammaVertex hR0 (s := VC) ⟨hAVC,hVCV0⟩
  let eI := partialU D rE (0,2*r (u,VC))+1/2
  have hI : |eI| ≤ CI*|u|^2 := by
    dsimp only [eI]
    rw [hRadiusMatch]
    exact (hDuRInterior vC ⟨huvC,le_rfl⟩).2
  have hCI : 0 ≤ CI := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans hI)
    (sq_pos_of_pos (abs_pos.mpr hu.ne))
  have hExterior : ∀ V ∈ Icc VC V0, ∃ eI eE : ℝ,
      partialU D rE (0,2*r (u,V)) = -1/2+
        (∫ t in VC..V, Λ/2*(2 : ℝ)^(eps*(2-eps))*
          (O (u,t)/partialV DB r (u,t))^((1-eps)^2)*r (u,t)*partialV DB r (u,t))+eI ∧
      |eI| ≤ CI*|u|^2 ∧ partialU D rE (0,2*r (u,V)) = -1/2+eE ∧
      |eE| ≤ (CI+|Λ| *K^2*width)*|u|^(q+1) := by
    intro V hV
    obtain ⟨eE,hEq,_,hE⟩ := exteriorRadiusTrace_bound (Lambda := Λ) (eI := eI) hu hu1 hq hK hCI hV hWidth heps.1 heps.2
      (fun t => O (u,t)/partialV DB r (u,t)) (fun t => r (u,t))
      (fun t => partialV DB r (u,t))
      (fun t ht => by
        refine ⟨by linarith [hgamma t (hseg ht)],(hPos t (hseg ht)).le,
          (hBackgroundSizes t ht).1,?_⟩
        rw [div_mul_cancel₀ _ (hPos t (hseg ht)).ne']
        exact (hBackgroundSizes t ht).2) hI
    have hActual : partialU D rE (0,2*r (u,V)) = -1/2+
        (∫ t in VC..V, Λ/2*(2 : ℝ)^(eps*(2-eps))*
          (O (u,t)/partialV DB r (u,t))^((1-eps)^2)*r (u,t)*partialV DB r (u,t))+eI := by
      rw [hTransport V hV]
      dsimp only [eI]
      ring
    exact ⟨eI,eE,hActual,hI,hActual.trans hEq,hE⟩
  refine ⟨hExterior,fun V => 4*(partialU D rE (0,2*r (u,V))+1/2),?_⟩
  intro V hV
  obtain ⟨_,eE,_,_,hEq,hE⟩ := hExterior V hV
  have he : partialU D rE (0,2*r (u,V))+1/2 = eE := by linarith only [hEq]
  refine ⟨?_,development_hawkingMass_formula_onCone hAV0 hB h hCone hRange hData
    hPos hGammaVertex hR0 V (hseg hV)⟩
  dsimp only
  rw [abs_mul,abs_of_pos (by norm_num : (0 : ℝ) < 4),he]
  calc
    4*|eE| ≤ 4*((CI+|Λ| *K^2*width)*|u|^(q+1)) := by gcongr
    _ = _ := by ring

end CriticalCollapse.EpsChainA
