module

public import CriticalCollapse.Proofs.Prio9.UniformReferenceExistence
public import CriticalCollapse.Proofs.Prio9.OriginalConeExistence

@[expose] public section
namespace CriticalCollapse.Prio9
open Set BnChainA Bnc293 CentreExt Bnc181 YClass

/-- Graph node BN-07, uniform reference controls: ALL constants and widths
are chosen before the coordinate, datum and reference fields.
Analytic construction for construction from the original cone: from an actual normalized reference and data on the ORIGINAL
cone interval, construct the mixed solution and C2 uniqueness. The smaller
width, every norm restriction, Ray constraint and all endpoint compatibility
identifications are derived internally. Only scalar order three and radius
order four compatibility are consumed. This is a reference-input helper,
not a theorem assuming the full source predecessor as a shortened clause. -/
theorem bn07_uniformOriginalConeExistence {Λ η0 L KC KL : ℝ}
    (hΛ : Λ < 0) (hη0 : 0 < η0) (hηL : η0 ≤ L) (hKC : 0 ≤ KC)
    (hKL : 0 ≤ KL) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ η0 ∧
    ∀ (c : ℝ) (a : ℝ → ℝ) (rS ωS φS : ℝ × ℝ → ℝ)
    (_hsS : IsDoubleNullSolution 3 Λ (centreTriangle (c-η0) (c+η0))
      (fun p => Real.exp (ωS p)) rS φS)
    (_hdS : HasCenterData (centreTriangle (c-η0) (c+η0)) a
      (fun p => Real.exp (ωS p)) rS φS)
    (_hrS : ∀ p ∈ centreTriangle (c-η0) (c+η0), (p.2-p.1)/4 ≤ rS p)
    (_n2 : Inv.fieldCkNorm 2 (centreTriangle (c-η0) (c+η0)) φS +
      Inv.fieldCkNorm 2 (centreTriangle (c-η0) (c+η0)) ωS ≤ KL)
    (_n3 : Inv.fieldCkNorm 3 (centreTriangle (c-η0) (c+η0)) φS +
      Inv.fieldCkNorm 3 (centreTriangle (c-η0) (c+η0)) ωS ≤ KL),
    ∀ rC ωC φC : ℝ → ℝ,
      ContDiffOn ℝ 4 rC (Icc 0 L) → ContDiffOn ℝ 3 ωC (Icc 0 L) →
      ContDiffOn ℝ 3 φC (Icc 0 L) →
      ωC 0=0 → derivWithin rC (Icc 0 L) 0=1/2 →
      ckNorm 3 L φC+ckNorm 3 L ωC+ckNorm 4 L rC ≤ KC →
      (∀ j ≤ 3, iteratedDerivWithin j φC (Icc 0 L) 0=
        (partialV (centreTriangle (c-η0) (c+η0)))^[j] φS (c,c)) →
      (∀ j ≤ 4, iteratedDerivWithin j rC (Icc 0 L) 0=
        (partialV (centreTriangle (c-η0) (c+η0)))^[j] rS (c,c)) →
      (∀ y ∈ Icc 0 L, derivWithin ωC (Icc 0 L) y*derivWithin rC (Icc 0 L) y=
        derivWithin (derivWithin rC (Icc 0 L)) (Icc 0 L) y+
          rC y*(derivWithin φC (Icc 0 L) y*derivWithin φC (Icc 0 L) y)) →
      ∃ W R F : ℝ × ℝ → ℝ,
        IsDoubleNullSolution 3 Λ (bnc04Domain (c-δ) c (c+δ)) W R F ∧
        HasCenterData (bnc04Domain (c-δ) c (c+δ)) a W R F ∧
        (∀ y ∈ Icc 0 δ, W (c,c+y)=Real.exp (ωC y) ∧ R (c,c+y)=rC y ∧ F (c,c+y)=φC y) ∧
        ∀ W' R' F' : ℝ × ℝ → ℝ,
          IsDoubleNullSolution 2 Λ (bnc04Domain (c-δ) c (c+δ)) W' R' F' →
          HasCenterData (bnc04Domain (c-δ) c (c+δ)) a W' R' F' →
          (∀ y ∈ Icc 0 δ, W' (c,c+y)=Real.exp (ωC y) ∧ R' (c,c+y)=rC y ∧ F' (c,c+y)=φC y) →
          EqOn W' W (bnc04Domain (c-δ) c (c+δ)) ∧
          EqOn R' R (bnc04Domain (c-δ) c (c+δ)) ∧
          EqOn F' F (bnc04Domain (c-δ) c (c+δ)) := by
  obtain ⟨H,hH,hHη,δ,hδ,hδH,make⟩ := bn07_uniformReferenceExistence hΛ hη0 hKC hKL
  have hHL := hHη.trans hηL
  have hz : (0:ℝ) ∈ Icc 0 H := ⟨le_rfl,hH.le⟩
  have sub : Icc (0:ℝ) H ⊆ Icc 0 L := Icc_subset_Icc le_rfl hHL
  refine ⟨δ,hδ,hδH.trans hHη,?_⟩
  intro c a rS ωS φS hsS hdS hrS n2 n3 rC ωC φC cr cw cp w0 r0 hn jp jr ray
  have make := make c a rS ωS φS hsS hdS hrS n2 n3
  have hm : MapsTo (fun y : ℝ => (c,c+y)) (Icc 0 H) (centreTriangle (c-η0) (c+η0)) := by
    intro y hy
    exact ⟨by linarith,by linarith [hy.1],by linarith [hy.2]⟩
  have hr (y : ℝ) (hy : y ∈ Icc 0 H) (j : ℕ) (hj : j ≤ 4) :=
    bn07_coneJets_restrict hH hHL (cr.of_le (by exact_mod_cast hj)) hy
  have hw (y : ℝ) (hy : y ∈ Icc 0 H) := bn07_coneJets_restrict hH hHL
    (j := 1) (cw.of_le (by norm_num)) hy
  have hp (y : ℝ) (hy : y ∈ Icc 0 H) (j : ℕ) (hj : j ≤ 3) :=
    bn07_coneJets_restrict hH hHL (cp.of_le (by exact_mod_cast hj)) hy
  have r0H : derivWithin rC (Icc 0 H) 0=1/2 := by
    have hh := hr 0 hz 1 (by norm_num)
    simp only [iteratedDerivWithin_one] at hh
    exact hh.trans r0
  have hnH : ckNorm 3 H φC+ckNorm 3 H ωC+ckNorm 4 H rC ≤ KC :=
    (add_le_add (add_le_add (bnc09RpLoc_ckNorm_restrict hH hHL cp)
      (bnc09RpLoc_ckNorm_restrict hH hHL cw)) (bnc09RpLoc_ckNorm_restrict hH hHL cr)).trans hn
  have jpH : ∀ j ≤ 3, iteratedDerivWithin j φC (Icc 0 H) 0=
      iteratedDerivWithin j (fun y => φS (c,c+y)) (Icc 0 H) 0 := by
    intro j hj
    rw [hp 0 hz j hj,jp j hj]
    symm
    simpa only [add_zero] using bnc09RpLoc_trace_v hsS.2.1 hH hm j
      (hsS.2.2.2.2.1.of_le (by exact_mod_cast hj)) 0 hz
  have jrH : ∀ j ≤ 4, iteratedDerivWithin j rC (Icc 0 H) 0=
      iteratedDerivWithin j (fun y => rS (c,c+y)) (Icc 0 H) 0 := by
    intro j hj
    rw [hr 0 hz j hj,jr j hj]
    symm
    simpa only [add_zero] using bnc09RpLoc_trace_v hsS.2.1 hH hm j
      (hsS.2.2.2.1.of_le (by exact_mod_cast hj)) 0 hz
  have rayH : ∀ y ∈ Icc 0 H, derivWithin ωC (Icc 0 H) y*derivWithin rC (Icc 0 H) y=
      derivWithin (derivWithin rC (Icc 0 H)) (Icc 0 H) y+
        rC y*(derivWithin φC (Icc 0 H) y*derivWithin φC (Icc 0 H) y) := by
    intro y hy
    have h1 := hr y hy 1 (by norm_num)
    have h2 := hr y hy 2 (by norm_num)
    have h3 := hw y hy
    have h4 := hp y hy 1 (by norm_num)
    simp only [iteratedDerivWithin_succ,iteratedDerivWithin_zero] at h1 h2 h3 h4
    rw [h1,h2,h3,h4]
    exact ray y (sub hy)
  obtain ⟨W,R,F,sol,data,_,_,_,cone,uniq⟩ := make rC ωC φC (cr.mono sub)
    (cw.mono sub) (cp.mono sub) w0 r0H hnH jpH jrH rayH
  exact ⟨W,R,F,sol,data,cone,uniq⟩

end CriticalCollapse.Prio9
