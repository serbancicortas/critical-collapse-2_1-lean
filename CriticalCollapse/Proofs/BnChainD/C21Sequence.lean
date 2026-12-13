module

public import CriticalCollapse.Proofs.BnChainD.ClassKCompactness
public import CriticalCollapse.Proofs.BnChainD.UniformIdentification
public import CriticalCollapse.Proofs.BnChainD.SpacetimeData
public import CriticalCollapse.Proofs.GtMisc.Translation

@[expose] public section

set_option autoImplicit false

namespace CriticalCollapse.BnChainD

open Set Filter Topology Bnc181 GtCt14 YClass

/-- Graph nodes BN-19/route-c21, BNC-06, BNC-07 and BN-19
: close the ENTIRE sequential C2 data
continuity route from the ACTUAL uniform source-family fields.
Compactness, extension, trace, uniqueness, whole-sequence convergence,
ambient cone restriction, margin, constructed inverse and composition
are proved internally. No compactness, limit-identification, inverse
regularity or data-convergence premise is added. Bounds are fixed before
the sequence. The family/data/chart inputs here are the analytic
source inputs. Supplying them for the full family, data and charts requires
a separate argument. -/
theorem bn19_c21_sequence {E : Type*} {Λ a rIn μ C m c : ℝ}
    (hΛ : Λ < 0) (hrIn : 0 < rIn) (hμ : 0 < μ) (hC : 0 ≤ C) (hm : 0 < m) (hc : 0 < c)
    {u X : E → ℝ} {f : E → Fin 3 → ℝ × ℝ → ℝ}
    {datum : E → ℝ → ℝ} {top : E → ℝ → Fin 3 → ℝ} {e : ℕ → E} {e₀ : E}
    (hgeom : ∀ i, a < u i ∧ u i < X i) (hneg : u e₀ < 0)
    (hlu : Tendsto (fun n => u (e n)) atTop (𝓝 (u e₀)))
    (hlX : Tendsto (fun n => X (e n)) atTop (𝓝 (X e₀)))
    (hsol : ∀ i, IsDoubleNullSolution 3 Λ (bnc04Domain a (u i) (X i)) (f i 0) (f i 1) (f i 2))
    (hbound : ∀ i j, JetDist 3 (bnc04Domain a (u i) (X i)) (f i j) (fun _ => 0) C)
    (hlower : ∀ i, ∀ p ∈ bnc04Domain a (u i) (X i),
      m ≤ f i 0 p ∧ c ≤ partialV (bnc04Domain a (u i) (X i)) (f i 1) p)
    (hcentre : ∀ i, ∀ t ∈ Icc a (u i),
      f i 1 (t,t) = 0 ∧ partialV (bnc04Domain a (u i) (X i)) (f i 1) (t,t) = 1/2 ∧
      f i 0 (t,t) = 1 ∧ f i 2 (t,t) = datum i t)
    (hdata : ∀ t ∈ Ico a (u e₀), Tendsto (fun n => datum (e n) t) atTop (𝓝 (datum e₀ t)))
    (hdatum : ContDiffOn ℝ (⊤ : ℕ∞) (datum e₀) (Icc a (u e₀)))
    (htrace : ∀ i j, ∀ ξ ∈ Icc (u i) (X i), f i j (u i,ξ) = top i ξ j)
    (htop : ∀ j, ∀ ξ ∈ Ioo (u e₀) (X e₀), Tendsto (fun n => top (e n) ξ j) atTop (𝓝 (top e₀ ξ j)))
    (hmargin : ∀ i, rIn+μ ≤ f i 1 (a,X i)) :
    Tendsto (fun n => ckNorm 2 rIn
      ((fun ρ => f (e n) 2 (a,Function.invFunOn (fun ξ => f (e n) 1 (a,ξ)) (Icc a (X (e n))) ρ))-
       (fun ρ => f e₀ 2 (a,Function.invFunOn (fun ξ => f e₀ 1 (a,ξ)) (Icc a (X e₀)) ρ))))
      atTop (𝓝 0) := by
  let D (i : E) := bnc04Domain a (u i) (X i)
  have hU (i : E) : UniqueDiffOn ℝ (D i) := Cext206.bn17_uniqueDiff (hgeom i).1 (hgeom i).2
  have hreg (i : E) (j : Fin 3) : ContDiffOn ℝ 3 (f i j) (D i) := by
    fin_cases j
    · exact (hsol i).2.2.1
    · exact (hsol i).2.2.2.1.of_le (by norm_num)
    · exact (hsol i).2.2.2.2.1
  have htopCont (j : Fin 3) : ContinuousOn (fun ξ => top e₀ ξ j) (Icc (u e₀) (X e₀)) := by
    apply ((hreg e₀ j).continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun ξ hξ => ⟨(hgeom e₀).1.le,le_rfl,hξ.1,hξ.2⟩)).congr
    intro ξ hξ
    exact (htrace e₀ j ξ hξ).symm
  have hbaseCentre : ∀ p ∈ D e₀ ∩ centerLine,
      f e₀ 1 p = 0 ∧ partialV (D e₀) (f e₀ 1) p = 1/2 ∧
        f e₀ 0 p = 1 ∧ f e₀ 2 p = datum e₀ p.1 := by
    rintro ⟨t,v⟩ ⟨hp,he⟩
    have ht : t=v := he
    subst v
    exact hcentre e₀ t ⟨hp.1,hp.2.1⟩
  have hcompact (σ : ℕ → ℕ) (hσ : StrictMono σ) := bnc05_classK_compactness
    (hgeom e₀).1 (hgeom e₀).2 hC hm hc (fun n => hgeom (e (σ n)))
    (hlu.comp hσ.tendsto_atTop) (hlX.comp hσ.tendsto_atTop)
    (fun n => hreg (e (σ n))) (fun n => hbound (e (σ n)))
    (fun n => GtMisc.gt19_solution_two (hsol (e (σ n))))
    (fun n => hlower (e (σ n))) (fun n => hcentre (e (σ n)))
    (fun t ht => (hdata t ht).comp hσ.tendsto_atTop) hdatum.continuousOn
    (fun n => htrace (e (σ n)))
    (fun j ξ hξ => (htop j ξ hξ).comp hσ.tendsto_atTop) htopCont
  have hwhole := (bnc06_of_classK_compactness (D := fun n => D (e n))
    (f := fun n => f (e n)) (C := C) (m := m)
    hΛ (hgeom e₀).1 hneg (hgeom e₀).2 hc hdatum
    (GtMisc.gt19_solution_two (hsol e₀))
    (fun p hp => hc.trans_le (hlower e₀ p hp).2) hbaseCentre (htrace e₀) hcompact).2
  have hcone (i : E) (ξ : ℝ) (hξ : ξ ∈ Icc a (X i)) : (a,ξ) ∈ D i :=
    ⟨le_rfl,(hgeom i).1.le,hξ.1,hξ.2⟩
  have hslope (i : E) (ξ : ℝ) (hξ : ξ ∈ Icc a (X i)) :
      c ≤ partialV (D i) (f i 1) (a,ξ) ∧ |partialV (D i) (f i 1) (a,ξ)| ≤ C := by
    refine ⟨(hlower i (a,ξ) (hcone i ξ hξ)).2,?_⟩
    simpa [Loc4b.pd] using ((hbound i 1).pd_zero false).zero (a,ξ) (hcone i ξ hξ)
  have haX (i : E) : a < X i := (hgeom i).1.trans (hgeom i).2
  have hCpos : 0 < C := by
    have hh := hslope e₀ a ⟨le_rfl,(haX e₀).le⟩
    exact hc.trans_le (hh.1.trans ((le_abs_self _).trans hh.2))
  have hlimit (j : Fin 3) (b : ℝ) (hb : b < X e₀) (k : ℕ) (hk : k ≤ 2) :
      TendstoUniformlyOn (fun n => ((partialV (D (e n)))^[k] (f (e n) j)))
        ((partialV (D e₀))^[k] (f e₀ j)) atTop ({a} ×ˢ Icc a b) := by
    have hs : ({a} ×ˢ Icc a b) ⊆ bnc05OpenPolygon a (u e₀) (X e₀) := by
      rintro ⟨v,ξ⟩ ⟨he,hξ⟩
      have hv : v=a := he
      subst v
      exact ⟨le_rfl,(hgeom e₀).1,hξ.1,hξ.2.trans_lt hb⟩
    have hl := hwhole _ (isCompact_singleton.prod isCompact_Icc) hs j
    rcases (show k=0 ∨ k=1 ∨ k=2 by omega) with rfl | rfl | rfl
    · simpa [bnc05Jet] using bnc05_jet_coordinate_limit hl 0
    · simpa [bnc05Jet] using bnc05_jet_coordinate_limit hl 2
    · simpa [bnc05Jet,Function.iterate_succ_apply] using bnc05_jet_coordinate_limit hl 6
  obtain ⟨_,_,_,_,_,_,hData⟩ := bnc07_data_of_spacetime hrIn hμ hc hCpos haX hU hcone
    (fun i => (hsol i).2.2.2.1) (fun i => (hsol i).2.2.2.2.1)
    (fun i => (hcentre i a ⟨le_rfl,(hgeom i).1.le⟩).1)
    hslope hmargin hlX (hlimit 1) (hlimit 2)
  exact hData

end CriticalCollapse.BnChainD
