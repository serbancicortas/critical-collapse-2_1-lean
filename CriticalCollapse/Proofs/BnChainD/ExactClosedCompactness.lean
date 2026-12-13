module

public import CriticalCollapse.Proofs.BnChainD.ExactCompactnessBound
public import CriticalCollapse.Proofs.BnChainD.ClassKCompactness

@[expose] public section
set_option autoImplicit false
namespace CriticalCollapse.BnChainD
open Set Filter Topology Bnc181 GtCt14 GGGou2 YClass

/-- Graph nodes BNC-05 and BN-19/route-c21.
The closed class-K limit, its centre and top traces, and convergence on
compacts use one subsequence and one limit triple. The original BN-05f
constant controls every ordered second coordinate partial on the closed
polygon, including the vertex. -/
theorem bnc05_closed_compactness_of_bn05f {J : Set ℝ} {a u X Λ H : ℝ}
    {Htilde : ℝ → ℝ} {chart inverse : ℝ → ℝ → ℝ}
    {εn : ℕ → ℝ} {uε Xε : ℝ → ℝ} {f : ℝ → Fin 3 → ℝ × ℝ → ℝ}
    {dn : ℕ → ℝ → ℝ} {datum : ℝ → ℝ}
    {top : ℝ → ℝ → Fin 3 → ℝ} {top₀ : ℝ → Fin 3 → ℝ}
    (hu : a < u) (hX : u < X)
    (hmem : ∀ n, εn n ∈ J)
    (hgeom : ∀ ε ∈ J, a < uε ε ∧ uε ε < Xε ε)
    (hlu : Tendsto (fun n => uε (εn n)) atTop (𝓝 u))
    (hlX : Tendsto (fun n => Xε (εn n)) atTop (𝓝 X))
    (hsol : ∀ ε ∈ J,
      IsDoubleNullSolution 3 Λ (bnc04Domain a (uε ε) (Xε ε)) (f ε 0) (f ε 1) (f ε 2))
    (hBn05f : ∃ B > 0,
      (∀ ε ∈ J, ∀ p ∈ bnc04Domain a (uε ε) (Xε ε),
        (∑ i ∈ Finset.range 4, ∑ j ∈ Finset.range (4-i),
          (|((partialU (bnc04Domain a (uε ε) (Xε ε)))^[i]
            ((partialV (bnc04Domain a (uε ε) (Xε ε)))^[j] (f ε 0))) p|+
           |((partialU (bnc04Domain a (uε ε) (Xε ε)))^[i]
            ((partialV (bnc04Domain a (uε ε) (Xε ε)))^[j] (f ε 1))) p|+
           |((partialU (bnc04Domain a (uε ε) (Xε ε)))^[i]
            ((partialV (bnc04Domain a (uε ε) (Xε ε)))^[j] (f ε 2))) p|)) ≤ B ∧
        B⁻¹ ≤ f ε 0 p ∧ B⁻¹ ≤ partialV (bnc04Domain a (uε ε) (Xε ε)) (f ε 1) p) ∧
      ∀ ε ∈ J, ckNorm 4 H (chart ε)+ckNorm 4 (Htilde ε) (inverse ε) ≤ B)
    (hcentre : ∀ n, ∀ t ∈ Icc a (uε (εn n)),
      f (εn n) 1 (t,t)=0 ∧
      partialV (bnc04Domain a (uε (εn n)) (Xε (εn n))) (f (εn n) 1) (t,t)=1/2 ∧
      f (εn n) 0 (t,t)=1 ∧ f (εn n) 2 (t,t)=dn n t)
    (hdata : ∀ t ∈ Ico a u, Tendsto (fun n => dn n t) atTop (𝓝 (datum t)))
    (hdatum : ContinuousOn datum (Icc a u))
    (htrace : ∀ n j, ∀ ξ ∈ Icc (uε (εn n)) (Xε (εn n)),
      f (εn n) j (uε (εn n),ξ)=top (εn n) ξ j)
    (htop : ∀ j, ∀ ξ ∈ Ioo u X, Tendsto (fun n => top (εn n) ξ j) atTop (𝓝 (top₀ ξ j)))
    (htop₀ : ∀ j, ContinuousOn (fun ξ => top₀ ξ j) (Icc u X)) :
    (∀ Q : Set (ℝ × ℝ), IsCompact Q → Q ⊆ bnc05OpenPolygon a u X →
      ∀ᶠ n in atTop, Q ⊆ bnc04Domain a (uε (εn n)) (Xε (εn n))) ∧
    ∃ B > 0, ∃ (σ : ℕ → ℕ) (g : Fin 3 → ℝ × ℝ → ℝ), StrictMono σ ∧
      IsDoubleNullSolution 2 Λ (bnc04Domain a u X) (g 0) (g 1) (g 2) ∧
      (∀ j, ContDiffOn ℝ 2 (g j) (bnc04Domain a u X)) ∧
      (∀ Q : Set (ℝ × ℝ), IsCompact Q → Q ⊆ bnc05OpenPolygon a u X →
        ∀ j, TendstoUniformlyOn
          (fun n p => bnc05Jet (bnc04Domain a (uε (εn (σ n))) (Xε (εn (σ n)))) (f (εn (σ n)) j) p)
          (bnc05Jet (bnc04Domain a u X) (g j)) atTop Q) ∧
      (∀ j (w : List Bool), w.length = 2 →
        LipschitzOnWith B.toNNReal (wordPartial (bnc04Domain a u X) w (g j))
          (bnc04Domain a u X)) ∧
      (∀ p ∈ bnc04Domain a u X,
        B⁻¹ ≤ g 0 p ∧ B⁻¹ ≤ partialV (bnc04Domain a u X) (g 1) p) ∧
      (∀ p ∈ bnc04Domain a u X ∩ centerLine,
        g 1 p=0 ∧ partialV (bnc04Domain a u X) (g 1) p=1/2 ∧
        g 0 p=1 ∧ g 2 p=datum p.1) ∧
      ∀ j, ∀ ξ ∈ Icc u X, g j (u,ξ)=top₀ ξ j := by
  let S := bnc05OpenPolygon a u X
  let T := bnc04Domain a u X
  let D (n : ℕ) := bnc04Domain a (uε (εn n)) (Xε (εn n))
  let F (n : ℕ) := f (εn n)
  have hcontain (Q : Set (ℝ × ℝ)) (hQ : IsCompact Q) (hQS : Q ⊆ S) :
      ∀ᶠ n in atTop, Q ⊆ D n := bnc05_compact_eventually_in_polygons hlu hlX hQ hQS
  have hreg (n : ℕ) (j : Fin 3) : ContDiffOn ℝ 3 (F n j) (D n) := by
    have hs := hsol _ (hmem n)
    fin_cases j
    · exact hs.2.2.1
    · exact hs.2.2.2.1.of_le (by norm_num)
    · exact hs.2.2.2.2.1
  have hEstimate := hBn05f
  obtain ⟨A,hA,hsum,_⟩ := hEstimate
  have hbound (n : ℕ) (j : Fin 3) : JetDist 3 (D n) (F n j) (fun _ => 0) A := by
    obtain ⟨hΩ,hr,hφ⟩ := bnc05_jetDist_of_canonical_sum (hsol _ (hmem n)).2.1
      (Cext206.bn17_mem_closure_interior (hgeom _ (hmem n)).1 (hgeom _ (hmem n)).2)
      (hreg n 0) (hreg n 1) (hreg n 2) (fun p hp => (hsum _ (hmem n) p hp).1)
    fin_cases j
    · exact hΩ
    · exact hr
    · exact hφ
  obtain ⟨_,B,hB,σ,g,hσ,hmodel,hlim,hexact,hlower,hcentre_g⟩ :=
    bnc05_compactness_of_bn05f hu hX hmem hgeom hlu hlX hsol hBn05f hcentre hdata
  have hpoint (j : Fin 3) (p : ℝ × ℝ) (hp : p ∈ S) :
      Tendsto (fun n => bnc05Jet (D (σ n)) (F (σ n) j) p) atTop
        (𝓝 (bnc05Jet S (g j) p)) :=
    (hlim {p} isCompact_singleton (singleton_subset_iff.mpr hp) j).tendsto_at (mem_singleton p)
  have hlip (j : Fin 3) : LipschitzOnWith ⟨2*A,by positivity⟩ (bnc05Jet S (g j)) S := by
    apply LipschitzOnWith.of_dist_le_mul
    intro p hp q hq
    apply le_of_tendsto ((hpoint j p hp).dist (hpoint j q hq))
    have hpq : ({p,q} : Set (ℝ × ℝ)) ⊆ S :=
      insert_subset hp (singleton_subset_iff.mpr hq)
    filter_upwards [hσ.tendsto_atTop.eventually (hcontain _ (isCompact_singleton.insert p) hpq)]
      with n hn
    exact (bnc05_finite_jet_bounds (Cext206.bn17_convex a _ _) (hsol _ (hmem (σ n))).2.1
      hA.le (hreg (σ n) j) (hbound (σ n) j)).2.2 p (hn (by simp)) q (hn (by simp))
  have hS := (bnc05_open_polygon_uniqueDiff hu hX).2
  have hT := Cext206.bn17_uniqueDiff hu hX
  have hg (j : Fin 3) : ContDiffOn ℝ 2 (g j) S := by
    fin_cases j
    · exact hmodel.2.2.1
    · exact hmodel.2.2.2.1.of_le (by norm_num)
    · exact hmodel.2.2.2.2.1
  have huc (j : Fin 3) := bnc05_frechet_jets_lipschitz hS (hg j) (hlip j)
  obtain ⟨G,he,hG,_,hmodelG,hcentreG,hlowΩ,hlowr,_⟩ :=
    bnc05_classK_extension hu hX (inv_pos.mpr hB) (inv_pos.mpr hB) hmodel
      (fun j => ⟨(huc j).1,(huc j).2.1⟩) (fun j => (huc j).2.2)
      (fun p hp => (hlower p hp).1) (fun p hp => (hlower p hp).2) hdatum hcentre_g
  have hsT : S ⊆ T := fun p hp => ⟨hp.1,hp.2.1.le,hp.2.2.1,hp.2.2.2.le⟩
  have hjet (j : Fin 3) (p : ℝ × ℝ) (hp : p ∈ S) :
      bnc05Jet S (g j) p = bnc05Jet T (G j) p :=
    (bnc05_jet_congr (he j) hp).symm.trans (bnc05_jet_subset hsT hS hT (hG j) hp)
  have hU (n : ℕ) (j : Fin 3) (p : ℝ × ℝ) (hp : p ∈ D n) :
      |partialU (D n) (F n j) p| ≤ A := by
    simpa [Loc4b.pd] using ((hbound n j).pd_zero true).zero p hp
  have hv (j : Fin 3) (p : ℝ × ℝ) (hp : p ∈ S) :
      Tendsto (fun n => F (σ n) j p) atTop (𝓝 (G j p)) := by
    have hvalue := ((continuous_apply (0 : Fin 7)).tendsto _).comp (hpoint j p hp)
    simpa [bnc05Jet,Function.comp_def,he j hp] using hvalue
  have htr := bnc05_trace_of_ambient_fields hu hX (hlu.comp hσ.tendsto_atTop)
    (hlX.comp hσ.tendsto_atTop) (fun n j => (hreg (σ n) j).of_le (by norm_num))
    (fun j => (hG j).continuousOn) (fun n => hU (σ n)) (fun n => htrace (σ n)) hv
    (fun j x hx => (htop j x hx).comp hσ.tendsto_atTop) htop₀
  refine ⟨hcontain,B,hB,σ,G,hσ,hmodelG,hG,?_,?_,fun p hp => ⟨hlowΩ p hp,hlowr p hp⟩,
    hcentreG,htr.2⟩
  · intro Q hQ hQS j
    exact (hlim Q hQ hQS j).congr_right (fun p hp => hjet j p (hQS hp))
  · intro j w hw
    exact bnc05_exact_second_partial_on_closure hu hX (he j) (hG j) w hw (hexact j w hw)

end CriticalCollapse.BnChainD
