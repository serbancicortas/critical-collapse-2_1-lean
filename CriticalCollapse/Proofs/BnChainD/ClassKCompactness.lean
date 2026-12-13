module

public import CriticalCollapse.Proofs.BnChainD.CompactModel
public import CriticalCollapse.Proofs.BnChainD.ClassKExtension
public import CriticalCollapse.Proofs.BnChainD.FrechetJets
public import CriticalCollapse.Proofs.BnChainD.TraceFromFields
public import CriticalCollapse.Proofs.BnChainD.JetCongruence

@[expose] public section

set_option autoImplicit false

namespace CriticalCollapse.BnChainD

open Set Filter Topology Bnc181 GtCt14

/-- Graph nodes BNC-05 and BN-19/route-c21: the COMPLETE analytic class-K compactness route, with
one subsequence and one actual limit triple on the closed polygon.
Compact C2 convergence, actual C2,1 boundary regularity, all five model
equations, both positive lower bounds, all centre conditions INCLUDING
the vertex, and the prescribed closed top trace use the SAME witnesses.
No extracted limit, extension, trace identity or uniform-continuity
input is assumed. Applying the argument to the full family requires a separate step. -/
theorem bnc05_classK_compactness {a u X Λ C m c : ℝ}
    (hu : a < u) (hX : u < X) (hC : 0 ≤ C) (hm : 0 < m) (hc : 0 < c)
    {un Xn : ℕ → ℝ} (hgeom : ∀ n, a < un n ∧ un n < Xn n)
    (hlu : Tendsto un atTop (𝓝 u)) (hlX : Tendsto Xn atTop (𝓝 X))
    {f : ℕ → Fin 3 → ℝ × ℝ → ℝ} {dn : ℕ → ℝ → ℝ} {datum : ℝ → ℝ}
    {top : ℕ → ℝ → Fin 3 → ℝ} {top₀ : ℝ → Fin 3 → ℝ}
    (hreg : ∀ n j, ContDiffOn ℝ 3 (f n j) (bnc04Domain a (un n) (Xn n)))
    (hbound : ∀ n j, JetDist 3 (bnc04Domain a (un n) (Xn n)) (f n j) (fun _ => 0) C)
    (hsol : ∀ n, IsDoubleNullSolution 2 Λ (bnc04Domain a (un n) (Xn n)) (f n 0) (f n 1) (f n 2))
    (hlower : ∀ n, ∀ p ∈ bnc04Domain a (un n) (Xn n),
      m ≤ f n 0 p ∧ c ≤ partialV (bnc04Domain a (un n) (Xn n)) (f n 1) p)
    (hcentre : ∀ n, ∀ t ∈ Icc a (un n),
      f n 1 (t,t) = 0 ∧ partialV (bnc04Domain a (un n) (Xn n)) (f n 1) (t,t) = 1/2 ∧
      f n 0 (t,t) = 1 ∧ f n 2 (t,t) = dn n t)
    (hdata : ∀ t ∈ Ico a u, Tendsto (fun n => dn n t) atTop (𝓝 (datum t)))
    (hdatum : ContinuousOn datum (Icc a u))
    (htrace : ∀ n j, ∀ ξ ∈ Icc (un n) (Xn n), f n j (un n,ξ) = top n ξ j)
    (htop : ∀ j, ∀ ξ ∈ Ioo u X, Tendsto (fun n => top n ξ j) atTop (𝓝 (top₀ ξ j)))
    (htop₀ : ∀ j, ContinuousOn (fun ξ => top₀ ξ j) (Icc u X)) :
    ∃ (σ : ℕ → ℕ) (g : Fin 3 → ℝ × ℝ → ℝ), StrictMono σ ∧
      IsDoubleNullSolution 2 Λ (bnc04Domain a u X) (g 0) (g 1) (g 2) ∧
      (∀ j, ContDiffOn ℝ 2 (g j) (bnc04Domain a u X)) ∧
      (∀ Q : Set (ℝ × ℝ), IsCompact Q → Q ⊆ bnc05OpenPolygon a u X →
        ∀ j, TendstoUniformlyOn
          (fun n p => bnc05Jet (bnc04Domain a (un (σ n)) (Xn (σ n))) (f (σ n) j) p)
          (bnc05Jet (bnc04Domain a u X) (g j)) atTop Q) ∧
      (∀ j, ∀ p ∈ bnc04Domain a u X, ‖bnc05Jet (bnc04Domain a u X) (g j) p‖ ≤ C) ∧
      (∀ j, LipschitzOnWith (4*⟨2*C,by positivity⟩)
        (iteratedFDerivWithin ℝ 2 (g j) (bnc04Domain a u X)) (bnc04Domain a u X)) ∧
      (∀ p ∈ bnc04Domain a u X,
        m ≤ g 0 p ∧ c ≤ partialV (bnc04Domain a u X) (g 1) p) ∧
      (∀ p ∈ bnc04Domain a u X ∩ centerLine,
        g 1 p = 0 ∧ partialV (bnc04Domain a u X) (g 1) p = 1/2 ∧
        g 0 p = 1 ∧ g 2 p = datum p.1) ∧
      ∀ j, ∀ ξ ∈ Icc u X, g j (u,ξ) = top₀ ξ j := by
  let S := bnc05OpenPolygon a u X
  let T := bnc04Domain a u X
  obtain ⟨σ,g,hσ,hmodel,hlim,hsize,hlip,hlowerg,hcentreg⟩ :=
    bnc05_compact_model_limit hu hX hC hm hgeom hlu hlX hreg hbound hsol hlower hcentre hdata
  have hg (j : Fin 3) : ContDiffOn ℝ 2 (g j) S := by
    fin_cases j
    · exact hmodel.2.2.1
    · exact hmodel.2.2.2.1.of_le (by norm_num)
    · exact hmodel.2.2.2.2.1
  have huc (j : Fin 3) := bnc05_frechet_jets_lipschitz
    (bnc05_open_polygon_uniqueDiff hu hX).2 (hg j) (hlip j)
  obtain ⟨g',he,hg',_,hmodel',hcentre',hloΩ',hlor',hlip'⟩ :=
    bnc05_classK_extension hu hX hm hc hmodel
      (fun j => ⟨(huc j).1,(huc j).2.1⟩) (fun j => (huc j).2.2)
      (fun p hp => (hlowerg p hp).1) (fun p hp => (hlowerg p hp).2) hdatum hcentreg
  have hsT : S ⊆ T := fun p hp => ⟨hp.1,hp.2.1.le,hp.2.2.1,hp.2.2.2.le⟩
  have hjet (j : Fin 3) (p : ℝ × ℝ) (hp : p ∈ S) :
      bnc05Jet S (g j) p = bnc05Jet T (g' j) p :=
    (bnc05_jet_congr (he j) hp).symm.trans
      (bnc05_jet_subset hsT (bnc05_open_polygon_uniqueDiff hu hX).2
        (Cext206.bn17_uniqueDiff hu hX) (hg' j) hp)
  have hsize' (j : Fin 3) (p : ℝ × ℝ) (hp : p ∈ T) : ‖bnc05Jet T (g' j) p‖ ≤ C := by
    have hcont := (bnc05_jet_continuous (Cext206.bn17_uniqueDiff hu hX) (hg' j)).norm
    have hTs : T ⊆ closure S := by rw [(bnc05_polygon_dense hu hX).2]
    apply ContinuousWithinAt.closure_le (hTs hp) ((hcont p hp).mono hsT) continuousWithinAt_const
    intro q hq
    rw [← hjet j q hq]
    exact hsize j q hq
  have hlim' (Q : Set (ℝ × ℝ)) (hQ : IsCompact Q) (hQS : Q ⊆ S) (j : Fin 3) :
      TendstoUniformlyOn
        (fun n p => bnc05Jet (bnc04Domain a (un (σ n)) (Xn (σ n))) (f (σ n) j) p)
        (bnc05Jet T (g' j)) atTop Q :=
    (hlim Q hQ hQS j).congr_right (fun p hp => hjet j p (hQS hp))
  have hvalue (j : Fin 3) (p : ℝ × ℝ) (hp : p ∈ S) :
      Tendsto (fun n => f (σ n) j p) atTop (𝓝 (g' j p)) := by
    have hh := (continuous_apply (0 : Fin 7)).tendsto _ |>.comp
      ((hlim' {p} isCompact_singleton (singleton_subset_iff.mpr hp) j).tendsto_at (mem_singleton p))
    simpa [bnc05Jet,Function.comp_def] using hh
  have hUbound (n : ℕ) (j : Fin 3) (p : ℝ × ℝ)
      (hp : p ∈ bnc04Domain a (un n) (Xn n)) :
      |partialU (bnc04Domain a (un n) (Xn n)) (f n j) p| ≤ C := by
    simpa [Loc4b.pd] using ((hbound n j).pd_zero true).zero p hp
  have htr := bnc05_trace_of_ambient_fields hu hX (hlu.comp hσ.tendsto_atTop)
    (hlX.comp hσ.tendsto_atTop) (fun n j => (hreg (σ n) j).of_le (by norm_num))
    (fun j => (hg' j).continuousOn) (fun n => hUbound (σ n)) (fun n => htrace (σ n))
    hvalue (fun j ξ hξ => (htop j ξ hξ).comp hσ.tendsto_atTop) htop₀
  exact ⟨σ,g',hσ,hmodel',hg',hlim',hsize',hlip',fun p hp => ⟨hloΩ' p hp,hlor' p hp⟩,hcentre',htr.2⟩

end CriticalCollapse.BnChainD
