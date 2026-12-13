module

public import CriticalCollapse.Proofs.BnChainD.CompactnessExtension
public import CriticalCollapse.Section3.PhiCenterLog

@[expose] public section

set_option autoImplicit false

namespace CriticalCollapse.FrontierBNC

open Set Filter Topology Elem Bnc181 BnChainD GGGou2

/-- The coordinate second-jet estimates give a Lipschitz bound for
the combined jet on the bounded convex polygon. -/
private theorem finiteJet_lipschitz_of_second {a u X : ℝ} (hu : a < u) (hX : u < X)
    {f : ℝ × ℝ → ℝ} {L : NNReal}
    (hf : ContDiffOn ℝ 2 f (bnc05OpenPolygon a u X))
    (hL : ∀ w : List Bool, w.length = 2 → LipschitzOnWith L
      (wordPartial (bnc05OpenPolygon a u X) w f) (bnc05OpenPolygon a u X)) :
    ∃ K : NNReal, LipschitzOnWith K (bnc05Jet (bnc05OpenPolygon a u X) f)
      (bnc05OpenPolygon a u X) := by
  let S := bnc05OpenPolygon a u X
  let p₀ := (a,a)
  have hp₀ : p₀ ∈ S := ⟨le_rfl,hu,le_rfl,hu.trans hX⟩
  have hS := (bnc05_open_polygon_uniqueDiff hu hX).2
  have hconv := (bnc05_polygon_dense hu hX).1
  have hsub : S ⊆ bnc04Domain a u X :=
    fun _ hp => ⟨hp.1,hp.2.1.le,hp.2.2.1,hp.2.2.2.le⟩
  obtain ⟨R,hR⟩ := (Metric.isBounded_iff_subset_closedBall p₀).mp
    ((bnc05_polygon_compact a u X).isBounded.subset hsub)
  let distanceBound : NNReal := R.toNNReal
  have hdist (p : ℝ × ℝ) (hp : p ∈ S) : dist p p₀ ≤ (distanceBound : ℝ) :=
    (Metric.mem_closedBall.mp (hR hp)).trans (Real.le_coe_toNNReal R)
  have bound (g : ℝ × ℝ → ℝ) {A : NNReal} (hg : LipschitzOnWith A g S)
      (p : ℝ × ℝ) (hp : p ∈ S) :
      |g p| ≤ (A * distanceBound + ‖g p₀‖₊ : NNReal) := by
    have hd := (hg.dist_le_mul p hp p₀ hp₀).trans
      (mul_le_mul_of_nonneg_left (hdist p hp) A.coe_nonneg)
    rw [Real.dist_eq] at hd
    calc
      |g p| = |(g p-g p₀)+g p₀| := by
        congr 1
        ring
      _ ≤ |g p-g p₀|+|g p₀| := abs_add_le _ _
      _ ≤ (A * distanceBound + ‖g p₀‖₊ : NNReal) := by
        simpa only [NNReal.coe_add,NNReal.coe_mul,coe_nnnorm,Real.norm_eq_abs] using
          add_le_add_left hd |g p₀|
  have lip (g : ℝ × ℝ → ℝ) (hg : ContDiffOn ℝ 1 g S) {A B : NNReal}
      (hU : ∀ p ∈ S, |partialU S g p| ≤ A)
      (hV : ∀ p ∈ S, |partialV S g p| ≤ B) :
      LipschitzOnWith (2*max A B) g S := by
    apply hconv.lipschitzOnWith_of_nnnorm_fderivWithin_le (hg.differentiableOn one_ne_zero)
    intro p hp
    change ‖fderivWithin ℝ g S p‖ ≤ ((2*max A B : NNReal) : ℝ)
    rw [← CextO.derivativeFromPartials_eq]
    simpa only [NNReal.coe_mul,NNReal.coe_ofNat] using
      CextO.norm_derivativeFromPartials_le (NNReal.coe_nonneg (max A B))
        ((hU p hp).trans (by exact_mod_cast le_max_left A B))
        ((hV p hp).trans (by exact_mod_cast le_max_right A B))
  have hUU := hL [true,true] rfl
  have hUV := hL [true,false] rfl
  have hVU := hL [false,true] rfl
  have hVV := hL [false,false] rfl
  obtain ⟨K₁,hU⟩ : ∃ K, LipschitzOnWith K (partialU S f) S :=
    ⟨_, lip _ (Calc.contDiffOn_partialU hS hf) (bound _ hUU) (bound _ hVU)⟩
  obtain ⟨K₂,hV⟩ : ∃ K, LipschitzOnWith K (partialV S f) S :=
    ⟨_, lip _ (Calc.contDiffOn_partialV hS hf) (bound _ hUV) (bound _ hVV)⟩
  obtain ⟨K₀,h0⟩ : ∃ K, LipschitzOnWith K f S :=
    ⟨_, lip _ (hf.of_le (by norm_num)) (bound _ hU) (bound _ hV)⟩
  let K := max L (max K₀ (max K₁ K₂))
  refine ⟨K,LipschitzOnWith.of_dist_le_mul ?_⟩
  intro p hp q hq
  apply (dist_pi_le_iff (by positivity : 0 ≤ (K:ℝ)*dist p q)).mpr
  intro j
  have liftBound {A : NNReal} (hA : A ≤ K) {g : ℝ × ℝ → ℝ}
      (hg : LipschitzOnWith A g S) : dist (g p) (g q) ≤ (K:ℝ)*dist p q :=
    (hg.weaken hA).dist_le_mul p hp q hq
  have hLK : L ≤ K := le_max_left _ _
  fin_cases j
  · exact liftBound ((le_max_left _ _).trans (le_max_right _ _)) h0
  · exact liftBound ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) hU
  · exact liftBound ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) hV
  · exact liftBound hLK hUU
  · exact liftBound hLK hVU
  · exact liftBound hLK hUV
  · exact liftBound hLK hVV

/-- BNC-05#extension for any limit from the compactness step. The
extended derivatives agree on the open polygon and retain the same
coordinate Lipschitz constant through the corner. -/
theorem bnc05Extension
    (n : ℕ) {a X Λ ε₀ B : ℝ}
    (hε₀ : 0 < ε₀) (ha : a < uEps ε₀) (hX : uEps ε₀ < X) (hB : 0 < B)
    {f : Fin 3 → ℝ × ℝ → ℝ} :
    let u := uEps ε₀
    let datum := fun t => (1-ε₀)*phiCenterLog (b0c n) t
    let S := bnc05OpenPolygon a u X
    let K := bnc04Domain a u X
    IsDoubleNullSolution 2 Λ S (f 0) (f 1) (f 2) →
    (∀ j (w : List Bool), w.length = 2 →
      LipschitzOnWith B.toNNReal (wordPartial S w (f j)) S) →
    (∀ p ∈ S, B⁻¹ ≤ f 0 p ∧ B⁻¹ ≤ partialV S (f 1) p) →
    (∀ t ∈ Ico a u, f 1 (t,t)=0 ∧ partialV S (f 1) (t,t)=1/2 ∧
      f 0 (t,t)=1 ∧ f 2 (t,t)=datum t) →
    ∃ g : Fin 3 → ℝ × ℝ → ℝ,
      (∀ j, EqOn (g j) (f j) S) ∧
      (∀ j k, k ≤ 2 → EqOn (iteratedFDerivWithin ℝ k (g j) K)
        (iteratedFDerivWithin ℝ k (f j) S) S) ∧
      IsDoubleNullSolution 2 Λ K (g 0) (g 1) (g 2) ∧
      (∀ j, ContDiffOn ℝ 2 (g j) K) ∧
      (∀ j, ∃ L : NNReal, LipschitzOnWith L (iteratedFDerivWithin ℝ 2 (g j) K) K) ∧
      (∀ j (w : List Bool), w.length = 2 → LipschitzOnWith B.toNNReal (wordPartial K w (g j)) K) ∧
      (∀ p ∈ K, B⁻¹ ≤ g 0 p ∧ B⁻¹ ≤ partialV K (g 1) p) ∧
      ∀ p ∈ K ∩ centerLine, g 1 p=0 ∧ partialV K (g 1) p=1/2 ∧
        g 0 p=1 ∧ g 2 p=datum p.1 := by
  intro u datum S K hmodel hsecond hlower hcentre
  have hdatum : ContinuousOn datum (Icc a u) :=
    continuousOn_const.mul (continuousOn_const.mul
      (continuousOn_id.neg.log fun t ht => (neg_pos.mpr (ht.2.trans_lt (uEps_neg hε₀))).ne'))
  have hg (j : Fin 3) : ContDiffOn ℝ 2 (f j) S := by
    fin_cases j
    · exact hmodel.2.2.1
    · exact hmodel.2.2.2.1.of_le (by norm_num)
    · exact hmodel.2.2.2.2.1
  choose A hA using fun j => finiteJet_lipschitz_of_second ha hX (hg j) (hsecond j)
  let L := Finset.univ.sup A
  have hjet (j : Fin 3) := bnc05_frechet_jets_lipschitz
    (bnc05_open_polygon_uniqueDiff ha hX).2 (hg j)
    ((hA j).weaken (Finset.le_sup (f := A) (Finset.mem_univ j) : A j ≤ L))
  obtain ⟨g,he,hreg,hagree,hmodelG,hcentreG,hlowΩ,hlowr,hlip⟩ :=
    bnc05_classK_extension ha hX (inv_pos.mpr hB) (inv_pos.mpr hB) hmodel
      (fun j => ⟨(hjet j).1,(hjet j).2.1⟩) (fun j => (hjet j).2.2)
      (fun p hp => (hlower p hp).1) (fun p hp => (hlower p hp).2) hdatum hcentre
  exact ⟨g,he,hagree,hmodelG,hreg,fun j => ⟨4*L,hlip j⟩,
    fun j w hw => bnc05_exact_second_partial_on_closure ha hX (he j) (hreg j) w hw
      (hsecond j w hw),
    fun p hp => ⟨hlowΩ p hp,hlowr p hp⟩,hcentreG⟩

end CriticalCollapse.FrontierBNC
