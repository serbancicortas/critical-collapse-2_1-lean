module

public import CriticalCollapse.Proofs.BnChainD.ExactCompactnessBound
public import CriticalCollapse.Proofs.BnChainD.ClassKExtension
public import CriticalCollapse.Proofs.Elem.BN01

@[expose] public section
set_option autoImplicit false

namespace CriticalCollapse.BnChainD

open Set Filter Topology Bnc181 GGGou2

/--. On the bounded convex retained polygon,
the coordinate second-jet Lipschitz estimates bound the lower jets
by integration from the initial vertex. -/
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

/-- Graph node BNC-05#extension.
The full compactness conclusion supplies one limit triple. Its
coordinate C2,1 estimates imply uniform continuity of the lower
jets on the bounded polygon. The same triple extends to the closed
carrier, retaining the exact second-partial Lipschitz constant, the
equations, the centre data including the vertex, and the convergence
on compact subsets. -/
theorem bnc05_extension_of_compactness {n : ℕ} {a X Λ ε₀ : ℝ}
    {D : ℕ → Set (ℝ × ℝ)} {f : ℕ → Fin 3 → ℝ × ℝ → ℝ}
    (hε₀ : 0 < ε₀) (hu : a < Elem.uEps ε₀) (hX : Elem.uEps ε₀ < X)
    (hBnc05Compactness :
      let u := Elem.uEps ε₀
      let datum := fun t : ℝ => (1-ε₀)*(-Elem.b0c n*Real.log (-t))
      let S := bnc05OpenPolygon a u X
      (∀ Q : Set (ℝ × ℝ), IsCompact Q → Q ⊆ S → ∀ᶠ n in atTop, Q ⊆ D n) ∧
      ∃ B > 0, ∃ (σ : ℕ → ℕ) (g : Fin 3 → ℝ × ℝ → ℝ), StrictMono σ ∧
        IsDoubleNullSolution 2 Λ S (g 0) (g 1) (g 2) ∧
        (∀ Q : Set (ℝ × ℝ), IsCompact Q → Q ⊆ S →
          ∀ j, TendstoUniformlyOn (fun n => bnc05Jet (D (σ n)) (f (σ n) j))
            (bnc05Jet S (g j)) atTop Q) ∧
        (∀ j (w : List Bool), w.length = 2 →
          LipschitzOnWith B.toNNReal (wordPartial S w (g j)) S) ∧
        (∀ p ∈ S, B⁻¹ ≤ g 0 p ∧ B⁻¹ ≤ partialV S (g 1) p) ∧
        ∀ t ∈ Ico a u, g 1 (t,t)=0 ∧ partialV S (g 1) (t,t)=1/2 ∧
          g 0 (t,t)=1 ∧ g 2 (t,t)=datum t) :
    let u := Elem.uEps ε₀
    let datum := fun t : ℝ => (1-ε₀)*(-Elem.b0c n*Real.log (-t))
    let S := bnc05OpenPolygon a u X
    let T := bnc04Domain a u X
    ∃ B > 0, ∃ (σ : ℕ → ℕ) (g G : Fin 3 → ℝ × ℝ → ℝ), StrictMono σ ∧
      (∀ j, EqOn (G j) (g j) S) ∧
      (∀ j, ∀ k ≤ 2, EqOn (iteratedFDerivWithin ℝ k (G j) T)
        (iteratedFDerivWithin ℝ k (g j) S) S) ∧
      (∀ j, ContDiffOn ℝ 2 (G j) T) ∧
      IsDoubleNullSolution 2 Λ T (G 0) (G 1) (G 2) ∧
      (∀ Q : Set (ℝ × ℝ), IsCompact Q → Q ⊆ S →
        ∀ j, TendstoUniformlyOn (fun n => bnc05Jet (D (σ n)) (f (σ n) j))
          (bnc05Jet T (G j)) atTop Q) ∧
      (∀ j (w : List Bool), w.length = 2 →
        LipschitzOnWith B.toNNReal (wordPartial T w (G j)) T) ∧
      (∀ j, ∃ L : NNReal, LipschitzOnWith L (iteratedFDerivWithin ℝ 2 (G j) T) T) ∧
      (∀ p ∈ T, B⁻¹ ≤ G 0 p ∧ B⁻¹ ≤ partialV T (G 1) p) ∧
      ∀ p ∈ T ∩ centerLine, G 1 p=0 ∧ partialV T (G 1) p=1/2 ∧
        G 0 p=1 ∧ G 2 p=datum p.1 := by
  obtain ⟨_,B,hB,σ,g,hσ,hmodel,hlim,hexact,hlower,hcentre⟩ := hBnc05Compactness
  let u := Elem.uEps ε₀
  let datum := fun t : ℝ => (1-ε₀)*(-Elem.b0c n*Real.log (-t))
  have hdatum : ContinuousOn datum (Icc a u) :=
    continuousOn_const.mul (continuousOn_const.mul
      (continuousOn_id.neg.log fun t ht => (neg_pos.mpr (ht.2.trans_lt (Elem.uEps_neg hε₀))).ne'))
  let S := bnc05OpenPolygon a u X
  let T := bnc04Domain a u X
  have hS := (bnc05_open_polygon_uniqueDiff hu hX).2
  have hT := Cext206.bn17_uniqueDiff hu hX
  have hsub : S ⊆ T := fun _ hp => ⟨hp.1,hp.2.1.le,hp.2.2.1,hp.2.2.2.le⟩
  have hg (j : Fin 3) : ContDiffOn ℝ 2 (g j) S := by
    fin_cases j
    · exact hmodel.2.2.1
    · exact hmodel.2.2.2.1.of_le (by norm_num)
    · exact hmodel.2.2.2.2.1
  choose K hK using fun j => finiteJet_lipschitz_of_second hu hX (hg j) (hexact j)
  let L := Finset.univ.sup K
  have hjet (j : Fin 3) := bnc05_frechet_jets_lipschitz hS (hg j)
    ((hK j).weaken (Finset.le_sup (f := K) (Finset.mem_univ j) : K j ≤ L))
  obtain ⟨G,he,hG,hagree,hmodelG,hcentreG,hlowΩ,hlowr,hlip⟩ :=
    bnc05_classK_extension hu hX (inv_pos.mpr hB) (inv_pos.mpr hB) hmodel
      (fun j => ⟨(hjet j).1,(hjet j).2.1⟩) (fun j => (hjet j).2.2)
      (fun p hp => (hlower p hp).1) (fun p hp => (hlower p hp).2) hdatum hcentre
  refine ⟨B,hB,σ,g,G,hσ,he,hagree,hG,hmodelG,?_,?_,fun j => ⟨4*L,hlip j⟩,
    fun p hp => ⟨hlowΩ p hp,hlowr p hp⟩,hcentreG⟩
  · intro Q hQ hQS j
    apply (hlim Q hQ hQS j).congr_right
    intro p hp
    exact (bnc05_jet_congr (he j) (hQS hp)).symm.trans
      (bnc05_jet_subset hsub hS hT (hG j) (hQS hp))
  · intro j w hw
    exact bnc05_exact_second_partial_on_closure hu hX (he j) (hG j) w hw (hexact j w hw)

end CriticalCollapse.BnChainD
