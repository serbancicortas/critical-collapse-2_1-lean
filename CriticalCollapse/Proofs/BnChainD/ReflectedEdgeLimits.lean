module

public import CriticalCollapse.Proofs.BnChainD.TranslatedJets
public import CriticalCollapse.Proofs.BnChainD.ReferenceQuadrantEdges
public import CriticalCollapse.Proofs.Bnc181.Corner
public import CriticalCollapse.Proofs.GtCt14d.JetAlgebra

@[expose] public section

set_option autoImplicit false

namespace CriticalCollapse.BnChainD

open Set Filter Topology AxcK3Verified AxcGeo2 GGGou2 GtCt14

/-- Graph node BNC09-06, trace transport.
Ambient edge limits transfer to the ordered within-quadrant jets with
the reflection sign of the derivative word. The edge itself can have
empty interior because differentiation takes place in the quadrant. -/
theorem bnc0906_reflected_edge_words
    {η : ℝ} (hη : 0 < η)
    {D : ℕ → Set (ℝ × ℝ)} {D₀ : Set (ℝ × ℝ)}
    {c : ℕ → ℝ} {c₀ : ℝ} {f : ℕ → ℝ × ℝ → ℝ} {f₀ : ℝ × ℝ → ℝ}
    {E : Set (ℝ × ℝ)} (hE : E ⊆ quadrant η) (w : List Bool)
    (hd : ∀ k, UniqueDiffOn ℝ (D k)) (hd₀ : UniqueDiffOn ℝ D₀)
    (hm : ∀ k, MapsTo (bnc0906Translate (c k)) (quadrant η) (D k))
    (hm₀ : MapsTo (bnc0906Translate c₀) (quadrant η) D₀)
    (hf : ∀ k, ContDiffOn ℝ w.length (f k) (D k))
    (hf₀ : ContDiffOn ℝ w.length f₀ D₀)
    (hlim : TendstoUniformlyOn
      (fun k => wordPartial (D k) w (f k) ∘ bnc0906Translate (c k))
      (wordPartial D₀ w f₀ ∘ bnc0906Translate c₀) atTop E) :
    TendstoUniformlyOn
      (fun k => wordPartial (quadrant η) w (f k ∘ bnc0906Translate (c k)))
      (wordPartial (quadrant η) w (f₀ ∘ bnc0906Translate c₀)) atTop E := by
  have hQ := Bnc181.uniqueDiffOn_quadrant hη
  rw [Metric.tendstoUniformlyOn_iff] at hlim ⊢
  intro ε hε
  filter_upwards [hlim ε hε] with k hk p hp
  rw [bnc0906_translated_words hQ hd₀ hm₀ w hf₀ (hE hp),
    bnc0906_translated_words hQ (hd k) (hm k) w (hf k) (hE hp),
    Real.dist_eq, ← mul_sub, abs_mul]
  simpa [Real.dist_eq, Function.comp_def] using hk p hp

/-- Graph node BNC09-06, data for integral
identification. From the actual value and tangential-jet limits on
the two reflected edges, obtain all seven pointwise data limits of
the quadrant uniqueness argument, including the scalar primitive. -/
theorem bnc0906_if_data_from_reflected_edges
    {η : ℝ} {rn ωn φn : ℕ → ℝ × ℝ → ℝ} {r ω φ : ℝ × ℝ → ℝ}
    (hleft : TendstoUniformlyOn rn r atTop (Icc 0 η ×ˢ {0}) ∧
      TendstoUniformlyOn ωn ω atTop (Icc 0 η ×ˢ {0}))
    (hright : TendstoUniformlyOn rn r atTop ({0} ×ˢ Icc 0 η) ∧
      TendstoUniformlyOn ωn ω atTop ({0} ×ˢ Icc 0 η))
    (hφ : TendstoUniformlyOn φn φ atTop ({0} ×ˢ Icc 0 η))
    (hU : TendstoUniformlyOn
      (fun k => partialU (quadrant η) (φn k)) (partialU (quadrant η) φ)
      atTop (Icc 0 η ×ˢ {0}))
    (hV : TendstoUniformlyOn
      (fun k => partialV (quadrant η) (φn k)) (partialV (quadrant η) φ)
      atTop ({0} ×ˢ Icc 0 η)) :
    ∀ t ∈ Icc 0 η,
      Tendsto (fun k => rn k (t,0)) atTop (𝓝 (r (t,0))) ∧
      Tendsto (fun k => rn k (0,t)) atTop (𝓝 (r (0,t))) ∧
      Tendsto (fun k => ωn k (t,0)) atTop (𝓝 (ω (t,0))) ∧
      Tendsto (fun k => ωn k (0,t)) atTop (𝓝 (ω (0,t))) ∧
      Tendsto (fun k => scalarP η (φn k) (t,0)) atTop (𝓝 (scalarP η φ (t,0))) ∧
      Tendsto (fun k => scalarQ η (φn k) (0,t)) atTop (𝓝 (scalarQ η φ (0,t))) ∧
      Tendsto (fun k => φn k (0,t)) atTop (𝓝 (φ (0,t))) := by
  intro t ht
  have hx : (t,0) ∈ Icc 0 η ×ˢ {(0 : ℝ)} := ⟨ht, rfl⟩
  have hy : (0,t) ∈ {(0 : ℝ)} ×ˢ Icc 0 η := ⟨rfl, ht⟩
  refine ⟨hleft.1.tendsto_at hx, hright.1.tendsto_at hy,
    hleft.2.tendsto_at hx, hright.2.tendsto_at hy,
    ?_, ?_, hφ.tendsto_at hy⟩
  · simpa only [scalarP] using (hU.tendsto_at hx).neg
  · exact hV.tendsto_at hy

/-- Graph node BNC09-06, integral-form bridge.
The actual frozen solution gives all integral identities on the
reflected quadrant, including the integrability clauses at the corner. -/
theorem bnc0906_reflected_if_solution {Λ c η : ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (hη : 0 < η) (hs : IsDoubleNullSolution 2 Λ D Ω r φ)
    (hm : MapsTo (bnc0906Translate c) (quadrant η) D)
    (hr₀ : r (c,c) = 0) (hU : partialU D r (c,c) < 0)
    (hV : 0 < partialV D r (c,c))
    (hlower : ∀ z ∈ quadrant η, (1/4 : ℝ)*(z.1+z.2) ≤ r (bnc0906Translate c z)) :
    IsIFSolution η Λ (r ∘ bnc0906Translate c)
      ((fun p => Real.log (Ω p)) ∘ bnc0906Translate c) (φ ∘ bnc0906Translate c) := by
  have hpos (z : ℝ × ℝ) (hz : z ∈ quadrant η) (h₀ : z ≠ (0,0)) :
      0 < r (bnc0906Translate c z) := by
    have hx : 0 ≤ z.1 := hz.1.1
    have hy : 0 ≤ z.2 := hz.2.1
    have hsum : 0 < z.1 + z.2 := by
      by_contra! hn
      exact h₀ (Prod.ext (by linarith) (by linarith))
    exact (by linarith : 0 < (1/4 : ℝ)*(z.1+z.2)).trans_le (hlower z hz)
  obtain ⟨Y, hr, hω, hφ⟩ := Bnc181.corner_c1Class hΛ hη hs hm hr₀ hV hU hpos
  have hIF := (gtAxcIfForm Y).1
  rwa [hr, hω, hφ] at hIF

/-- Graph node BNC09-06, compactness and
identification on the actual corner. The frozen solutions and the
landed corner bounds supply the integral-form family. The edge limits
are used only for identification with the reference member. -/
theorem bnc0906_quadrant_c1_of_actual_corners
    {ι : Type*} {Λ η C : ℝ} {i₀ : ι} {i : ℕ → ι}
    {D : ι → Set (ℝ × ℝ)} {c : ι → ℝ}
    {Ω r φ : ι → ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (hη : 0 < η) (hC : 0 ≤ C)
    (hsize : η ≤ AxcEU2.analyticCutoff (1/2) (1/2) (max 1 C) |Λ| (max 1 C)
      (|Λ|/2*Real.exp C*C+C^2+|Λ|/2*Real.exp C))
    (hs : ∀ j, IsDoubleNullSolution 2 Λ (D j) (Ω j) (r j) (φ j))
    (hm : ∀ j, MapsTo (bnc0906Translate (c j)) (quadrant η) (D j))
    (hv : ∀ j, r j (c j,c j) = 0 ∧
      partialU (D j) (r j) (c j,c j) = -(1/2 : ℝ) ∧
      partialV (D j) (r j) (c j,c j) = 1/2)
    (hlower : ∀ j, ∀ z ∈ quadrant η,
      (1/4 : ℝ)*(z.1+z.2) ≤ r j (bnc0906Translate (c j) z)) :
    let R := fun j => r j ∘ bnc0906Translate (c j)
    let W := fun j => (fun p => Real.log (Ω j p)) ∘ bnc0906Translate (c j)
    let F := fun j => φ j ∘ bnc0906Translate (c j)
    (∀ j, JetDist 3 (quadrant η) (R j) (fun _ => 0) C ∧
      JetDist 2 (quadrant η) (W j) (fun _ => 0) C ∧
      JetDist 2 (quadrant η) (F j) (fun _ => 0) C) →
    (TendstoUniformlyOn (fun k => R (i k)) (R i₀) atTop (Icc 0 η ×ˢ {0}) ∧
      TendstoUniformlyOn (fun k => W (i k)) (W i₀) atTop (Icc 0 η ×ˢ {0})) →
    (TendstoUniformlyOn (fun k => R (i k)) (R i₀) atTop ({0} ×ˢ Icc 0 η) ∧
      TendstoUniformlyOn (fun k => W (i k)) (W i₀) atTop ({0} ×ˢ Icc 0 η)) →
    TendstoUniformlyOn (fun k => F (i k)) (F i₀) atTop ({0} ×ˢ Icc 0 η) →
    TendstoUniformlyOn (fun k => partialU (quadrant η) (F (i k)))
      (partialU (quadrant η) (F i₀)) atTop (Icc 0 η ×ˢ {0}) →
    TendstoUniformlyOn (fun k => partialV (quadrant η) (F (i k)))
      (partialV (quadrant η) (F i₀)) atTop ({0} ×ˢ Icc 0 η) →
    UniformJetLimit 2 (quadrant η) (fun k => R (i k)) (R i₀) ∧
    UniformJetLimit 1 (quadrant η) (fun k => W (i k)) (W i₀) ∧
    UniformJetLimit 1 (quadrant η) (fun k => F (i k)) (F i₀) := by
  intro R W F hb hleft hright hF hU hV
  have hc (j : ι) {f : ℝ × ℝ → ℝ} {n : WithTop ℕ∞}
      (hf : ContDiffOn ℝ n f (D j)) :
      ContDiffOn ℝ n (f ∘ bnc0906Translate (c j)) (quadrant η) :=
    hf.comp (by unfold bnc0906Translate; fun_prop) (hm j)
  have hCr (j : ι) : ContDiffOn ℝ 3 (R j) (quadrant η) := hc j (hs j).2.2.2.1
  have hCw (j : ι) : ContDiffOn ℝ 2 (W j) (quadrant η) :=
    hc j ((hs j).2.2.1.log fun p hp => ((hs j).2.2.2.2.2.1 p hp).ne')
  have hCf (j : ι) : ContDiffOn ℝ 2 (F j) (quadrant η) := hc j (hs j).2.2.2.2.1
  have hIF (j : ι) : IsIFSolution η Λ (R j) (W j) (F j) := by
    obtain ⟨hr, hu, hv⟩ := hv j
    exact bnc0906_reflected_if_solution hΛ hη (hs j) (hm j) hr
      (by linarith) (by linarith) (hlower j)
  have hz : (0,0) ∈ quadrant η := ⟨⟨le_rfl,hη.le⟩,⟨le_rfl,hη.le⟩⟩
  have htr (j : ι) := bnc0906_translated_partials (Bnc181.uniqueDiffOn_quadrant hη)
    (hm j) ((hs j).2.2.2.1.differentiableOn (by norm_num))
  have hA : partialV (quadrant η) (R i₀) (0,0) = 1/2 := by
    exact (htr i₀).2 hz |>.trans (by simpa [bnc0906Translate] using (hv i₀).2.2)
  have hB : partialU (quadrant η) (R i₀) (0,0) = 1/2 := by
    refine ((htr i₀).1 hz).trans ?_
    simp [bnc0906Translate, (hv i₀).2.1]
  obtain ⟨hR, hW, hFbound⟩ := hb i₀
  exact bnc0906_quadrant_c1_of_reference_edges hΛ hη (by norm_num) (by norm_num)
    (by norm_num : 0 < (1/4 : ℝ)) hC hsize
    (fun k => hCr (i k)) (fun k => hCw (i k)) (fun k => hCf (i k))
    (fun k => (hb (i k)).1) (fun k => (hb (i k)).2.1) (fun k => (hb (i k)).2.2)
    (fun k => hIF (i k)) (fun k => hlower (i k))
    ((hCr i₀).of_le (by norm_num)) ((hCw i₀).of_le (by norm_num))
    ((hCf i₀).of_le (by norm_num)) hR.lower hW.lower hFbound.lower
    (by simpa [R, bnc0906Translate, Function.comp_def] using (hv i₀).1)
    hA hB (hIF i₀) (bnc0906_if_data_from_reflected_edges hleft hright hF hU hV)

end CriticalCollapse.BnChainD
