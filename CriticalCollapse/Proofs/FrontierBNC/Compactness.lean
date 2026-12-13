module

public import CriticalCollapse.Proofs.BnChainD.ExactCompactnessBound
public import CriticalCollapse.Proofs.BnChainA.LandedBackgroundContinuity

@[expose] public section

set_option autoImplicit false

namespace CriticalCollapse.FrontierBNC

open Set Filter Topology Elem Bnc181 BnChainD GGGou2 GtCt14

/-- BNC-05#compactness in the BNC-01 chart. The two moving edges use the
BNC-02 endpoint functions on the reference parameter interval. -/
theorem bnc05Compactness
    (n : ℕ) {a Λ ε₀ εFam X₀ B : ℝ}
    (hε₀ : ε₀ ∈ Ioo 0 εFam) (ha : a < uEps ε₀) (hX₀ : uEps ε₀ < X₀)
    {εn : ℕ → ℝ} {X : ℝ → ℝ} {f : ℝ → Fin 3 → ℝ × ℝ → ℝ} :
    let J₀ := Icc (ε₀/2) ((ε₀+εFam)/2)
    let u := uEps ε₀
    let D := fun ε => bnc04Domain a (uEps ε) (X ε)
    let S := bnc05OpenPolygon a u X₀
    (∀ k, εn k ∈ J₀) →
    Tendsto εn atTop (𝓝 ε₀) →
    ContinuousWithinAt X J₀ ε₀ → X ε₀ = X₀ →
    (∀ ε ∈ J₀, a < uEps ε ∧ uEps ε < X ε) →
    (∀ ε ∈ J₀, IsDoubleNullSolution 3 Λ (D ε) (f ε 0) (f ε 1) (f ε 2)) →
    0 < B →
    (∀ ε ∈ J₀, ∀ p ∈ D ε,
      (∑ i ∈ Finset.range 4, ∑ j ∈ Finset.range (4-i),
        (|((partialU (D ε))^[i] ((partialV (D ε))^[j] (f ε 0))) p| +
         |((partialU (D ε))^[i] ((partialV (D ε))^[j] (f ε 1))) p| +
         |((partialU (D ε))^[i] ((partialV (D ε))^[j] (f ε 2))) p|)) ≤ B ∧
      B⁻¹ ≤ f ε 0 p ∧ B⁻¹ ≤ partialV (D ε) (f ε 1) p) →
    (∀ ε ∈ J₀, ∀ t ∈ Icc a (uEps ε), f ε 1 (t,t) = 0 ∧
      partialV (D ε) (f ε 1) (t,t) = 1/2 ∧ f ε 0 (t,t) = 1 ∧
      f ε 2 (t,t) = (1-ε)*phiCenterLog (b0c n) t) →
    ((∀ m, IsCompact (bnc05Exhaustion a u X₀ m)) ∧
      Monotone (bnc05Exhaustion a u X₀) ∧ (⋃ m, bnc05Exhaustion a u X₀ m) = S) ∧
    (∀ Q : Set (ℝ × ℝ), IsCompact Q → Q ⊆ S → ∀ᶠ k in atTop, Q ⊆ D (εn k)) ∧
    ∃ (σ : ℕ → ℕ) (g : Fin 3 → ℝ × ℝ → ℝ), StrictMono σ ∧
      IsDoubleNullSolution 2 Λ S (g 0) (g 1) (g 2) ∧
      (∀ Q : Set (ℝ × ℝ), IsCompact Q → Q ⊆ S → ∀ j,
        TendstoUniformlyOn (fun k => bnc05Jet (D (εn (σ k))) (f (εn (σ k)) j))
          (bnc05Jet S (g j)) atTop Q) ∧
      (∀ j (w : List Bool), w.length = 2 →
        LipschitzOnWith B.toNNReal (wordPartial S w (g j)) S) ∧
      (∀ p ∈ S, B⁻¹ ≤ g 0 p ∧ B⁻¹ ≤ partialV S (g 1) p) ∧
      ∀ t ∈ Ico a u, g 1 (t,t) = 0 ∧ partialV S (g 1) (t,t) = 1/2 ∧
        g 0 (t,t) = 1 ∧ g 2 (t,t) = (1-ε₀)*phiCenterLog (b0c n) t := by
  intro J₀ u D S hmem hlim hX hXX hgeom hsol hB hjet hcentre
  have ht : Tendsto εn atTop (𝓝[J₀] ε₀) :=
    tendsto_nhdsWithin_iff.mpr ⟨hlim,Eventually.of_forall hmem⟩
  have hJpos : J₀ ⊆ Ioi (0 : ℝ) := fun e he => by
    have hh : ε₀/2 ≤ e := he.1
    show 0 < e
    linarith [hε₀.1]
  have hu : Tendsto (uEps ∘ εn) atTop (𝓝 u) :=
    ((bn01_continuousOn.mono hJpos) _ (show ε₀ ∈ J₀ from
      ⟨by linarith [hε₀.1],by linarith [hε₀.2]⟩)).tendsto.comp ht
  have hx : Tendsto (X ∘ εn) atTop (𝓝 X₀) := hXX ▸ hX.tendsto.comp ht
  have hdatum (t : ℝ) (_ : t ∈ Ico a u) :
      Tendsto (fun k => (1-εn k)*phiCenterLog (b0c n) t) atTop
        (𝓝 ((1-ε₀)*phiCenterLog (b0c n) t)) :=
    (tendsto_const_nhds.sub hlim).mul tendsto_const_nhds
  have hcontain (Q : Set (ℝ × ℝ)) (hQ : IsCompact Q) (hQS : Q ⊆ S) :
      ∀ᶠ k in atTop, Q ⊆ D (εn k) := bnc05_compact_eventually_in_polygons hu hx hQ hQS
  let Dn := fun k => D (εn k)
  let F := fun k => f (εn k)
  have hreg (k : ℕ) (j : Fin 3) : ContDiffOn ℝ 3 (F k j) (Dn k) := by
    have hs := hsol _ (hmem k)
    fin_cases j
    · exact hs.2.2.1
    · exact hs.2.2.2.1.of_le (by norm_num)
    · exact hs.2.2.2.2.1
  have hUD (k : ℕ) := Cext206.bn17_uniqueDiff (hgeom _ (hmem k)).1 (hgeom _ (hmem k)).2
  have hclD (k : ℕ) := Cext206.bn17_mem_closure_interior (hgeom _ (hmem k)).1 (hgeom _ (hmem k)).2
  have hbound (k : ℕ) (j : Fin 3) : JetDist 3 (Dn k) (F k j) (fun _ => 0) B := by
    obtain ⟨hΩ,hr,hφ⟩ := bnc05_jetDist_of_canonical_sum (hUD k) (hclD k)
      (hreg k 0) (hreg k 1) (hreg k 2) (fun p hp => (hjet _ (hmem k) p hp).1)
    fin_cases j
    · exact hΩ
    · exact hr
    · exact hφ
  obtain ⟨σ,g,hσ,hmodel,hlim',_,_,hlower,hcenter⟩ :=
    bnc05_compact_model_limit ha hX₀ hB.le (inv_pos.mpr hB)
      (fun n => hgeom _ (hmem n)) hu hx hreg hbound
      (fun n => GtMisc.gt19_solution_two (hsol _ (hmem n)))
      (fun n p hp => (hjet _ (hmem n) p hp).2) (fun k => hcentre _ (hmem k)) hdatum
  have hExhaust := bnc05_exhaustion ha hX₀
  refine ⟨⟨fun m => (hExhaust.1 m).1,hExhaust.2.1,hExhaust.2.2.1⟩,
    hcontain,σ,g,hσ,hmodel,hlim',?_,hlower,hcenter⟩
  have hcanonical (n : ℕ) (j : Fin 3) (p : ℝ × ℝ) (hp : p ∈ Dn n) :
      (∑ i ∈ Finset.range 4, ∑ k ∈ Finset.range (4-i),
        |((partialU (Dn n))^[i] ((partialV (Dn n))^[k] (F n j))) p|) ≤ B := by
    refine le_trans (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ => ?_)
      (hjet _ (hmem n) p hp).1
    let term (j : Fin 3) := |((partialU (Dn n))^[i] ((partialV (Dn n))^[k] (F n j))) p|
    change term j ≤ term 0 + term 1 + term 2
    have nonneg (l : Fin 3) : 0 ≤ term l := abs_nonneg _
    fin_cases j
    · exact le_trans (le_add_of_nonneg_right (nonneg 1)) (le_add_of_nonneg_right (nonneg 2))
    · exact le_trans (le_add_of_nonneg_left (nonneg 0)) (le_add_of_nonneg_right (nonneg 2))
    · exact le_add_of_nonneg_left (add_nonneg (nonneg 0) (nonneg 1))
  have hpass (j : Fin 3) (b₁ b₂ : Bool) (k : Fin 7)
      (he : ∀ (T : Set (ℝ × ℝ)) (v : ℝ × ℝ → ℝ) (p : ℝ × ℝ),
        wordPartial T [b₁,b₂] v p = bnc05Jet T v p k) :
      LipschitzOnWith B.toNNReal (wordPartial S [b₁,b₂] (g j)) S := by
    have hpoint (p : ℝ × ℝ) (hp : p ∈ S) :
        Tendsto (fun n => wordPartial (Dn (σ n)) [b₁,b₂] (F (σ n) j) p)
          atTop (𝓝 (wordPartial S [b₁,b₂] (g j) p)) := by
      rw [show wordPartial S [b₁,b₂] (g j) p = bnc05Jet S (g j) p k from he S (g j) p]
      have hpLim := (hlim' {p} isCompact_singleton (singleton_subset_iff.mpr hp) j).tendsto_at
        (mem_singleton p)
      have hcoord : Tendsto (fun n => bnc05Jet (Dn (σ n)) (F (σ n) j) p k)
          atTop (𝓝 (bnc05Jet S (g j) p k)) :=
        ((continuous_apply k).tendsto _).comp hpLim
      exact hcoord.congr (fun n => (he (Dn (σ n)) (F (σ n) j) p).symm)
    apply LipschitzOnWith.of_dist_le_mul
    intro p hp q hq
    apply le_of_tendsto ((hpoint p hp).dist (hpoint q hq))
    have hs : ({p,q} : Set (ℝ × ℝ)) ⊆ S := Set.insert_subset hp (singleton_subset_iff.mpr hq)
    filter_upwards [hσ.tendsto_atTop.eventually (hcontain _ (isCompact_singleton.insert p) hs)]
      with n hn
    have hL := bnc05_exact_second_partial_lipschitz
      (Cext206.bn17_convex a (uEps (εn (σ n))) (X (εn (σ n)))) (hUD (σ n)) (hclD (σ n))
      (C := B.toNNReal) (hreg (σ n) j)
      (fun z hz => by simpa [Real.coe_toNNReal' B, max_eq_left hB.le] using hcanonical (σ n) j z hz)
      [b₁,b₂] rfl
    exact hL.dist_le_mul p (hn (by simp)) q (hn (by simp))
  intro j w hw
  obtain ⟨b₁,b₂,rfl⟩ : ∃ b₁ b₂, w = [b₁,b₂] := by
    cases w with
    | nil => simp at hw
    | cons b₁ rest =>
      cases rest with
      | nil => simp at hw
      | cons b₂ rest =>
        cases rest with
        | nil => exact ⟨b₁,b₂,rfl⟩
        | cons b₃ rest => simp only [List.length_cons] at hw; omega
  cases b₁ <;> cases b₂
  · exact hpass j false false 6 (fun _ _ _ => rfl)
  · exact hpass j false true 4 (fun _ _ _ => rfl)
  · exact hpass j true false 5 (fun _ _ _ => rfl)
  · exact hpass j true true 3 (fun _ _ _ => rfl)

end CriticalCollapse.FrontierBNC
