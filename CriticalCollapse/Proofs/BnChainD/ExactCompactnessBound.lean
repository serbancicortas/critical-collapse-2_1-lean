module

public import CriticalCollapse.Proofs.BnChainC.LeftStripBounds
public import CriticalCollapse.Proofs.BnChainD.CompactModel
public import CriticalCollapse.Proofs.BnChainD.SourceJetBounds

@[expose] public section

set_option autoImplicit false

namespace CriticalCollapse.BnChainD

open Set Filter Topology Bnc181 GtCt14 GGGou2 YClass

/-- Graph node BNC-05#compactness.
The sum of the canonical jet magnitudes bounds the Lipschitz constant
of each ordered second coordinate derivative by that same constant. -/
theorem bnc05_exact_second_partial_lipschitz {D : Set (ℝ × ℝ)}
    (hconv : Convex ℝ D) (hD : UniqueDiffOn ℝ D) (hcl : D ⊆ closure (interior D))
    {f : ℝ × ℝ → ℝ} {C : NNReal} (hf : ContDiffOn ℝ 3 f D)
    (hsum : ∀ p ∈ D,
      (∑ i ∈ Finset.range 4, ∑ j ∈ Finset.range (4-i),
        |((partialU D)^[i] ((partialV D)^[j] f)) p|) ≤ C)
    (w : List Bool) (hw : w.length = 2) :
    LipschitzOnWith C (wordPartial D w f) D := by
  let g := wordPartial D w f
  have hreg : ContDiffOn ℝ 1 g D :=
    Gt10Ck.contDiffOn_wordPartial hD w 1 (by simpa [hw] using hf)
  apply hconv.lipschitzOnWith_of_nnnorm_fderivWithin_le (hreg.differentiableOn one_ne_zero)
  intro p hp
  change ‖fderivWithin ℝ g D p‖ ≤ (C : ℝ)
  have hwc := word_counts w
  let t (i j : ℕ) := |((partialU D)^[i] ((partialV D)^[j] f)) p|
  let A (i : ℕ) := ∑ j ∈ Finset.range (4-i), t i j
  let i := w.count true
  let j := w.count false
  have hij : i + j = 2 := hwc.trans hw
  have hleft : t (i+1) j ≤ A (i+1) :=
    Finset.single_le_sum (fun k _ => abs_nonneg _) (Finset.mem_range.mpr (by omega))
  have hright : t i (j+1) ≤ A i :=
    Finset.single_le_sum (fun k _ => abs_nonneg _) (Finset.mem_range.mpr (by omega))
  have hpair : A (i+1) + A i ≤ ∑ k ∈ Finset.range 4, A k := by
    calc
      A (i+1) + A i = ∑ k ∈ ({i+1,i} : Finset ℕ), A k := by simp
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (by
        simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff, Finset.mem_range]
        omega) (fun k _ _ => Finset.sum_nonneg (fun l _ => abs_nonneg _))
  have hU : |partialU D g p| = t (i+1) j := by
    have he := wordPartial_eq_canonical hD hcl (true :: w) hf (by simp [hw]) hp
    simpa [g,t,i,j,wordPartial] using congrArg abs he
  have hV : |partialV D g p| = t i (j+1) := by
    have he := wordPartial_eq_canonical hD hcl (false :: w) hf (by simp [hw]) hp
    simpa [g,t,i,j,wordPartial] using congrArg abs he
  have hpartials : |partialU D g p| + |partialV D g p| ≤ C := by
    rw [hU,hV]
    exact (add_le_add hleft hright).trans (hpair.trans (hsum p hp))
  rw [← CextO.derivativeFromPartials_eq]
  refine (CextO.derivativeFromPartials (partialU D g p) (partialV D g p)).opNorm_le_bound
    (NNReal.coe_nonneg C) ?_
  intro v
  have h1 : |v.1| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using norm_fst_le v
  have h2 : |v.2| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using norm_snd_le v
  change |partialU D g p * v.1 + partialV D g p * v.2| ≤ (C : ℝ) * ‖v‖
  calc
    _ ≤ |partialU D g p| * |v.1| + |partialV D g p| * |v.2| := by
      simpa only [abs_mul] using abs_add_le (partialU D g p * v.1) (partialV D g p * v.2)
    _ ≤ |partialU D g p| * ‖v‖ + |partialV D g p| * ‖v‖ := by
      exact add_le_add (mul_le_mul_of_nonneg_left h1 (abs_nonneg _))
        (mul_le_mul_of_nonneg_left h2 (abs_nonneg _))
    _ ≤ _ := by rw [← add_mul]; exact mul_le_mul_of_nonneg_right hpartials (norm_nonneg _)

/-- Graph node BNC-05#compactness.
Retain the full BN-05f hypotheses, including the chart bounds. On the
same extracted subsequence the equations, centre normalizations and
positive lower bounds hold on the open-top carrier, and each second
coordinate jet is Lipschitz with the original BN-05f constant. -/
theorem bnc05_compactness_of_bn05f {J : Set ℝ} {a u X Λ H : ℝ}
    {Htilde : ℝ → ℝ} {chart inverse : ℝ → ℝ → ℝ}
    {εn : ℕ → ℝ} {uε Xε : ℝ → ℝ} {f : ℝ → Fin 3 → ℝ × ℝ → ℝ}
    {dn : ℕ → ℝ → ℝ} {datum : ℝ → ℝ}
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
    (hdata : ∀ t ∈ Ico a u, Tendsto (fun n => dn n t) atTop (𝓝 (datum t))) :
    (∀ Q : Set (ℝ × ℝ), IsCompact Q → Q ⊆ bnc05OpenPolygon a u X →
      ∀ᶠ n in atTop, Q ⊆ bnc04Domain a (uε (εn n)) (Xε (εn n))) ∧
    ∃ B > 0, ∃ (σ : ℕ → ℕ) (g : Fin 3 → ℝ × ℝ → ℝ), StrictMono σ ∧
      IsDoubleNullSolution 2 Λ (bnc05OpenPolygon a u X) (g 0) (g 1) (g 2) ∧
      (∀ Q : Set (ℝ × ℝ), IsCompact Q → Q ⊆ bnc05OpenPolygon a u X →
        ∀ j, TendstoUniformlyOn
          (fun n p => bnc05Jet (bnc04Domain a (uε (εn (σ n))) (Xε (εn (σ n)))) (f (εn (σ n)) j) p)
          (bnc05Jet (bnc05OpenPolygon a u X) (g j)) atTop Q) ∧
      (∀ j (w : List Bool), w.length = 2 →
        LipschitzOnWith B.toNNReal (wordPartial (bnc05OpenPolygon a u X) w (g j))
          (bnc05OpenPolygon a u X)) ∧
      (∀ p ∈ bnc05OpenPolygon a u X,
        B⁻¹ ≤ g 0 p ∧ B⁻¹ ≤ partialV (bnc05OpenPolygon a u X) (g 1) p) ∧
      ∀ t ∈ Ico a u,
        g 1 (t,t)=0 ∧ partialV (bnc05OpenPolygon a u X) (g 1) (t,t)=1/2 ∧
        g 0 (t,t)=1 ∧ g 2 (t,t)=datum t := by
  let S := bnc05OpenPolygon a u X
  let D (n : ℕ) := bnc04Domain a (uε (εn n)) (Xε (εn n))
  let F (n : ℕ) := f (εn n)
  have hcontain (Q : Set (ℝ × ℝ)) (hQ : IsCompact Q) (hQS : Q ⊆ S) :
      ∀ᶠ n in atTop, Q ⊆ D n := bnc05_compact_eventually_in_polygons hlu hlX hQ hQS
  refine ⟨hcontain, ?_⟩
  obtain ⟨B,hB,hsum,_⟩ := hBn05f
  have hreg (n : ℕ) (j : Fin 3) : ContDiffOn ℝ 3 (F n j) (D n) := by
    have hs := hsol _ (hmem n)
    fin_cases j
    · exact hs.2.2.1
    · exact hs.2.2.2.1.of_le (by norm_num)
    · exact hs.2.2.2.2.1
  have hUD (n : ℕ) := Cext206.bn17_uniqueDiff (hgeom _ (hmem n)).1 (hgeom _ (hmem n)).2
  have hclD (n : ℕ) := Cext206.bn17_mem_closure_interior (hgeom _ (hmem n)).1 (hgeom _ (hmem n)).2
  have hbound (n : ℕ) (j : Fin 3) : JetDist 3 (D n) (F n j) (fun _ => 0) B := by
    obtain ⟨hΩ,hr,hφ⟩ := bnc05_jetDist_of_canonical_sum (hUD n) (hclD n)
      (hreg n 0) (hreg n 1) (hreg n 2) (fun p hp => (hsum _ (hmem n) p hp).1)
    fin_cases j
    · exact hΩ
    · exact hr
    · exact hφ
  obtain ⟨σ,g,hσ,hmodel,hlim,_,_,hlower,hcenter⟩ :=
    bnc05_compact_model_limit hu hX hB.le (inv_pos.mpr hB)
      (fun n => hgeom _ (hmem n)) hlu hlX hreg hbound
      (fun n => GtMisc.gt19_solution_two (hsol _ (hmem n)))
      (fun n p hp => (hsum _ (hmem n) p hp).2) hcentre hdata
  refine ⟨B,hB,σ,g,hσ,hmodel,hlim,?_,hlower,hcenter⟩
  have hcanonical (n : ℕ) (j : Fin 3) (p : ℝ × ℝ) (hp : p ∈ D n) :
      (∑ i ∈ Finset.range 4, ∑ k ∈ Finset.range (4-i),
        |((partialU (D n))^[i] ((partialV (D n))^[k] (F n j))) p|) ≤ B := by
    refine le_trans (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ => ?_)
      (hsum _ (hmem n) p hp).1
    let term (j : Fin 3) := |((partialU (D n))^[i] ((partialV (D n))^[k] (F n j))) p|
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
        Tendsto (fun n => wordPartial (D (σ n)) [b₁,b₂] (F (σ n) j) p)
          atTop (𝓝 (wordPartial S [b₁,b₂] (g j) p)) := by
      rw [show wordPartial S [b₁,b₂] (g j) p = bnc05Jet S (g j) p k from he S (g j) p]
      have hpLim := (hlim {p} isCompact_singleton (singleton_subset_iff.mpr hp) j).tendsto_at
        (mem_singleton p)
      have hcoord : Tendsto (fun n => bnc05Jet (D (σ n)) (F (σ n) j) p k)
          atTop (𝓝 (bnc05Jet S (g j) p k)) :=
        ((continuous_apply k).tendsto _).comp hpLim
      exact hcoord.congr (fun n => (he (D (σ n)) (F (σ n) j) p).symm)
    apply LipschitzOnWith.of_dist_le_mul
    intro p hp q hq
    apply le_of_tendsto ((hpoint p hp).dist (hpoint q hq))
    have hs : ({p,q} : Set (ℝ × ℝ)) ⊆ S := Set.insert_subset hp (singleton_subset_iff.mpr hq)
    filter_upwards [hσ.tendsto_atTop.eventually (hcontain _ (isCompact_singleton.insert p) hs)]
      with n hn
    have hL := bnc05_exact_second_partial_lipschitz
      (Cext206.bn17_convex a (uε (εn (σ n))) (Xε (εn (σ n)))) (hUD (σ n)) (hclD (σ n))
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

/-- Graph node BNC-05#extension.
The actual second coordinate derivatives of the classical extension
retain the original bound on the entire closed polygon. -/
theorem bnc05_exact_second_partial_on_closure {a u X : ℝ}
    (hu : a < u) (hX : u < X) {f g : ℝ × ℝ → ℝ} {C : NNReal}
    (he : EqOn g f (bnc05OpenPolygon a u X))
    (hg : ContDiffOn ℝ 2 g (bnc04Domain a u X))
    (w : List Bool) (hw : w.length = 2)
    (hL : LipschitzOnWith C (wordPartial (bnc05OpenPolygon a u X) w f)
      (bnc05OpenPolygon a u X)) :
    LipschitzOnWith C (wordPartial (bnc04Domain a u X) w g) (bnc04Domain a u X) := by
  let S := bnc05OpenPolygon a u X
  let T := bnc04Domain a u X
  have hs : S ⊆ T := fun p hp => ⟨hp.1,hp.2.1.le,hp.2.2.1,hp.2.2.2.le⟩
  have hcl : closure S = T := (bnc05_polygon_dense hu hX).2
  have huniq := Cext206.bn17_uniqueDiff hu hX
  have htransfer := GtCore148.gt22_words_subset hs (bnc05_open_polygon_uniqueDiff hu hX).2
    huniq w (f := g) (by simpa [hw] using hg)
  have hagree : EqOn (wordPartial T w g) (wordPartial S w f) S :=
    htransfer.symm.trans (BnChainC.bnc0901B_words_congr he w)
  have hc : ContinuousOn (wordPartial T w g) (closure S) := by
    rw [hcl]
    exact (Gt10Ck.contDiffOn_wordPartial huniq w 0 (by simpa [hw] using hg)).continuousOn
  have hLs : LipschitzOnWith C (wordPartial T w g) S := by
    apply LipschitzOnWith.of_dist_le_mul
    intro p hp q hq
    rw [hagree hp,hagree hq]
    exact hL.dist_le_mul p hp q hq
  exact (hLs.closure hc).mono (show T ⊆ closure S by rw [hcl])

end CriticalCollapse.BnChainD
