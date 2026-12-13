module

public import CriticalCollapse.Proofs.B03265.CornerInitialProfile
public import CriticalCollapse.Proofs.BnChainD.FixedQuadrantGeometry
public import CriticalCollapse.Proofs.BnChainD.CornerJetBounds
public import CriticalCollapse.Proofs.BnChainD.ActualQuadrantJetAssembly
public import CriticalCollapse.Proofs.Model2.Restrict
public import Mathlib.Data.Set.Finite.List

@[expose] public section

namespace CriticalCollapse.Cond

open Set Filter Topology Function B03265 BnChainD Bnc04b Bnc04d GGGou2 GtCt14

set_option autoImplicit false

private theorem corner_mono {c d w : ℝ} (h : d ≤ w) : bncQuadrant c d ⊆ bncQuadrant c w :=
  fun _ hp => ⟨⟨by linarith [hp.1.1],hp.1.2⟩,hp.2.1,by linarith [hp.2.2]⟩

private theorem corner_left {c w u : ℝ} (hw : 0 ≤ w) (hu : u ∈ Icc (c-w) c) :
    (u,c) ∈ bncQuadrant c w :=
  ⟨hu,le_rfl,by linarith⟩

private theorem corner_top {c w v : ℝ} (hw : 0 ≤ w) (hv : v ∈ Icc c (c+w)) :
    (c,v) ∈ bncQuadrant c w :=
  ⟨⟨by linarith,le_rfl⟩,hv⟩

private theorem corner_translate_mem {c w : ℝ} {p : ℝ × ℝ} (hp : p ∈ AxcK3Verified.quadrant w) :
    bnc0906Translate c p ∈ bncQuadrant c w := by
  change (c-w ≤ c-p.1 ∧ c-p.1 ≤ c) ∧ (c ≤ c+p.2 ∧ c+p.2 ≤ c+w)
  exact ⟨⟨by linarith [hp.1.2],by linarith [hp.1.1]⟩,
    ⟨by linarith [hp.2.1],by linarith [hp.2.2]⟩⟩

private theorem corner_dense {c d : ℝ} (hd : 0 < d) :
    bncQuadrant c d ⊆ closure (interior (bncQuadrant c d)) := by
  have h : (interior (bncQuadrant c d)).Nonempty := by
    refine ⟨(c-d/2,c+d/2),?_⟩
    rw [bncQuadrant,interior_prod_eq,interior_Icc,interior_Icc]
    exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩
  have hconv : Convex ℝ (bncQuadrant c d) := (convex_Icc (c-d) c).prod (convex_Icc c (c+d))
  rw [hconv.closure_interior_eq_closure_of_nonempty_interior h]
  exact subset_closure

/-- Uniform order-two edge bounds on the prescribed corner give an analytic
window where the radius and lapse bounds and the scalar contraction hold.
Only the two corner slopes and the edge bounds enter the width choice. -/
theorem bndThmp_corner_bounds {ι : Type*} {Λ w B : ℝ}
    {c : ι → ℝ} {Ω r φ : ι → ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (hw : 0 < w) (hB : 0 ≤ B) :
    let Q := fun j => bncQuadrant (c j) w
    let ω := fun j p => Real.log (Ω j p)
    (∀ j, IsDoubleNullSolution 2 Λ (Q j) (Ω j) (r j) (φ j)) →
    (∀ j, r j (c j,c j) = 0 ∧ partialU (Q j) (r j) (c j,c j) = -(1/2:ℝ) ∧
      partialV (Q j) (r j) (c j,c j) = 1/2 ∧ |φ j (c j,c j)| ≤ B ∧ |ω j (c j,c j)| ≤ B) →
    (∀ j, ∀ u ∈ Icc (c j-w) (c j),
      |partialU (Q j) (φ j) (u,c j)| ≤ B ∧
      |partialU (Q j) (partialU (Q j) (φ j)) (u,c j)| ≤ B ∧
      |partialU (Q j) (partialV (Q j) (φ j)) (u,c j)| ≤ B ∧
      |partialU (Q j) (ω j) (u,c j)| ≤ B ∧
      |partialU (Q j) (partialU (Q j) (ω j)) (u,c j)| ≤ B) →
    (∀ j, ∀ v ∈ Icc (c j) (c j+w),
      |partialV (Q j) (φ j) (c j,v)| ≤ B ∧
      |partialV (Q j) (partialV (Q j) (φ j)) (c j,v)| ≤ B ∧
      |partialV (Q j) (ω j) (c j,v)| ≤ B ∧
      |partialV (Q j) (partialV (Q j) (ω j)) (c j,v)| ≤ B) →
    ∃ C > 0, ∃ η ∈ Ioc 0 w,
      η ≤ AxcEU2.analyticCutoff (1/2) (1/2) (max 1 C) |Λ| (max 1 C)
        (|Λ|/2*Real.exp C*C+C^2+|Λ|/2*Real.exp C) ∧
      (1:ℝ)/4 ≤ 49/100 ∧
      Ready141.gtCtAxc2bFlatFactor*((51/100 : ℝ)/(49/100))^3 ≤ 1/2 ∧
      ∀ j,
        let T := AxcK3Verified.quadrant η
        let τ := bnc0906Translate (c j)
        CornerGeometry 0 η (fun p => r j (p.1+c j,p.2+c j)) (49/100) (51/100) ∧
        (∀ z ∈ T, (1/4 : ℝ)*(z.1+z.2) ≤ r j (τ z)) ∧
        JetDist 3 T (r j ∘ τ) (fun _ => 0) C ∧
        JetDist 2 T (ω j ∘ τ) (fun _ => 0) C ∧
        JetDist 2 T (φ j ∘ τ) (fun _ => 0) C := by
  intro Q ω hs hv hL hR
  obtain ⟨C,hC,hwidth⟩ := bnc0903_uniform_bounds_of_edge_jets Λ B hΛ hB
  obtain ⟨δ,hδ,hδw,_,hbound⟩ := hwidth w w hw hw
  let d := δ / 2
  have hd : 0 < d := half_pos hδ
  have hdw : d ≤ w := by dsimp [d]; linarith
  have qsub (j : ι) : bncQuadrant (c j) d ⊆ Q j := corner_mono hdw
  have hdS (j : ι) : IsDoubleNullSolution 2 Λ (bncQuadrant (c j) d) (Ω j) (r j) (φ j) :=
    Model2.isDoubleNullSolution_mono (hs j) (qsub j) (bnc0904_closed_calculus _ hd).1
  have hωr (j : ι) : ContDiffOn ℝ 2 (ω j) (Q j) :=
    (hs j).2.2.1.log (fun p hp => ((hs j).2.2.2.2.2.1 p hp).ne')
  have hvertex (j : ι) :
      r j (c j,c j) = 0 ∧ partialU (bncQuadrant (c j) d) (r j) (c j,c j) = -(1/2:ℝ) ∧
      partialV (bncQuadrant (c j) d) (r j) (c j,c j) = 1/2 := by
    have hmem := corner_top hd.le (show c j ∈ Icc (c j) (c j+d) from
      ⟨le_rfl,by linarith⟩)
    have hdiff := (hs j).2.2.2.1.differentiableOn (by norm_num) _ (qsub j hmem)
    rw [Model2.partialU_subset (qsub j) (hdS j).2.1 hmem hdiff,
      Model2.partialV_subset (qsub j) (hdS j).2.1 hmem hdiff]
    exact ⟨(hv j).1,(hv j).2.1,(hv j).2.2.1⟩
  have hwrd (j : ι) {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 2 f (Q j))
      (word : List Bool) (hword : word.length ≤ 2) {p : ℝ × ℝ}
      (hp : p ∈ bncQuadrant (c j) d) :
      wordPartial (bncQuadrant (c j) d) word f p = wordPartial (Q j) word f p :=
    GtCore148.gt22_words_subset (qsub j) (hdS j).2.1 (hs j).2.1 word
      (hf.of_le (by exact_mod_cast hword)) hp
  have hn (j : ι) : Inv.fieldCkNorm 2 (bncQuadrant (c j) d) (φ j) +
      Inv.fieldCkNorm 2 (bncQuadrant (c j) d) (ω j) +
      Inv.fieldCkNorm 3 (bncQuadrant (c j) d) (r j) ≤ C := by
    refine (hbound (c j) d d hd hd (by dsimp [d]; linarith) (hdS j)
      (hvertex j).1 (hvertex j).2.1 (hvertex j).2.2
      (hv j).2.2.2.1 (hv j).2.2.2.2 ?_ ?_).1
    · intro u hu
      have hp := corner_left hd.le hu
      have he1 := hL j u ⟨by linarith [hu.1],hu.2⟩
      have hφ := hwrd j (hs j).2.2.2.2.1
      have hω := hwrd j (hωr j)
      simpa only [wordPartial,cornerNullRectangle,bncQuadrant,ω] using
        (show |wordPartial (bncQuadrant (c j) d) [true] (φ j) (u,c j)| ≤ B ∧
            |wordPartial (bncQuadrant (c j) d) [true,true] (φ j) (u,c j)| ≤ B ∧
            |wordPartial (bncQuadrant (c j) d) [true,false] (φ j) (u,c j)| ≤ B ∧
            |wordPartial (bncQuadrant (c j) d) [true] (ω j) (u,c j)| ≤ B ∧
            |wordPartial (bncQuadrant (c j) d) [true,true] (ω j) (u,c j)| ≤ B from by
          rw [hφ [true] (by decide) hp,hφ [true,true] (by decide) hp,
            hφ [true,false] (by decide) hp,hω [true] (by decide) hp,hω [true,true] (by decide) hp]
          exact he1)
    · intro v hv'
      have hp := corner_top hd.le hv'
      have he2 := hR j v ⟨hv'.1,by linarith [hv'.2]⟩
      have hφ := hwrd j (hs j).2.2.2.2.1
      have hω := hwrd j (hωr j)
      simpa only [wordPartial,cornerNullRectangle,bncQuadrant,ω] using
        (show |wordPartial (bncQuadrant (c j) d) [false] (φ j) (c j,v)| ≤ B ∧
            |wordPartial (bncQuadrant (c j) d) [false,false] (φ j) (c j,v)| ≤ B ∧
            |wordPartial (bncQuadrant (c j) d) [false] (ω j) (c j,v)| ≤ B ∧
            |wordPartial (bncQuadrant (c j) d) [false,false] (ω j) (c j,v)| ≤ B from by
          rw [hφ [false] (by decide) hp,hφ [false,false] (by decide) hp,
            hω [false] (by decide) hp,hω [false,false] (by decide) hp]
          exact he2)
  have hJ (j : ι) {f : ℝ × ℝ → ℝ} {k : ℕ}
      (hf : ContDiffOn ℝ k f (bncQuadrant (c j) d))
      (hn : Inv.fieldCkNorm k (bncQuadrant (c j) d) f ≤ C) :
      JetDist k (bncQuadrant (c j) d) f (fun _ => 0) C := by
    apply GtCore148.gt22_jetDist_of_words
    intro word hword p hp
    have hc : IsCompact (bncQuadrant (c j) d) := isCompact_Icc.prod isCompact_Icc
    have h := bnc0904_closed_calculus (c j) hd
    exact (bnc0903_word_le_ckNorm hc h.1 (corner_dense hd) hf word hword hp).trans hn
  have hbR (j : ι) := hJ j (hdS j).2.2.2.1 (by
    linarith only [hn j,Inv.fieldCkNorm_nonneg 2 (bncQuadrant (c j) d) (φ j),
      Inv.fieldCkNorm_nonneg 2 (bncQuadrant (c j) d) (ω j)])
  obtain ⟨η,hη,hsize,hm,hsmall,hgeo⟩ :=
    bnc0906_fixed_quadrant_geometry hΛ hd hC.le (fun j => (hdS j).2.2.2.1) hbR hvertex
  refine ⟨C,hC,η,⟨hη.1,hη.2.trans hdw⟩,hsize,hm,hsmall,?_⟩
  intro j T τ
  obtain ⟨hgeo',hlower⟩ := hgeo η ⟨hη.1,le_rfl⟩ j
  have htmap : MapsTo τ T (bncQuadrant (c j) d) := fun _ hp => corner_mono hη.2 (corner_translate_mem hp)
  have hj {f : ℝ × ℝ → ℝ} {k : ℕ} (hf : ContDiffOn ℝ k f (bncQuadrant (c j) d))
      (hn : Inv.fieldCkNorm k (bncQuadrant (c j) d) f ≤ C) :
      JetDist k T (f ∘ τ) (fun _ => 0) C :=
    bnc0906_translated_jetDist_of_fieldCkNorm (isCompact_Icc.prod isCompact_Icc)
      (hdS j).2.1 (Bnc181.uniqueDiffOn_quadrant hη.1)
      (corner_dense hd) htmap hf hn
  refine ⟨hgeo',hlower,hj (hdS j).2.2.2.1 ?_,hj ((hωr j).mono (qsub j)) ?_,
    hj (hdS j).2.2.2.2.1 ?_⟩
  · linarith only [hn j,Inv.fieldCkNorm_nonneg 2 (bncQuadrant (c j) d) (φ j),
      Inv.fieldCkNorm_nonneg 2 (bncQuadrant (c j) d) (ω j)]
  · linarith only [hn j,Inv.fieldCkNorm_nonneg 2 (bncQuadrant (c j) d) (φ j),
      Inv.fieldCkNorm_nonneg 3 (bncQuadrant (c j) d) (r j)]
  · linarith only [hn j,Inv.fieldCkNorm_nonneg 2 (bncQuadrant (c j) d) (ω j),
      Inv.fieldCkNorm_nonneg 3 (bncQuadrant (c j) d) (r j)]


/-- The two edge comparisons propagate to the complete order-two jets on a
single smaller corner. The radius is controlled through order three. -/
theorem bndThmp_corner_limit {ι : Type*} {Λ w B : ℝ} {i₀ : ι} {i : ℕ → ι}
    {c : ι → ℝ} {Ω r φ : ι → ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (hw : 0 < w) (hB : 0 ≤ B) :
    let D := fun j => bncQuadrant (c j) w
    let ω := fun j p => Real.log (Ω j p)
    let T := AxcK3Verified.quadrant w
    let τ := fun j => bnc0906Translate (c j)
    let L := Icc 0 w ×ˢ ({0} : Set ℝ)
    let R := ({0} : Set ℝ) ×ˢ Icc 0 w
    (∀ j, IsDoubleNullSolution 2 Λ (D j) (Ω j) (r j) (φ j)) →
    (∀ j, r j (c j,c j) = 0 ∧ partialU (D j) (r j) (c j,c j) = -(1/2:ℝ) ∧
      partialV (D j) (r j) (c j,c j) = 1/2 ∧ |φ j (c j,c j)| ≤ B ∧ |ω j (c j,c j)| ≤ B) →
    (∀ j, ∀ u ∈ Icc (c j-w) (c j),
      |partialU (D j) (φ j) (u,c j)| ≤ B ∧
      |partialU (D j) (partialU (D j) (φ j)) (u,c j)| ≤ B ∧
      |partialU (D j) (partialV (D j) (φ j)) (u,c j)| ≤ B ∧
      |partialU (D j) (ω j) (u,c j)| ≤ B ∧
      |partialU (D j) (partialU (D j) (ω j)) (u,c j)| ≤ B) →
    (∀ j, ∀ v ∈ Icc (c j) (c j+w),
      |partialV (D j) (φ j) (c j,v)| ≤ B ∧
      |partialV (D j) (partialV (D j) (φ j)) (c j,v)| ≤ B ∧
      |partialV (D j) (ω j) (c j,v)| ≤ B ∧
      |partialV (D j) (partialV (D j) (ω j)) (c j,v)| ≤ B) →
    (∀ word : List Bool, word.length ≤ 2 →
      TendstoUniformlyOn (fun k => wordPartial T word (r (i k) ∘ τ (i k)))
        (wordPartial T word (r i₀ ∘ τ i₀)) atTop L ∧
      TendstoUniformlyOn (fun k => wordPartial T word (ω (i k) ∘ τ (i k)))
        (wordPartial T word (ω i₀ ∘ τ i₀)) atTop L ∧
      TendstoUniformlyOn (fun k => wordPartial T word (φ (i k) ∘ τ (i k)))
        (wordPartial T word (φ i₀ ∘ τ i₀)) atTop L) →
    (∀ j ≤ 2,
      TendstoUniformlyOn (fun k => wordPartial T (List.replicate j false) (r (i k) ∘ τ (i k)))
        (wordPartial T (List.replicate j false) (r i₀ ∘ τ i₀)) atTop R ∧
      TendstoUniformlyOn (fun k => wordPartial T (List.replicate j false) (ω (i k) ∘ τ (i k)))
        (wordPartial T (List.replicate j false) (ω i₀ ∘ τ i₀)) atTop R ∧
      TendstoUniformlyOn (fun k => wordPartial T (List.replicate j false) (φ (i k) ∘ τ (i k)))
        (wordPartial T (List.replicate j false) (φ i₀ ∘ τ i₀)) atTop R) →
    let shift := fun j (p : ℝ × ℝ) => (p.1+c j,p.2+c j)
    ∃ η ∈ Ioc 0 w,
      UniformJetLimit 3 (bncQuadrant 0 η) (fun k => r (i k) ∘ shift (i k)) (r i₀ ∘ shift i₀) ∧
      UniformJetLimit 2 (bncQuadrant 0 η) (fun k => ω (i k) ∘ shift (i k)) (ω i₀ ∘ shift i₀) ∧
      UniformJetLimit 2 (bncQuadrant 0 η) (fun k => φ (i k) ∘ shift (i k)) (φ i₀ ∘ shift i₀) := by
  intro D ω T τ L R hs hv hLb hRb hL hR shift
  obtain ⟨C,hC,η,hη,hsize,hm,hsmall,hbounds⟩ := bndThmp_corner_bounds hΛ hw hB hs hv hLb hRb
  let S := AxcK3Verified.quadrant η
  let SL := Icc 0 η ×ˢ ({0} : Set ℝ)
  let SR := ({0} : Set ℝ) ×ˢ Icc 0 η
  have hmap (j : ι) : MapsTo (τ j) T (D j) := fun _ hp => corner_translate_mem hp
  have hsub : S ⊆ T := prod_mono (Icc_subset_Icc_right hη.2) (Icc_subset_Icc_right hη.2)
  have hsubL : SL ⊆ L := prod_mono (Icc_subset_Icc_right hη.2) subset_rfl
  have hsubR : SR ⊆ R := prod_mono subset_rfl (Icc_subset_Icc_right hη.2)
  have hSl : SL ⊆ S := fun _ hp =>
    ⟨hp.1, by simpa only [mem_singleton_iff.mp hp.2] using (show (0 : ℝ) ∈ Icc 0 η from ⟨le_rfl,hη.1.le⟩)⟩
  have hSr : SR ⊆ S := fun _ hp =>
    ⟨by simpa only [mem_singleton_iff.mp hp.1] using (show (0 : ℝ) ∈ Icc 0 η from ⟨le_rfl,hη.1.le⟩),hp.2⟩
  have hω (j : ι) : ContDiffOn ℝ 2 (ω j) (D j) :=
    (hs j).2.2.1.log (fun p hp => ((hs j).2.2.2.2.2.1 p hp).ne')
  have restrict_limit {F : ι → ℝ × ℝ → ℝ} {E E' : Set (ℝ × ℝ)}
      (hE : E' ⊆ E) (hE' : E' ⊆ S) (word : List Bool) (hwrd : word.length ≤ 2)
      (hF : ∀ j, ContDiffOn ℝ 2 (F j) (D j))
      (hl : TendstoUniformlyOn (fun k => wordPartial T word (F (i k) ∘ τ (i k)))
        (wordPartial T word (F i₀ ∘ τ i₀)) atTop E) :
      TendstoUniformlyOn (fun k => wordPartial S word (F (i k) ∘ τ (i k)))
        (wordPartial S word (F i₀ ∘ τ i₀)) atTop E' := by
    have hreg (j : ι) : ContDiffOn ℝ word.length (F j ∘ τ j) T :=
      ((hF j).of_le (by exact_mod_cast hwrd)).comp
        (by
          change ContDiffOn ℝ word.length (fun p : ℝ × ℝ => (c j-p.1,c j+p.2)) T
          fun_prop) (hmap j)
    have he (j : ι) := GtCore148.gt22_words_subset hsub (Bnc181.uniqueDiffOn_quadrant hη.1)
      (Bnc181.uniqueDiffOn_quadrant hw) word (hreg j)
    rw [Metric.tendstoUniformlyOn_iff] at hl ⊢
    intro δ hδ
    filter_upwards [hl δ hδ] with k hk p hp
    rw [he (i k) (hE' hp),he i₀ (hE' hp)]
    exact hk p (hE hp)
  refine ⟨η,hη,?_⟩
  refine bnc0906_actual_quadrant_jets_from_reflected_edges
    hΛ hη.1 hC.le hsize hm hsmall hs (fun j _ hp => hmap j (hsub hp))
    (fun j => ⟨(hv j).1,(hv j).2.1,(hv j).2.2.1⟩) (fun j => (hbounds j).2.1)
    (fun j => (hbounds j).1) (fun j => (hbounds j).2.2) ?_ ?_
  · intro word hword
    obtain ⟨hr,ho,hp⟩ := hL word hword
    exact ⟨restrict_limit hsubL hSl word hword (fun j => (hs j).2.2.2.1.of_le (by norm_num)) hr,
      restrict_limit hsubL hSl word hword hω ho,
      restrict_limit hsubL hSl word hword (fun j => (hs j).2.2.2.2.1) hp⟩
  · intro j hj
    obtain ⟨hr,ho,hp⟩ := hR j hj
    have hword : (List.replicate j false).length ≤ 2 := by simpa using hj
    exact ⟨restrict_limit hsubR hSr _ hword (fun j => (hs j).2.2.2.1.of_le (by norm_num)) hr,
      restrict_limit hsubR hSr _ hword hω ho,
      restrict_limit hsubR hSr _ hword (fun j => (hs j).2.2.2.2.1) hp⟩


private theorem corner_uniform_bound {S : Set (ℝ × ℝ)} {F : Option ℕ → ℝ × ℝ → ℝ}
    (hS : IsCompact S) (hF : ∀ j, ContinuousOn (F j) S)
    (hlim : TendstoUniformlyOn (fun n => F (some n)) (F none) atTop S) :
    ∃ B ≥ 0, ∀ j, ∀ p ∈ S, |F j p| ≤ B := by
  have bound (j : Option ℕ) : ∃ C ≥ 0, ∀ p ∈ S, |F j p| ≤ C := by
    obtain ⟨C,hC⟩ := hS.bddAbove_image (hF j).abs
    exact ⟨max 0 C,le_max_left _ _,fun p hp => (hC (mem_image_of_mem _ hp)).trans (le_max_right _ _)⟩
  choose C hC hC' using bound
  rw [Metric.tendstoUniformlyOn_iff] at hlim
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hlim 1 zero_lt_one)
  let B := 1 + C none + ∑ n ∈ Finset.range N, C (some n)
  have hbase : C none + 1 ≤ B := by
    have hsum : 0 ≤ ∑ n ∈ Finset.range N, C (some n) :=
      Finset.sum_nonneg (fun n _ => hC (some n))
    dsimp only [B]
    linarith
  refine ⟨B,(by linarith [hC none]),?_⟩
  intro j p hp
  rcases j with _ | n
  · exact (hC' _ p hp).trans (by linarith)
  · by_cases hn : N ≤ n
    · have hd := hN n hn p hp
      rw [Real.dist_eq,abs_sub_comm] at hd
      have hh := abs_sub_abs_le_abs_sub (F (some n) p) (F none p)
      linarith [hC' none p hp]
    · have hx : n ∈ Finset.range N := Finset.mem_range.mpr (lt_of_not_ge hn)
      have hh := Finset.single_le_sum (f := fun n => C (some n))
        (fun k _ => hC (some k)) hx
      exact (hC' _ p hp).trans (hh.trans (by dsimp only [B]; linarith [hC none]))

/-- A convergent sequence of characteristic edge jets provides its own
uniform edge bounds. This gives corner convergence without a quantitative
bound supplied separately for the sequence. -/
theorem bndThmp_corner_limit_of_edges {Λ w : ℝ}
    {c : Option ℕ → ℝ} {Ω r φ : Option ℕ → ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (hw : 0 < w) :
    let D := fun j => bncQuadrant (c j) w
    let ω := fun j p => Real.log (Ω j p)
    let T := AxcK3Verified.quadrant w
    let τ := fun j => bnc0906Translate (c j)
    let L := Icc 0 w ×ˢ ({0} : Set ℝ)
    let R := ({0} : Set ℝ) ×ˢ Icc 0 w
    (∀ j, IsDoubleNullSolution 2 Λ (D j) (Ω j) (r j) (φ j)) →
    (∀ j, r j (c j,c j) = 0 ∧ partialU (D j) (r j) (c j,c j) = -(1/2:ℝ) ∧
      partialV (D j) (r j) (c j,c j) = 1/2) →
    (∀ word : List Bool, word.length ≤ 2 →
      TendstoUniformlyOn (fun k => wordPartial T word (r (some k) ∘ τ (some k)))
        (wordPartial T word (r none ∘ τ none)) atTop L ∧
      TendstoUniformlyOn (fun k => wordPartial T word (ω (some k) ∘ τ (some k)))
        (wordPartial T word (ω none ∘ τ none)) atTop L ∧
      TendstoUniformlyOn (fun k => wordPartial T word (φ (some k) ∘ τ (some k)))
        (wordPartial T word (φ none ∘ τ none)) atTop L) →
    (∀ j ≤ 2,
      TendstoUniformlyOn (fun k => wordPartial T (List.replicate j false) (r (some k) ∘ τ (some k)))
        (wordPartial T (List.replicate j false) (r none ∘ τ none)) atTop R ∧
      TendstoUniformlyOn (fun k => wordPartial T (List.replicate j false) (ω (some k) ∘ τ (some k)))
        (wordPartial T (List.replicate j false) (ω none ∘ τ none)) atTop R ∧
      TendstoUniformlyOn (fun k => wordPartial T (List.replicate j false) (φ (some k) ∘ τ (some k)))
        (wordPartial T (List.replicate j false) (φ none ∘ τ none)) atTop R) →
    let shift := fun j (p : ℝ × ℝ) => (p.1+c j,p.2+c j)
    ∃ η ∈ Ioc 0 w,
      UniformJetLimit 3 (bncQuadrant 0 η) (fun k => r (some k) ∘ shift (some k)) (r none ∘ shift none) ∧
      UniformJetLimit 2 (bncQuadrant 0 η) (fun k => ω (some k) ∘ shift (some k)) (ω none ∘ shift none) ∧
      UniformJetLimit 2 (bncQuadrant 0 η) (fun k => φ (some k) ∘ shift (some k)) (φ none ∘ shift none) := by
  intro D ω T τ L R hs hv hL hR shift
  have hmap (j : Option ℕ) : MapsTo (τ j) T (D j) := fun _ hp => corner_translate_mem hp
  have hzero : (0 : ℝ) ∈ Icc 0 w := ⟨le_rfl,hw.le⟩
  have hl : L ⊆ T := fun _ hp => ⟨hp.1,(mem_singleton_iff.mp hp.2).symm ▸ hzero⟩
  have hr : R ⊆ T := fun _ hp => ⟨(mem_singleton_iff.mp hp.1).symm ▸ hzero,hp.2⟩
  have hω (j : Option ℕ) : ContDiffOn ℝ 2 (ω j) (D j) :=
    (hs j).2.2.1.log (fun p hp => ((hs j).2.2.2.2.2.1 p hp).ne')
  have hφ (j : Option ℕ) : ContDiffOn ℝ 2 (φ j) (D j) := (hs j).2.2.2.2.1
  have unreflect_bound {E : Set (ℝ × ℝ)} (hE : IsCompact E) (hET : E ⊆ T)
      {F : Option ℕ → ℝ × ℝ → ℝ} (hF : ∀ j, ContDiffOn ℝ 2 (F j) (D j))
      (word : List Bool) (hwrd : word.length ≤ 2)
      (hf : TendstoUniformlyOn (fun k => wordPartial T word (F (some k) ∘ τ (some k)))
        (wordPartial T word (F none ∘ τ none)) atTop E) :
      ∃ C ≥ 0, ∀ j, ∀ p ∈ E, |wordPartial (D j) word (F j) (τ j p)| ≤ C := by
    have hT := Bnc181.uniqueDiffOn_quadrant hw
    have hreg (j : Option ℕ) : ContDiffOn ℝ word.length (F j ∘ τ j) T :=
      ((hF j).of_le (by exact_mod_cast hwrd)).comp
        (by
          change ContDiffOn ℝ word.length (fun p : ℝ × ℝ => (c j-p.1,c j+p.2)) T
          fun_prop) (hmap j)
    obtain ⟨C,hC,h⟩ := corner_uniform_bound hE
      (fun j => ((Gt10Ck.contDiffOn_wordPartial hT word 0
        (by simpa using hreg j)).continuousOn).mono hET) hf
    refine ⟨C,hC,fun j p hp => ?_⟩
    have hh := h j p hp
    rw [bnc0906_translated_words hT (hs j).2.1 (hmap j) word
      ((hF j).of_le (by exact_mod_cast hwrd)) (hET hp),
      abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul] at hh
    exact hh
  have hLc : IsCompact L := isCompact_Icc.prod isCompact_singleton
  have hRc : IsCompact R := isCompact_singleton.prod isCompact_Icc
  let W := {word : List Bool // word.length ≤ 2}
  let _ : Fintype W := (List.finite_length_le Bool 2).fintype
  choose Cω hCω hbω using fun w : W => unreflect_bound hLc hl hω w.1 w.2 (hL w.1 w.2).2.1
  choose Cφ hCφ hbφ using fun w : W => unreflect_bound hLc hl hφ w.1 w.2 (hL w.1 w.2).2.2
  choose Aω hAω haω using fun d : Fin 3 => unreflect_bound hRc hr hω
    (List.replicate d.val false) (by simpa using (show d.val ≤ 2 by omega)) (hR d.val (by omega)).2.1
  choose Aφ hAφ haφ using fun d : Fin 3 => unreflect_bound hRc hr hφ
    (List.replicate d.val false) (by simpa using (show d.val ≤ 2 by omega)) (hR d.val (by omega)).2.2
  let B := (∑ w : W, (Cω w + Cφ w)) + ∑ d : Fin 3, (Aω d + Aφ d)
  have hB₁ := Finset.sum_nonneg (s := (Finset.univ : Finset W))
    (fun w _ => add_nonneg (hCω w) (hCφ w))
  have hB₂ := Finset.sum_nonneg (s := (Finset.univ : Finset (Fin 3)))
    (fun d _ => add_nonneg (hAω d) (hAφ d))
  have hB : 0 ≤ B := add_nonneg hB₁ hB₂
  have hC (w : W) : Cω w ≤ B ∧ Cφ w ≤ B := by
    have h := Finset.single_le_sum (f := fun w => Cω w + Cφ w)
      (fun v _ => add_nonneg (hCω v) (hCφ v)) (Finset.mem_univ w)
    dsimp only [B]
    exact ⟨by linarith [hCφ w],by linarith [hCω w]⟩
  have hA (d : Fin 3) : Aω d ≤ B ∧ Aφ d ≤ B := by
    have h := Finset.single_le_sum (f := fun d => Aω d + Aφ d)
      (fun v _ => add_nonneg (hAω v) (hAφ v)) (Finset.mem_univ d)
    dsimp only [B]
    exact ⟨by linarith [hAφ d],by linarith [hAω d]⟩
  refine bndThmp_corner_limit (i := some) (i₀ := none) hΛ hw hB hs ?_ ?_ ?_ hL hR
  · intro j
    have hpt : ((0,0) : ℝ × ℝ) ∈ L := ⟨⟨le_rfl,hw.le⟩,rfl⟩
    have h₁ := (hbφ ⟨[],by decide⟩ j _ hpt).trans (hC ⟨[],by decide⟩).2
    have h₂ := (hbω ⟨[],by decide⟩ j _ hpt).trans (hC ⟨[],by decide⟩).1
    have hp : τ j (0,0) = (c j,c j) := by simp [τ,bnc0906Translate]
    rw [hp] at h₁ h₂
    exact ⟨(hv j).1,(hv j).2.1,(hv j).2.2,h₁,h₂⟩
  · intro j u hu
    have hpt : (c j-u,0) ∈ L := ⟨⟨by linarith [hu.2],by linarith [hu.1]⟩,rfl⟩
    have hp : τ j (c j-u,0) = (u,c j) := by simp [τ,bnc0906Translate]
    have ph (w : W) := (hbφ w j _ hpt).trans (hC w).2
    have om (w : W) := (hbω w j _ hpt).trans (hC w).1
    simp only [hp] at ph om
    exact ⟨ph ⟨[true],by decide⟩,ph ⟨[true,true],by decide⟩,ph ⟨[true,false],by decide⟩,
      om ⟨[true],by decide⟩,om ⟨[true,true],by decide⟩⟩
  · intro j v hv'
    have hpt : (0,v-c j) ∈ R := ⟨rfl,⟨by linarith [hv'.1],by linarith [hv'.2]⟩⟩
    have hp : τ j (0,v-c j) = (c j,v) := by simp [τ,bnc0906Translate]
    have ph (d : Fin 3) := (haφ d j _ hpt).trans (hA d).2
    have om (d : Fin 3) := (haω d j _ hpt).trans (hA d).1
    simp only [hp] at ph om
    exact ⟨ph 1,ph 2,om 1,om 2⟩

end CriticalCollapse.Cond
