module

public import CriticalCollapse.Proofs.BnChainE.CornerSource
public import CriticalCollapse.Proofs.CextO.Locality

@[expose] public section
namespace CriticalCollapse.FrontierW83

open Set Filter Topology GGGou2 GtCt14 BnChainD BnChainE

/-- Graph node BND-NC. Each of the two closed
corner pieces is approached by its interior. -/
theorem nearCorner_denseInterior {d δ η : ℝ} (hd : 0 < d) (hδ : 0 < δ) (hη : 0 < η) :
    bndNcWindow d δ η ⊆ closure (interior (bndNcWindow d δ η)) := by
  let S : Set (ℝ × ℝ) := {p | p.2 ≤ 0 ∧ 0 ≤ p.1+p.2 ∧ p.1+p.2 ≤ δ ∧ p.1 ≤ d}
  let T : Set (ℝ × ℝ) := Icc 0 η ×ˢ Icc 0 η
  let N : Set (ℝ × ℝ) := {p | p.2 < 0 ∧ 0 < p.1+p.2 ∧ p.1+p.2 < δ ∧ p.1 < d}
  have hN : IsOpen N := (isOpen_lt continuous_snd continuous_const).inter
    ((isOpen_lt continuous_const (continuous_fst.add continuous_snd)).inter
      ((isOpen_lt (continuous_fst.add continuous_snd) continuous_const).inter
        (isOpen_lt continuous_fst continuous_const)))
  have hNS : N ⊆ S := fun p hp => ⟨hp.1.le,hp.2.1.le,hp.2.2.1.le,hp.2.2.2.le⟩
  let t := min d δ / 4
  have ht : 0 < t := div_pos (lt_min hd hδ) (by norm_num)
  have htd : 4*t ≤ d := by dsimp [t]; linarith [min_le_left d δ]
  have htδ : 4*t ≤ δ := by dsimp [t]; linarith [min_le_right d δ]
  have htn : (2*t,-t) ∈ N := by
    change -t < 0 ∧ 0 < 2*t + -t ∧ 2*t + -t < δ ∧ 2*t < d
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  have hcv : Convex ℝ S :=
    (convex_halfSpace_le (LinearMap.snd ℝ ℝ ℝ).isLinear 0).inter
      ((convex_halfSpace_ge ((LinearMap.fst ℝ ℝ ℝ)+(LinearMap.snd ℝ ℝ ℝ)).isLinear 0).inter
        ((convex_halfSpace_le ((LinearMap.fst ℝ ℝ ℝ)+(LinearMap.snd ℝ ℝ ℝ)).isLinear δ).inter
          (convex_halfSpace_le (LinearMap.fst ℝ ℝ ℝ).isLinear d)))
  have hS : S ⊆ closure (interior S) := by
    rw [hcv.closure_interior_eq_closure_of_nonempty_interior
      ⟨_, interior_maximal hNS hN htn⟩]
    exact subset_closure
  have hT : T ⊆ closure (interior T) := by
    dsimp [T]
    rw [interior_prod_eq,closure_prod_eq,closure_interior_Icc hη.ne]
  intro p hp
  exact hp.elim (fun hp => closure_mono (interior_mono (subset_union_left (t := T))) (hS hp))
    (fun hp => closure_mono (interior_mono (subset_union_right (s := S))) (hT hp))

/-- Graph node BND-NC. The corner jet limit
restricts to a smaller regular closed window by coincidence on its open
interior and continuity of its own jets up to its boundary. -/
theorem nearCorner_restrictJets {S T : Set (ℝ × ℝ)} {k : ℕ}
    {fn : ℕ → ℝ × ℝ → ℝ} {f : ℝ × ℝ → ℝ}
    (hST : S ⊆ T) (hS : UniqueDiffOn ℝ S) (hdense : S ⊆ closure (interior S))
    (hfn : ∀ n, ContDiffOn ℝ k (fn n) S) (hf : ContDiffOn ℝ k f S)
    (hlim : UniformJetLimit k T fn f) : UniformJetLimit k S fn f := by
  have wordGerm (w : List Bool) (g : ℝ × ℝ → ℝ) :
      EqOn (wordPartial S w g) (wordPartial T w g) (interior S) := by
    induction w with
    | nil => exact fun _ _ => rfl
    | cons b w ih =>
      intro p hp
      have hnh : interior S ∈ 𝓝 p := isOpen_interior.mem_nhds hp
      have hs : S ∈ 𝓝 p := mem_of_superset hnh interior_subset
      have ht : T ∈ 𝓝 p := mem_of_superset hs hST
      have hst := (eventuallyEqSet_univ.mpr hs).trans (eventuallyEqSet_univ.mpr ht).symm
      have he : wordPartial S w g =ᶠ[𝓝[S] p] wordPartial T w g :=
        (Filter.Eventually.mono hnh (fun _ h => ih h)).filter_mono nhdsWithin_le_nhds
      cases b
      · exact CextO.partialV_germ_eq hst he (ih hp)
      · exact CextO.partialU_germ_eq hst he (ih hp)
  apply bnc0906_uniformJetLimit_iff_words.mpr
  intro w hw
  have horder : (w.length : WithTop ℕ∞) ≤ k := by exact_mod_cast hw
  have continuous (g : ℝ × ℝ → ℝ) (hg : ContDiffOn ℝ k g S) :
      ContinuousOn (wordPartial S w g) S :=
    (Gt10Ck.contDiffOn_wordPartial hS w 0 (by simpa using hg.of_le horder)).continuousOn
  rw [Metric.tendstoUniformlyOn_iff]
  intro e he
  have ht := Metric.tendstoUniformlyOn_iff.mp
    (bnc0906_uniformJetLimit_iff_words.mp hlim w hw) (e/2) (half_pos he)
  filter_upwards [ht] with n hn p hp
  have hd : ContinuousWithinAt
      (fun q => dist (wordPartial S w f q) (wordPartial S w (fn n) q)) (interior S) p :=
    ContinuousWithinAt.mono ((continuous f hf p hp).dist (continuous (fn n) (hfn n) p hp)) interior_subset
  have hle := ContinuousWithinAt.closure_le (hdense hp) hd continuousWithinAt_const
    (fun q hq => by
      rw [wordGerm w f hq,wordGerm w (fn n) hq]
      exact (hn q (hST (interior_subset hq))).le)
  exact hle.trans_lt (half_lt_self he)

end CriticalCollapse.FrontierW83
