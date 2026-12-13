module

public import CriticalCollapse.Proofs.BnChainD.BulkFromWindow
public import CriticalCollapse.Proofs.BnChainD.BulkInitialValues

@[expose] public section
set_option autoImplicit false

namespace CriticalCollapse.BnChainD

open Set Filter Topology BnChainC Bnc181 GGGou2 GtCt14 Elem CentreExt

/-- Graph nodes BNC09-06 and BNC09-07.
The fixed left strip and translated corner set cover the initial
transport curve. The moving terminal endpoint is parametrized by
clamping the ingoing coordinate and keeping the outgoing offset. -/
private theorem extended_initial_curve_limit
    {a c d δ η : ℝ} {cn : ℕ → ℝ}
    (hδ : 0 < δ) (hδd : δ ≤ d) (hdη : d ≤ η)
    (hc : Tendsto cn atTop (𝓝 c)) {fn : ℕ → ℝ × ℝ → ℝ} {f : ℝ × ℝ → ℝ} :
    let W : Set (ℝ × ℝ) :=
      {p | p.2 ≤ 0 ∧ 0 ≤ p.1+p.2 ∧ p.1+p.2 ≤ δ ∧ p.1 ≤ d} ∪
        (Icc 0 η ×ˢ Icc 0 η)
    let L := leftStrip a c δ ∩ {p | p.1 ≤ c-d/2}
    ContinuousOn (f ∘ bnc0906Translate c) W →
    TendstoUniformlyOn (fun n => fn n ∘ bnc0906Translate (cn n))
      (f ∘ bnc0906Translate c) atTop W →
    TendstoUniformlyOn fn f atTop L →
    TendstoUniformlyOn (fun n u => fn n (min u (cn n),min u (cn n)+δ/2))
      (fun u => f (min u c,min u c+δ/2)) atTop (Ici a) := by
  intro W L hf hW hL
  let un := fun n u => min u (cn n)
  let zn := fun n u => (cn n-un n u,un n u+δ/2-cn n)
  let z := fun u => (c-min u c,min u c+δ/2-c)
  have hd := hδ.trans_le hδd
  have hcompact : IsCompact W := by
    have hbox : IsCompact (Icc 0 d ×ˢ Icc (-d) 0) := isCompact_Icc.prod isCompact_Icc
    refine (hbox.of_isClosed_subset ?_ ?_).union
      (isCompact_Icc.prod isCompact_Icc)
    · exact (isClosed_le continuous_snd continuous_const).inter
        ((isClosed_le continuous_const (continuous_fst.add continuous_snd)).inter
          ((isClosed_le (continuous_fst.add continuous_snd) continuous_const).inter
            (isClosed_le continuous_fst continuous_const)))
    · intro p hp
      change p.2 ≤ 0 ∧ 0 ≤ p.1+p.2 ∧ p.1+p.2 ≤ δ ∧ p.1 ≤ d at hp
      exact (show p ∈ Icc 0 d ×ˢ Icc (-d) 0 from
        ⟨⟨by linarith [hp.1,hp.2.1],hp.2.2.2⟩,
          ⟨by linarith [hp.2.1,hp.2.2.2],hp.1⟩⟩)
  have mem (x y : ℝ) (hx : 0 ≤ x) (hxd : x ≤ d) (hs : x+y=δ/2) : (x,y) ∈ W := by
    rcases le_total y 0 with hy | hy
    · exact Or.inl ⟨hy,by linarith,by linarith,hxd⟩
    · exact Or.inr ⟨⟨hx,hxd.trans hdη⟩,⟨hy,by linarith⟩⟩
  have hdist (n : ℕ) (u : ℝ) : dist (z u) (zn n u) ≤ |cn n-c| := by
    have hx : c-min u c = max 0 (c-u) := by
      rcases le_total u c with hu | hu
      · rw [min_eq_left hu,max_eq_right (sub_nonneg.mpr hu)]
      · rw [min_eq_right hu,sub_self,max_eq_left (sub_nonpos.mpr hu)]
    have hy : cn n-min u (cn n) = max 0 (cn n-u) := by
      rcases le_total u (cn n) with hu | hu
      · rw [min_eq_left hu,max_eq_right (sub_nonneg.mpr hu)]
      · rw [min_eq_right hu,sub_self,max_eq_left (sub_nonpos.mpr hu)]
    have hchange : |(c-min u c)-(cn n-un n u)| ≤ |cn n-c| := by
      change |(c-min u c)-(cn n-min u (cn n))| ≤ |cn n-c|
      rw [hx,hy]
      apply abs_le.mpr
      constructor
      · have bound : max 0 (cn n-u) ≤ max 0 (c-u)+|cn n-c| :=
          max_le (by linarith [le_max_left 0 (c-u),abs_nonneg (cn n-c)])
            (by linarith [le_max_right 0 (c-u),le_abs_self (cn n-c)])
        linarith
      · apply sub_le_iff_le_add.mpr
        apply max_le
        · linarith [le_max_left 0 (cn n-u),abs_nonneg (cn n-c)]
        · linarith [le_max_right 0 (cn n-u),neg_le_abs (cn n-c)]
    have hy' : min u c+δ/2-c-(un n u+δ/2-cn n) =
        -((c-min u c)-(cn n-un n u)) := by ring
    simpa only [z,zn,Prod.dist_eq,Real.dist_eq,hy',abs_neg,max_self] using hchange
  have cancel₀ (u : ℝ) : bnc0906Translate c (z u)=(min u c,min u c+δ/2) := by
    ext <;> dsimp [bnc0906Translate,z] <;> ring
  have cancel (n : ℕ) (u : ℝ) : bnc0906Translate (cn n) (zn n u)=(un n u,un n u+δ/2) := by
    ext <;> dsimp [bnc0906Translate,zn] <;> ring
  rw [Metric.tendstoUniformlyOn_iff]
  intro ρ hρ
  obtain ⟨e,he,hcont⟩ := Metric.uniformContinuousOn_iff.mp
    (hcompact.uniformContinuousOn_of_continuous hf) (ρ/2) (half_pos hρ)
  filter_upwards [Metric.tendsto_nhds.mp hc (min e (d/2)) (lt_min he (half_pos hd)),
    Metric.tendstoUniformlyOn_iff.mp hW (ρ/2) (half_pos hρ),
    Metric.tendstoUniformlyOn_iff.mp hL ρ hρ] with n hn hnW hnL u hu
  have hnear : |cn n-c| < min e (d/2) := by simpa only [Real.dist_eq] using hn
  have hdisplacement := hnear.trans_le (min_le_right _ _)
  by_cases hfar : u ≤ c-d/2
  · have hu' : u ≤ cn n := by linarith [(abs_lt.mp hdisplacement).1]
    have hp : (u,u+δ/2) ∈ L := by
      change ((a ≤ u ∧ u ≤ u+δ/2 ∧ u+δ/2 ≤ c) ∧ u+δ/2-u ≤ δ) ∧ u ≤ c-d/2
      exact ⟨⟨⟨hu,by linarith,by linarith⟩,by linarith⟩,hfar⟩
    simpa only [min_eq_left hu',min_eq_left (show u ≤ c by linarith)] using hnL _ hp
  · have hzn : zn n u ∈ W := by
      apply mem _ _ (sub_nonneg.mpr (min_le_right _ _))
      · change cn n-min u (cn n) ≤ d
        rcases le_total u (cn n) with h | h
        · rw [min_eq_left h]
          linarith [(abs_lt.mp hdisplacement).2]
        · rw [min_eq_right h,sub_self]
          exact hd.le
      · change cn n-un n u+(un n u+δ/2-cn n)=δ/2
        ring
    have hmin : c-d/2 ≤ min u c := le_min (le_of_not_ge hfar) (by linarith)
    have hz : z u ∈ W := mem (c-min u c) (min u c+δ/2-c) (sub_nonneg.mpr (min_le_right _ _))
      (by linarith) (by ring)
    have ha := hcont _ hz _ hzn
      ((hdist n u).trans_lt (hnear.trans_le (min_le_left _ _)))
    have hb := hnW _ hzn
    simp only [Function.comp_def,cancel₀,cancel] at ha hb
    change dist (f (min u c,min u c+δ/2)) (fn n (un n u,un n u+δ/2)) < ρ
    exact (dist_triangle _ (f (bnc0906Translate c (zn n u))) _).trans_lt
      ((add_lt_add ha hb).trans_eq (add_halves ρ))


/-- Graph nodes BNC09-06 and BNC09-07 ( and L.371–373).
The translated closed-window limit and the ambient far-left jet limit
supply all starting-characteristic jets through order two. The words are
taken in the actual moving polygons before evaluating at the clamped points. -/
private theorem extended_initial_word_limits
    {a c d δ η : ℝ} {cn : ℕ → ℝ}
    {D : Set (ℝ × ℝ)} {Dn : ℕ → Set (ℝ × ℝ)}
    {fn : ℕ → ℝ × ℝ → ℝ} {f : ℝ × ℝ → ℝ}
    (hδ : 0 < δ) (hδd : δ ≤ d) (hdη : d ≤ η)
    (hc : Tendsto cn atTop (𝓝 c))
    (hD : UniqueDiffOn ℝ D) (hDn : ∀ n, UniqueDiffOn ℝ (Dn n))
    (hf : ContDiffOn ℝ 2 f D) (hfn : ∀ n, ContDiffOn ℝ 2 (fn n) (Dn n)) :
    let W : Set (ℝ × ℝ) :=
      {p | p.2 ≤ 0 ∧ 0 ≤ p.1+p.2 ∧ p.1+p.2 ≤ δ ∧ p.1 ≤ d} ∪
        (Icc 0 η ×ˢ Icc 0 η)
    let L := leftStrip a c δ ∩ {p | p.1 ≤ c-d/2}
    UniqueDiffOn ℝ W →
    MapsTo (bnc0906Translate c) W D →
    (∀ n, MapsTo (bnc0906Translate (cn n)) W (Dn n)) →
    UniformJetLimit 2 W (fun n => fn n ∘ bnc0906Translate (cn n))
      (f ∘ bnc0906Translate c) →
    (∀ w : List Bool, w.length ≤ 2 →
      TendstoUniformlyOn (fun n => wordPartial (Dn n) w (fn n))
        (wordPartial D w f) atTop L) →
    ∀ w : List Bool, w.length ≤ 2 →
      TendstoUniformlyOn
        (fun n u => wordPartial (Dn n) w (fn n) (min u (cn n), min u (cn n)+δ/2))
        (fun u => wordPartial D w f (min u c,min u c+δ/2)) atTop (Ici a) := by
  intro W L hW hm hmn hlimit hleft w hw
  have hkw : (w.length : WithTop ℕ∞) ≤ 2 := by exact_mod_cast hw
  have hword := Gt10Ck.contDiffOn_wordPartial hD w 0
    (by simpa using hf.of_le hkw)
  have hcont : ContinuousOn (wordPartial D w f ∘ bnc0906Translate c) W :=
    hword.continuousOn.comp (by unfold bnc0906Translate; fun_prop) hm
  have htranslated := (bnc0906_translated_jet_limit_iff hW hD hDn hm hmn hfn hf).mp hlimit
  exact extended_initial_curve_limit hδ hδd hdη hc hcont
    (htranslated w hw) (hleft w hw)


/-- Graph nodes BNC09-06 and BNC09-07 ( and L.371–373).
On the starting characteristic the two transported pure second jets
converge uniformly. This uses the physical lapse and scalar limits on
the translated window and the ambient scalar and log-lapse limits on
the far-left strip. The logarithmic conversion is taken on the closed
window before transferring the jets back to the moving polygons. -/
private theorem extended_physical_initial_limits
    {a c d δ η Λ : ℝ} {cn : ℕ → ℝ}
    {D : Set (ℝ × ℝ)} {Dn : ℕ → Set (ℝ × ℝ)}
    {Ωn rn φn : ℕ → ℝ × ℝ → ℝ} {Ω r φ : ℝ × ℝ → ℝ}
    (hδ : 0 < δ) (hδd : δ ≤ d) (hdη : d ≤ η)
    (hc : Tendsto cn atTop (𝓝 c))
    (hsol : IsDoubleNullSolution 3 Λ D Ω r φ)
    (hsoln : ∀ n, IsDoubleNullSolution 3 Λ (Dn n) (Ωn n) (rn n) (φn n)) :
    let ω := fun p => Real.log (Ω p)
    let ωn := fun n p => Real.log (Ωn n p)
    let W : Set (ℝ × ℝ) :=
      {p | p.2 ≤ 0 ∧ 0 ≤ p.1+p.2 ∧ p.1+p.2 ≤ δ ∧ p.1 ≤ d} ∪
        (Icc 0 η ×ˢ Icc 0 η)
    let L := leftStrip a c δ ∩ {p | p.1 ≤ c-d/2}
    let τ := fun n => bnc0906Translate (cn n)
    let τ₀ := bnc0906Translate c
    UniqueDiffOn ℝ W →
    MapsTo τ₀ W D →
    (∀ n, MapsTo (τ n) W (Dn n)) →
    UniformJetLimit 2 W (fun n => Ωn n ∘ τ n) (Ω ∘ τ₀) →
    UniformJetLimit 2 W (fun n => φn n ∘ τ n) (φ ∘ τ₀) →
    (∀ w : List Bool, w.length ≤ 2 →
      TendstoUniformlyOn (fun n => wordPartial (Dn n) w (ωn n))
        (wordPartial D w ω) atTop L) →
    (∀ w : List Bool, w.length ≤ 2 →
      TendstoUniformlyOn (fun n => wordPartial (Dn n) w (φn n))
        (wordPartial D w φ) atTop L) →
    TendstoUniformlyOn
      (fun n u => partialU (Dn n) (partialU (Dn n) (φn n))
        (min u (cn n), min u (cn n)+δ/2))
      (fun u => partialU D (partialU D φ) (min u c,min u c+δ/2)) atTop (Ici a) ∧
    TendstoUniformlyOn
      (fun n u => partialU (Dn n) (partialU (Dn n) (ωn n))
        (min u (cn n), min u (cn n)+δ/2))
      (fun u => partialU D (partialU D ω) (min u c,min u c+δ/2)) atTop (Ici a) := by
  intro ω ωn W L τ τ₀ hW hm hmn hΩ hφ hωleft hφleft
  have hWc : IsCompact W := by
    have hbox : IsCompact (Icc 0 d ×ˢ Icc (-d) 0) := isCompact_Icc.prod isCompact_Icc
    refine (hbox.of_isClosed_subset ?_ ?_).union (isCompact_Icc.prod isCompact_Icc)
    · exact (isClosed_le continuous_snd continuous_const).inter
        ((isClosed_le continuous_const (continuous_fst.add continuous_snd)).inter
          ((isClosed_le (continuous_fst.add continuous_snd) continuous_const).inter
            (isClosed_le continuous_fst continuous_const)))
    · rintro ⟨x,y⟩ ⟨hy,hxy,_,hx⟩
      exact ⟨⟨by linarith,hx⟩,⟨by linarith,hy⟩⟩
  have hreg : ContDiffOn ℝ 2 Ω D := hsol.2.2.1.of_le (by norm_num)
  have hregn (n : ℕ) : ContDiffOn ℝ 2 (Ωn n) (Dn n) :=
    (hsoln n).2.2.1.of_le (by norm_num)
  have hpos (p : ℝ × ℝ) (hp : p ∈ D) : 0 < Ω p := hsol.2.2.2.2.2.1 p hp
  have hposn (n : ℕ) (p : ℝ × ℝ) (hp : p ∈ Dn n) : 0 < Ωn n p :=
    (hsoln n).2.2.2.2.2.1 p hp
  have hω : UniformJetLimit 2 W (fun n => ωn n ∘ τ n) (ω ∘ τ₀) :=
    bnc0907_log_lapse_jet_limit hWc hW
      (fun n => (hregn n).comp (by
        change ContDiffOn ℝ 2 (fun p : ℝ × ℝ => (cn n-p.1, cn n+p.2)) W
        fun_prop) (hmn n))
      (hreg.comp (by
        change ContDiffOn ℝ 2 (fun p : ℝ × ℝ => (c-p.1, c+p.2)) W
        fun_prop) hm)
      (fun n p hp => hposn n _ (hmn n hp)) (fun p hp => hpos _ (hm hp)) hΩ
  have hωreg : ContDiffOn ℝ 2 ω D := hreg.log (fun p hp => (hpos p hp).ne')
  have hωregn (n : ℕ) : ContDiffOn ℝ 2 (ωn n) (Dn n) :=
    (hregn n).log (fun p hp => (hposn n p hp).ne')
  exact ⟨extended_initial_word_limits hδ hδd hdη hc hsol.2.1
      (fun n => (hsoln n).2.1) (hsol.2.2.2.2.1.of_le (by norm_num))
      (fun n => (hsoln n).2.2.2.2.1.of_le (by norm_num))
      hW hm hmn hφ hφleft [true,true] (by decide),
    extended_initial_word_limits hδ hδd hdη hc hsol.2.1
      (fun n => (hsoln n).2.1) hωreg hωregn hW hm hmn hω hωleft [true,true] (by decide)⟩


/-- Graph node BNC09-07. The fixed left strip
has interior even after imposing the clearance from the top. -/
private theorem bulk_fixed_left_geometry {a c d δ : ℝ}
    (ha : a < c-d/2) (hd : 0 < d) (hδ : 0 < δ) :
    let L := leftStrip a c δ ∩ {p | p.1 ≤ c-d/2}
    IsCompact L ∧ UniqueDiffOn ℝ L := by
  intro L
  let Δ := (LinearMap.snd ℝ ℝ ℝ) - (LinearMap.fst ℝ ℝ ℝ)
  refine ⟨((LocPos.isCompact_centreTriangle a c).inter_right
    (isClosed_le (continuous_snd.sub continuous_fst) continuous_const)).inter_right
    (isClosed_le continuous_fst continuous_const), ?_⟩
  apply uniqueDiffOn_convex (((convex_centreTriangle a c).inter
    (convex_halfSpace_le Δ.isLinear δ)).inter
    (convex_halfSpace_le (LinearMap.fst ℝ ℝ ℝ).isLinear (c-d/2)))
  let O : Set (ℝ × ℝ) := {p | a < p.1} ∩ {p | p.1 < p.2} ∩
    {p | p.2 < c} ∩ {p | p.2-p.1 < δ} ∩ {p | p.1 < c-d/2}
  have hO : IsOpen O := ((((isOpen_lt continuous_const continuous_fst).inter
    (isOpen_lt continuous_fst continuous_snd)).inter
    (isOpen_lt continuous_snd continuous_const)).inter
    (isOpen_lt (continuous_snd.sub continuous_fst) continuous_const)).inter
    (isOpen_lt continuous_fst continuous_const)
  have hOL : O ⊆ L := by
    intro p hp
    simp only [O, mem_inter_iff, mem_ofPred_eq] at hp
    obtain ⟨⟨⟨⟨h₁,h₂⟩,h₃⟩,h₄⟩,h₅⟩ := hp
    exact ⟨⟨⟨h₁.le,h₂.le,h₃.le⟩,h₄.le⟩,h₅.le⟩
  let t := min (c-d/2-a) δ / 4
  have ht : 0 < t := div_pos (lt_min (sub_pos.mpr ha) hδ) (by norm_num)
  have ht₁ : 4*t ≤ c-d/2-a := by dsimp [t]; linarith [min_le_left (c-d/2-a) δ]
  have ht₂ : 4*t ≤ δ := by dsimp [t]; linarith [min_le_right (c-d/2-a) δ]
  refine ⟨(a+t,a+2*t), (interior_maximal hOL hO) ?_⟩
  simp only [O, mem_inter_iff, mem_ofPred_eq]
  exact ⟨⟨⟨⟨by linarith,by linarith⟩,by linarith⟩,by linarith⟩,by linarith⟩

/-- Graph node BNC09-07. The left part and
quadrant of the translated window both have uniquely defined within jets. -/
private theorem bulk_corner_window_uniqueDiff {η : ℝ} (hη : 0 < η) :
    UniqueDiffOn ℝ ({p : ℝ × ℝ | p.2 ≤ 0 ∧ 0 ≤ p.1+p.2 ∧ p.1+p.2 ≤ η ∧ p.1 ≤ η} ∪
      (Icc 0 η ×ˢ Icc 0 η)) := by
  let L : Set (ℝ × ℝ) := {p | p.2 ≤ 0 ∧ 0 ≤ p.1+p.2 ∧ p.1+p.2 ≤ η ∧ p.1 ≤ η}
  let sumCoords := (LinearMap.fst ℝ ℝ ℝ) + (LinearMap.snd ℝ ℝ ℝ)
  have hL : Convex ℝ L := (convex_halfSpace_le (LinearMap.snd ℝ ℝ ℝ).isLinear 0).inter
    ((convex_halfSpace_ge sumCoords.isLinear 0).inter
      ((convex_halfSpace_le sumCoords.isLinear η).inter
        (convex_halfSpace_le (LinearMap.fst ℝ ℝ ℝ).isLinear η)))
  have huL : UniqueDiffOn ℝ L := by
    apply uniqueDiffOn_convex hL
    let O : Set (ℝ × ℝ) := {p | p.2 < 0} ∩ {p | 0 < p.1+p.2} ∩
      {p | p.1+p.2 < η} ∩ {p | p.1 < η}
    have hO : IsOpen O := (((isOpen_lt continuous_snd continuous_const).inter
      (isOpen_lt continuous_const (continuous_fst.add continuous_snd))).inter
      (isOpen_lt (continuous_fst.add continuous_snd) continuous_const)).inter
      (isOpen_lt continuous_fst continuous_const)
    have hOL : O ⊆ L := by
      intro p hp
      simp only [O, mem_inter_iff, mem_ofPred_eq] at hp
      obtain ⟨⟨⟨h₁,h₂⟩,h₃⟩,h₄⟩ := hp
      exact ⟨h₁.le,h₂.le,h₃.le,h₄.le⟩
    refine ⟨(η/2,-η/4), (interior_maximal hOL hO) ?_⟩
    simp only [O, mem_inter_iff, mem_ofPred_eq]
    exact ⟨⟨⟨by linarith,by linarith⟩,by linarith⟩,by linarith⟩
  have huQ := (uniqueDiffOn_Icc hη).prod (uniqueDiffOn_Icc hη)
  intro p hp
  exact hp.elim (fun hp => (huL p hp).mono subset_union_left)
    (fun hp => (huQ p hp).mono subset_union_right)

/-- Graph node BNC09-07.
The full BNC09-06 conclusion supplies the scalar and log-lapse initial
jets on the characteristic at half the compact-window width. Choose
`d = η₃`, admissible since `η₃ ≤ δ_L/2` and `δ_L ≤ u_{ε_b}-u_in`.
All convergence hypotheses are on the closed carriers of BNC09-06.
The reference and moving domains need only contain the fixed strip
eventually. -/
theorem bnc0907_extended_initial_limits_of_bnc0906
    {q a Λ εa εb ε₀ η δL εStar κ₁ : ℝ} {εn : ℕ → ℝ} {X : ℝ → ℝ}
    {Dmax Dv cone initialXi initialV : ℝ → Set (ℝ × ℝ)}
    {Ω r φ Ωv rv φv Ωd rd φd : ℝ → ℝ × ℝ → ℝ}
    (hJ : Icc εa εb ⊆ Ioo 0 εStar) (hε₀ : ε₀ ∈ Icc εa εb)
    (hmem : ∀ n, εn n ∈ Icc εa εb)
    (hεn : Tendsto εn atTop (𝓝 ε₀))
    (hη : 0 < η) (hsmall : η ≤ δL/2) (hδL : δL ≤ uEps εb-a)
    (hX : ∀ ε ∈ Icc εa εb, uEps ε+η ≤ X ε)
    (hBn05 : ∃ c₀ > 0, ∀ ε ∈ Ioo (0 : ℝ) εStar,
      Bnc181.bnc04Domain a (uEps ε) (X ε) ⊆ Dmax ε ∧
      IsDoubleNullSolution 3 Λ (Bnc181.bnc04Domain a (uEps ε) (X ε)) (Ω ε) (r ε) (φ ε) ∧
      IsDoubleNullSolution 3 Λ (Dv ε) (Ωv ε) (rv ε) (φv ε) ∧
      (∀ p ∈ cone ε, Ω ε p=Ωd ε p ∧ r ε p=rd ε p ∧ φ ε p=φd ε p) ∧
      (∀ p ∈ Bnc181.bnc04Domain a (uEps ε) (X ε) ∩ centerLine,
        r ε p=0 ∧ Ω ε p=1 ∧
        partialV (Bnc181.bnc04Domain a (uEps ε) (X ε)) (r ε) p=1/2 ∧
        hawkingMass Λ (Bnc181.bnc04Domain a (uEps ε) (X ε)) (Ω ε) (r ε) p=0 ∧
        φ ε p=(1-ε)*(-q*Real.log (-p.1))) ∧
      (∀ p ∈ Bnc181.bnc04Domain a (uEps ε) (X ε),
        0 < partialV (Bnc181.bnc04Domain a (uEps ε) (X ε)) (r ε) p) ∧
      (∀ p ∈ Bnc181.bnc04Domain a (uEps ε) (X ε), p ∉ centerLine → 0 < r ε p) ∧
      (∀ p ∈ initialXi ε, c₀ ≤ partialV (Bnc181.bnc04Domain a (uEps ε) (X ε)) (r ε) p) ∧
      (∀ p ∈ initialV ε, c₀*κ₁ ≤ partialV (Dv ε) (rv ε) p))
    (hBnc0906 :
      let W := {p : ℝ × ℝ | p.2 ≤ 0 ∧ 0 ≤ p.1+p.2 ∧
        p.1+p.2 ≤ min δL η ∧ p.1 ≤ η} ∪ (Icc 0 η ×ˢ Icc 0 η)
      let L := leftStrip a (uEps ε₀) δL ∩ {p | p.1 ≤ uEps ε₀-η/2}
      let τ := fun ε => bnc0906Translate (uEps ε)
      UniformJetLimit 3 W (fun n => r (εn n) ∘ τ (εn n)) (r ε₀ ∘ τ ε₀) ∧
      UniformJetLimit 2 W (fun n => Ω (εn n) ∘ τ (εn n)) (Ω ε₀ ∘ τ ε₀) ∧
      UniformJetLimit 2 W (fun n => φ (εn n) ∘ τ (εn n)) (φ ε₀ ∘ τ ε₀) ∧
      UniformJetLimit 2 L (fun n => Ω (εn n)) (Ω ε₀) ∧
      UniformJetLimit 2 L (fun n => r (εn n)) (r ε₀) ∧
      UniformJetLimit 2 L (fun n => φ (εn n)) (φ ε₀)) :
    let c := uEps ε₀
    let cn := fun n => uEps (εn n)
    let D := fun ε => bnc04Domain a (uEps ε) (X ε)
    let ω := fun ε p => Real.log (Ω ε p)
    TendstoUniformlyOn
      (fun n u => partialU (D (εn n)) (partialU (D (εn n)) (φ (εn n)))
        (min u (cn n),min u (cn n)+η/2))
      (fun u => partialU (D ε₀) (partialU (D ε₀) (φ ε₀)) (min u c,min u c+η/2)) atTop (Ici a) ∧
    TendstoUniformlyOn
      (fun n u => partialU (D (εn n)) (partialU (D (εn n)) (ω (εn n)))
        (min u (cn n),min u (cn n)+η/2))
      (fun u => partialU (D ε₀) (partialU (D ε₀) (ω ε₀)) (min u c,min u c+η/2)) atTop (Ici a) := by
  intro c cn D ω
  let L := leftStrip a c δL ∩ {p | p.1 ≤ c-η/2}
  let S := leftStrip a c η ∩ {p | p.1 ≤ c-η/2}
  let W := {p : ℝ × ℝ | p.2 ≤ 0 ∧ 0 ≤ p.1+p.2 ∧ p.1+p.2 ≤ η ∧ p.1 ≤ η} ∪
      (Icc 0 η ×ˢ Icc 0 η)
  have hηL : η ≤ δL := by linarith
  have hηb : η < uEps εb-a := by linarith
  have hεa : 0 < εa := (hJ ⟨le_rfl,hε₀.1.trans hε₀.2⟩).1
  have hsol (ε : ℝ) (he : ε ∈ Icc εa εb) :
      IsDoubleNullSolution 3 Λ (D ε) (Ω ε) (r ε) (φ ε) := by
    obtain ⟨_, _, hfamily⟩ := hBn05
    exact (hfamily ε (hJ he)).2.1
  have hlower (ε : ℝ) (he : ε ∈ Icc εa εb) : uEps εb ≤ uEps ε :=
    bn01_strictAntiOn.antitoneOn (hεa.trans_le he.1) (hεa.trans_le (he.1.trans he.2)) he.2
  have hwidth : a < c-η/2 := by linarith [hlower ε₀ hε₀]
  have hwithin := tendsto_nhdsWithin_iff.mpr ⟨hεn, Eventually.of_forall hmem⟩
  have hc : Tendsto cn atTop (𝓝 c) :=
    (bn01_continuousOn ε₀ (hεa.trans_le hε₀.1)).tendsto.comp
      (hwithin.mono_right (nhdsWithin_mono _ (fun _ he => hεa.trans_le he.1)))
  have hmap (ε : ℝ) (he : ε ∈ Icc εa εb) : MapsTo (bnc0906Translate (uEps ε)) W (D ε) := by
    have hlow := hlower ε he
    have hcut := hX ε he
    rintro ⟨x,y⟩ (⟨hy,hxy,_,hx⟩ | ⟨⟨hx,hx'⟩,⟨hy,hy'⟩⟩) <;>
      change a ≤ uEps ε-x ∧ uEps ε-x ≤ uEps ε ∧ uEps ε-x ≤ uEps ε+y ∧ uEps ε+y ≤ X ε <;>
      exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  obtain ⟨_,hΩW,hφW,hΩL,_,hφL⟩ := hBnc0906
  rw [min_eq_right hηL] at hΩW hφW
  obtain ⟨hLc,hLu⟩ := bulk_fixed_left_geometry hwidth hη (hη.trans_le hηL)
  have hLS : S ⊆ L := fun _ hp => ⟨⟨hp.1.1,hp.1.2.trans hηL⟩,hp.2⟩
  have hLD : L ⊆ D ε₀ := by
    intro p hp
    exact ⟨hp.1.1.1,hp.2.trans (by linarith),hp.1.1.2.1,
      hp.1.1.2.2.trans (by linarith [hX ε₀ hε₀])⟩
  have hLn : ∀ᶠ n in atTop, L ⊆ D (εn n) := by
    filter_upwards [hc.eventually (lt_mem_nhds (show c-η/2 < c by linarith)),
      hc.eventually (lt_mem_nhds (show c-η < c by linarith))] with n ht hx p hp
    refine ⟨hp.1.1.1,hp.2.trans ht.le,hp.1.1.2.1,hp.1.1.2.2.trans ?_⟩
    have hb := hX (εn n) (hmem n)
    change c-η < uEps (εn n) at hx
    linarith
  classical
  let Ωadj : ℕ → ℝ × ℝ → ℝ := fun n =>
    if L ⊆ D (εn n) then Ω (εn n) else Ω ε₀
  have hΩadj : ∀ᶠ n in atTop, Ωadj n = Ω (εn n) :=
    hLn.mono fun n hn => ite_eq_left hn
  have hreg (ε : ℝ) (he : ε ∈ Icc εa εb) : ContDiffOn ℝ 2 (Ω ε) (D ε) :=
    (hsol ε he).2.2.1.of_le (by norm_num)
  have hpos (ε : ℝ) (he : ε ∈ Icc εa εb) (p : ℝ × ℝ) (hp : p ∈ D ε) : 0 < Ω ε p :=
    (hsol ε he).2.2.2.2.2.1 p hp
  have hregAdj (n : ℕ) : ContDiffOn ℝ 2 (Ωadj n) L := by
    by_cases hn : L ⊆ D (εn n)
    · simpa only [Ωadj,ite_eq_left hn] using (hreg (εn n) (hmem n)).mono hn
    · simpa only [Ωadj,ite_eq_right hn] using (hreg ε₀ hε₀).mono hLD
  have hposAdj (n : ℕ) (p : ℝ × ℝ) (hp : p ∈ L) : 0 < Ωadj n p := by
    by_cases hn : L ⊆ D (εn n)
    · simpa only [Ωadj,ite_eq_left hn] using hpos (εn n) (hmem n) p (hn hp)
    · simpa only [Ωadj,ite_eq_right hn] using hpos ε₀ hε₀ p (hLD hp)
  have hΩa : UniformJetLimit 2 L Ωadj (Ω ε₀) := by
    apply bnc0906_uniformJetLimit_iff_words.mpr
    intro w hw
    exact ((bnc0906_uniformJetLimit_iff_words.mp hΩL) w hw).congr
      (hΩadj.mono fun n hn p _ => congrFun (congrArg (wordPartial L w) hn.symm) p)
  have hlog := bnc0907_log_lapse_jet_limit hLc hLu hregAdj
    ((hreg ε₀ hε₀).mono hLD) hposAdj (fun p hp => hpos ε₀ hε₀ p (hLD hp)) hΩa
  have transfer {fn : ℕ → ℝ × ℝ → ℝ} {f : ℝ × ℝ → ℝ}
      (hfn : ∀ n, ContDiffOn ℝ 2 (fn n) (D (εn n))) (hf : ContDiffOn ℝ 2 f (D ε₀))
      (h : UniformJetLimit 2 L fn f) (w : List Bool) (hw : w.length ≤ 2) :
      TendstoUniformlyOn (fun n => wordPartial (D (εn n)) w (fn n))
        (wordPartial (D ε₀) w f) atTop S := by
    have hkw : (w.length : WithTop ℕ∞) ≤ 2 := by exact_mod_cast hw
    apply ((bnc0906_uniformJetLimit_iff_words.mp h) w hw).mono hLS |>.congr
      (hLn.mono fun n hn p hp =>
        GtCore148.gt22_words_subset hn hLu (hsol _ (hmem n)).2.1 w
          ((hfn n).of_le hkw) (hLS hp)) |>.congr_right
    exact fun p hp => GtCore148.gt22_words_subset hLD hLu (hsol _ hε₀).2.1 w
      (hf.of_le hkw) (hLS hp)
  have hωL : UniformJetLimit 2 L (fun n => ω (εn n)) (ω ε₀) := by
    apply bnc0906_uniformJetLimit_iff_words.mpr
    intro w hw
    exact ((bnc0906_uniformJetLimit_iff_words.mp hlog) w hw).congr
      (hΩadj.mono fun n hn p _ =>
        congrFun (congrArg (fun F => wordPartial L w (fun z => Real.log (F z))) hn) p)
  exact extended_physical_initial_limits hη le_rfl le_rfl hc
    (hsol _ hε₀) (fun n => hsol _ (hmem n)) (bulk_corner_window_uniqueDiff hη)
    (hmap _ hε₀) (fun n => hmap _ (hmem n)) hΩW hφW
    (transfer (fun n => (hreg _ (hmem n)).log (fun p hp => (hpos _ (hmem n) p hp).ne'))
      ((hreg _ hε₀).log (fun p hp => (hpos _ hε₀ p hp).ne')) hωL)
    (transfer (fun n => (hsol _ (hmem n)).2.2.2.2.1.of_le (by norm_num))
      ((hsol _ hε₀).2.2.2.2.1.of_le (by norm_num)) hφL)



/-- Graph node BNC09-07. On the full moving starting
interval the extended uniform limit supplies a common initial modulus.
A bounded sequence of upper endpoints permits one compact parameter
interval for the continuously clamped functions. -/
theorem bnc0907_moving_initial_pair
    {a b c : ℝ} {cn : ℕ → ℝ} {Y W : ℕ → ℝ → ℝ} {Y₀ W₀ : ℝ → ℝ}
    (hbound : ∀ n, cn n ≤ b)
    (hY : ∀ n, ContinuousOn (fun u => Y n (min u (cn n))) (Icc a b))
    (hW : ∀ n, ContinuousOn (fun u => W n (min u (cn n))) (Icc a b))
    (lY : TendstoUniformlyOn (fun n u => Y n (min u (cn n)))
      (fun u => Y₀ (min u c)) atTop (Ici a))
    (lW : TendstoUniformlyOn (fun n u => W n (min u (cn n)))
      (fun u => W₀ (min u c)) atTop (Ici a)) :
    ∀ ε > 0, ∃ d > 0, ∀ n, ∀ u ∈ Icc a (cn n), ∀ z ∈ Icc a (cn n),
      |u-z| < d → |Y n u-Y n z| ≤ ε ∧ |W n u-W n z| ≤ ε := by
  intro ε hε
  obtain ⟨d,hd,hmod⟩ := bnc0907_initial_pair hY hW
    (lY.mono (fun _ h => h.1)) (lW.mono (fun _ h => h.1)) ε hε
  refine ⟨d,hd,?_⟩
  intro n u hu z hz huz
  have h := hmod n u ⟨hu.1,hu.2.trans (hbound n)⟩ z ⟨hz.1,hz.2.trans (hbound n)⟩ huz
  simpa only [min_eq_left hu.2,min_eq_left hz.2] using h

end CriticalCollapse.BnChainD
