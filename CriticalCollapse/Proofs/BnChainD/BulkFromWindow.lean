module

public import CriticalCollapse.Proofs.BnChainD.BulkPhysicalInitial
public import CriticalCollapse.Proofs.BnChainD.JetDomainTransfer
public import CriticalCollapse.Proofs.LocPos.Positivity
public import CriticalCollapse.Proofs.Elem.BN01

@[expose] public section

set_option autoImplicit false

namespace CriticalCollapse.BnChainD

open Set Filter Topology BnChainC Bnc181 GGGou2 GtCt14 Elem CentreExt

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
theorem bnc0907_initial_second_limits_of_bnc0906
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
      (fun u => partialU (D ε₀) (partialU (D ε₀) (φ ε₀)) (u,u+η/2)) atTop (Icc a c) ∧
    TendstoUniformlyOn
      (fun n u => partialU (D (εn n)) (partialU (D (εn n)) (ω (εn n)))
        (min u (cn n),min u (cn n)+η/2))
      (fun u => partialU (D ε₀) (partialU (D ε₀) (ω ε₀)) (u,u+η/2)) atTop (Icc a c) := by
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
  exact bnc0907_initial_second_limits_of_physical_window hη le_rfl le_rfl hc
    (hsol _ hε₀) (fun n => hsol _ (hmem n)) (bulk_corner_window_uniqueDiff hη)
    (hmap _ hε₀) (fun n => hmap _ (hmem n)) hΩW hφW
    (transfer (fun n => (hreg _ (hmem n)).log (fun p hp => (hpos _ (hmem n) p hp).ne'))
      ((hreg _ hε₀).log (fun p hp => (hpos _ hε₀ p hp).ne')) hωL)
    (transfer (fun n => (hsol _ (hmem n)).2.2.2.2.1.of_le (by norm_num))
      ((hsol _ hε₀).2.2.2.2.1.of_le (by norm_num)) hφL)

end CriticalCollapse.BnChainD
