module

public import CriticalCollapse.Proofs.BnChainD.UniformQuadrantLimit
public import CriticalCollapse.Proofs.BnChainD.ReflectedIncomingConvergence
public import CriticalCollapse.Proofs.BnChainD.ReflectedOutgoingConvergence
public import CriticalCollapse.Proofs.BnChainD.FullLeftWindow

@[expose] public section
set_option autoImplicit false

namespace CriticalCollapse.BnChainD

open Set Filter Topology DoubleNull Elem B0 B0x287 YClass Bnc181 Gcc258 BnChainC
  AxcK3Verified Bnc04b Bnc04d GGGou2 GtCt14

/-- Graph node BNC09-06, actual window convergence.
The complete retained BN-05 data give the two converging edge jet families.
The uniform corner estimates select a single contraction width for all
sequences in the compact parameter window. The left width is chosen
within that common width and the clearance remains independent. -/
theorem bnc0906_parameter_window_of_bn05_and_corner_estimates
    {n : ℕ} (hn : 4 ≤ n)
    {Λ uIn V0 ε₂ εFam εa εb η κ₁ C : ℝ} {P : ℝ → Prop} {Ω2 r φ : ℝ × ℝ → ℝ}
    {chart inverse : ℝ → ℝ} {I I' : Set ℝ} {X : ℝ → ℝ}
    {Dmax Dv initialXi initialV : ℝ → Set (ℝ × ℝ)}
    {Ωv rv φv : ℝ → ℝ × ℝ → ℝ} {f : ℝ → Fin 3 → ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (hη : 0 < η) (hC : 0 ≤ C)
    (hab : εa ≤ εb) (hu1 : |uIn| < 1)
    (hJ : Icc εa εb ⊆ Ioo 0 (bncFamilyCutoff (eps1 uIn) ε₂ εFam P))
    (hηL : η ≤ bncLeftWidth (b0c n) Λ uIn εa εb)
    (huIn : uIn < 0) (hV0 : 0 < V0)
    (hsol : IsDoubleNullSolution 3 Λ (b0P n uIn V0) Ω2 r φ)
    (hInterior : ∀ p ∈ b0D uIn, 1/2 ≤ partialV (b0D uIn) (fun q => r (toUV n q)) p)
    (hExterior : ∀ p ∈ regionExt uIn V0, 0 < partialV (regionExt uIn V0) r p)
    (hchart : IsIncrDiffeoOn 4 chart inverse I I')
    (hmap : ∀ ε ∈ Icc εa εb, ∀ t ∈ Icc 0 η,
      uEps ε+t ∈ I ∧ (uEps ε,chart (uEps ε+t)) ∈ b0P n uIn V0)
    (hwidth : ∀ ε ∈ Icc εa εb, uEps ε + η ≤ X ε)
    (hleft : ∀ ε ∈ Icc εa εb, uIn + η ≤ uEps ε)
    (hBn05 : ∃ c₀ > 0, ∀ ε ∈ Ioo (0 : ℝ) εFam,
      bnc04Domain uIn (uEps ε) (X ε) ⊆ Dmax ε ∧
      IsDoubleNullSolution 3 Λ (bnc04Domain uIn (uEps ε) (X ε)) (f ε 0) (f ε 1) (f ε 2) ∧
      IsDoubleNullSolution 3 Λ (Dv ε) (Ωv ε) (rv ε) (φv ε) ∧
      (∀ ξ ∈ Icc (uEps ε) (X ε), ∀ j,
        f ε j (uEps ε,ξ) = bnc05TopData n uIn V0 Ω2 r φ chart I ε ξ j) ∧
      (∀ p ∈ bnc04Domain uIn (uEps ε) (X ε) ∩ centerLine,
        f ε 1 p = 0 ∧ f ε 0 p = 1 ∧
        partialV (bnc04Domain uIn (uEps ε) (X ε)) (f ε 1) p = 1/2 ∧
        hawkingMass Λ (bnc04Domain uIn (uEps ε) (X ε)) (f ε 0) (f ε 1) p = 0 ∧
        f ε 2 p = (1-ε)*(-b0c n*Real.log (-p.1))) ∧
      (∀ p ∈ bnc04Domain uIn (uEps ε) (X ε),
        0 < partialV (bnc04Domain uIn (uEps ε) (X ε)) (f ε 1) p) ∧
      (∀ p ∈ bnc04Domain uIn (uEps ε) (X ε), p ∉ centerLine → 0 < f ε 1 p) ∧
      (∀ p ∈ initialXi ε, c₀ ≤ partialV (bnc04Domain uIn (uEps ε) (X ε)) (f ε 1) p) ∧
      (∀ p ∈ initialV ε, c₀*κ₁ ≤ partialV (Dv ε) (rv ε) p))
    (hcorner : ∀ ε ∈ Icc εa εb,
      let D := bncQuadrant (uEps ε) η
      let ω := fun p => Real.log (f ε 0 p)
      Inv.fieldCkNorm 2 D (f ε 2) + Inv.fieldCkNorm 2 D ω +
        Inv.fieldCkNorm 3 D (f ε 1) ≤ C ∧
      (∀ p ∈ D, (1/4 : ℝ) ≤ -partialU D (f ε 1) p ∧ -partialU D (f ε 1) p ≤ 1 ∧
        (1/4 : ℝ) ≤ partialV D (f ε 1) p ∧ partialV D (f ε 1) p ≤ 1) ∧
      (∀ p ∈ D, (p.2-p.1)/4 ≤ f ε 1 p) ∧
      (∀ p ∈ D, C⁻¹ ≤ f ε 0 p ∧ f ε 0 p ≤ C)) :
    ∃ d ∈ Ioc 0 η, ∀ δL ∈ Ioc 0 d, ∀ θ ∈ Ioc 0 d, ∀ s ∈ Ioo 0 (uEps εb-uIn),
      ∀ {ε₀ : ℝ} {εn : ℕ → ℝ},
      ε₀ ∈ Icc εa εb → (∀ k, εn k ∈ Icc εa εb) → Tendsto εn atTop (𝓝 ε₀) →
      let W := {p : ℝ × ℝ | p.2 ≤ 0 ∧ 0 ≤ p.1+p.2 ∧ p.1+p.2 ≤ min δL θ ∧ p.1 ≤ s} ∪
        (Icc 0 θ ×ˢ Icc 0 θ)
      let τ := fun ε => bnc0906Translate (uEps ε)
      let L := leftStrip uIn (uEps ε₀) δL ∩ {p | p.1 ≤ uEps ε₀-s/2}
      UniformJetLimit 3 W (fun k => f (εn k) 1 ∘ τ (εn k)) (f ε₀ 1 ∘ τ ε₀) ∧
      UniformJetLimit 2 W (fun k => f (εn k) 0 ∘ τ (εn k)) (f ε₀ 0 ∘ τ ε₀) ∧
      UniformJetLimit 2 W (fun k => f (εn k) 2 ∘ τ (εn k)) (f ε₀ 2 ∘ τ ε₀) ∧
      UniformJetLimit 2 L (fun k => f (εn k) 0) (f ε₀ 0) ∧
      UniformJetLimit 2 L (fun k => f (εn k) 1) (f ε₀ 1) ∧
      UniformJetLimit 2 L (fun k => f (εn k) 2) (f ε₀ 2) := by
  let J := Icc εa εb
  let L := fun ε => bnc04Domain uIn (uEps ε) (X ε)
  let D := fun ε : J => bncQuadrant (uEps ε) η
  have hcut : bncFamilyCutoff (eps1 uIn) ε₂ εFam P ≤ εFam :=
    (min_le_left _ _).trans (min_le_right _ _)
  have hεa : 0 < εa := (hJ ⟨le_rfl, hab⟩).1
  have hεb : εb < εFam := (hJ ⟨hab, le_rfl⟩).2.trans_le hcut
  have hrange (ε : J) : (ε : ℝ) ∈ Ioo 0 εFam :=
    ⟨(hJ ε.2).1, (hJ ε.2).2.trans_le hcut⟩
  obtain ⟨c₀, hc₀, hfamily⟩ := hBn05
  have hD (ε : J) : D ε ⊆ L ε := by
    intro p hp
    exact ⟨by linarith [hp.1.1, hleft ε ε.2], hp.1.2, hp.1.2.trans hp.2.1,
      hp.2.2.trans (hwidth ε ε.2)⟩
  have hsolution (ε : J) : IsDoubleNullSolution 2 Λ (D ε) (f ε 0) (f ε 1) (f ε 2) :=
    let ⟨_, hu, hΩ, hr, hφ, hpos, heq⟩ := (hfamily ε (hrange ε)).2.1
    Model2.isDoubleNullSolution_mono
      ⟨by decide, hu, hΩ.of_le (by norm_num), hr.of_le (by norm_num),
        hφ.of_le (by norm_num), hpos, heq⟩
      (hD ε) (bnc0904_closed_calculus (uEps ε) hη).1
  have hvertex (ε : J) :
      f ε 1 (uEps ε,uEps ε) = 0 ∧
      partialU (D ε) (f ε 1) (uEps ε,uEps ε) = -(1/2 : ℝ) ∧
      partialV (D ε) (f ε 1) (uEps ε,uEps ε) = 1/2 :=
    bnc0906_quadrant_vertex_of_centre hη (hleft ε ε.2) (hwidth ε ε.2)
      (hfamily ε (hrange ε)).2.1
      (fun p hp => by
        obtain ⟨hr,hΩ,hV,hm,_⟩ := (hfamily ε (hrange ε)).2.2.2.2.1 p hp
        exact ⟨hr,hΩ,hV,hm⟩)
  obtain ⟨d, hd, hlimit⟩ :=
    bnc0906_uniform_quadrant_from_corner_estimates (c := fun ε : J => uEps ε)
      hΛ hη hC hsolution hvertex (fun ε => hcorner ε ε.2)
  refine ⟨d, hd, ?_⟩
  intro δL hδL θ hθ s hs ε₀ εn hε₀ hmem hl
  let top := fun ε (p : ℝ × ℝ) => p.1 = uEps ε ∧ p.2 ∈ Icc (uEps ε) (X ε)
  let Ωd := fun ε (p : ℝ × ℝ) => bnc05TopData n uIn V0 Ω2 r φ chart I ε p.2 0
  let rd := fun ε (p : ℝ × ℝ) => bnc05TopData n uIn V0 Ω2 r φ chart I ε p.2 1
  let φd := fun ε (p : ℝ × ℝ) => bnc05TopData n uIn V0 Ω2 r φ chart I ε p.2 2
  have hfull : ∃ c₀ > 0, ∀ ε ∈ Ioo (0 : ℝ) εFam,
      L ε ⊆ Dmax ε ∧
      IsDoubleNullSolution 3 Λ (L ε) (f ε 0) (f ε 1) (f ε 2) ∧
      IsDoubleNullSolution 3 Λ (Dv ε) (Ωv ε) (rv ε) (φv ε) ∧
      (∀ p ∈ {p | top ε p}, f ε 0 p=Ωd ε p ∧ f ε 1 p=rd ε p ∧ f ε 2 p=φd ε p) ∧
      (∀ p ∈ L ε ∩ centerLine,
        f ε 1 p=0 ∧ f ε 0 p=1 ∧ partialV (L ε) (f ε 1) p=1/2 ∧
        hawkingMass Λ (L ε) (f ε 0) (f ε 1) p=0 ∧
        f ε 2 p=(1-ε)*(-b0c n*Real.log (-p.1))) ∧
      (∀ p ∈ L ε, 0 < partialV (L ε) (f ε 1) p) ∧
      (∀ p ∈ L ε, p ∉ centerLine → 0 < f ε 1 p) ∧
      (∀ p ∈ initialXi ε, c₀ ≤ partialV (L ε) (f ε 1) p) ∧
      (∀ p ∈ initialV ε, c₀*κ₁ ≤ partialV (Dv ε) (rv ε) p) := by
    refine ⟨c₀,hc₀,?_⟩
    intro ε hε
    obtain ⟨hm,hsolXi,hsolV,ht,hg,hp,hr,hx,hv⟩ := hfamily ε hε
    refine ⟨hm,hsolXi,hsolV,?_,hg,hp,hr,hx,hv⟩
    intro p hp
    have he := ht p.2 hp.2
    rw [← hp.1] at he
    exact ⟨he 0,he 1,he 2⟩
  have hq := (b0Par_c_pos n hn).le
  have hin := bnc0906_actual_reflected_left_edge_of_bn05 (q := b0c n)
    (a := uIn) (X := X) (Ω := fun ε => f ε 0) (r := fun ε => f ε 1)
    (φ := fun ε => f ε 2) (cone := fun ε => {p | top ε p})
    hq hΛ huIn hu1 hJ hε₀ hmem hl hη hηL hwidth hfull
  have hout := bnc0906_actual_reflected_right_edge_of_bn05 hn hη hεa hεb huIn hV0
    hsol hInterior hExterior hchart hmap hwidth hleft ⟨c₀,hc₀,hfamily⟩ hε₀ hmem hl
  have lowerEdge := hlimit d ⟨hd.1,le_rfl⟩ (i₀ := ⟨ε₀,hε₀⟩) (i := fun k => ⟨εn k,hmem k⟩)
    (by
      intro w hw g hg
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl
      · exact hin.1 w (hw.trans (by decide))
      · exact hin.2.1 w hw
      · exact hin.2.2 w hw)
    (by
      intro j hj g hg
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl
      · exact hout.1 j (hj.trans (by decide))
      · exact hout.2.2 j hj
      · exact hout.2.1 j hj)
  have hgap : d ≤ uEps εb-uIn := by linarith [hd.2,hleft εb ⟨hab,le_rfl⟩]
  exact bnc0906_full_left_window_of_quadrant_of_inputs
    (q := b0c n) (a := uIn) (X := X)
    (Ω := fun ε => f ε 0) (r := fun ε => f ε 1) (φ := fun ε => f ε 2)
    hq hΛ hu1 hJ hε₀ hmem hl hδL.1 hd.1 hδL.2
    (hδL.2.trans (hd.2.trans hηL)) hgap hs
    (fun ε hε => (add_le_add_right hd.2 _).trans (hwidth ε hε))
    hfull lowerEdge θ hθ

end CriticalCollapse.BnChainD
