module

public import CriticalCollapse.Proofs.BnChainD.QuadrantLimit
public import CriticalCollapse.Proofs.BnChainD.QuadrantIdentification
public import CriticalCollapse.Proofs.BnChainD.UniformSourceBounds
public import CriticalCollapse.Proofs.BnChainD.UniformIdentification

@[expose] public section

set_option autoImplicit false

namespace CriticalCollapse.BnChainD

open Set Filter Topology GtCt14 AxcK3Verified AxcGeo2 AxcEU AxcLip

/-- Graph node BNC09-06: identification of
every extracted jet limit gives convergence of the WHOLE sequence
of within-domain jets, without selecting a parameter subsequence. -/
theorem bnc0906_whole_jet_sequence {D : Set (ℝ × ℝ)} :
    ∀ {k : ℕ} {fn : ℕ → ℝ × ℝ → ℝ} {f : ℝ × ℝ → ℝ},
    (∀ σ : ℕ → ℕ, StrictMono σ → ∃ τ : ℕ → ℕ, StrictMono τ ∧
      UniformJetLimit k D (fun n => fn (σ (τ n))) f) → UniformJetLimit k D fn f := by
  intro k
  induction k with
  | zero => intro fn f h; exact bnc06_uniform_whole_sequence h
  | succ k ih =>
    intro fn f h
    refine ⟨bnc06_uniform_whole_sequence ?_,ih ?_,ih ?_⟩
    · intro σ hσ
      obtain ⟨τ,hτ,hl⟩ := h σ hσ
      exact ⟨τ,hτ,hl.1⟩
    · intro σ hσ
      obtain ⟨τ,hτ,hl⟩ := h σ hσ
      exact ⟨τ,hτ,hl.2.1⟩
    · intro σ hσ
      obtain ⟨τ,hτ,hl⟩ := h σ hσ
      exact ⟨τ,hτ,hl.2.2⟩

/-- Graph node BNC09-06: the full
quadrant compactness, integral-system passage, data identification
and uniform-size AXC uniqueness argument, including whole-sequence
convergence. The displayed cutoff uses only the common source C1
bound and the fixed edge parameters BEFORE any extraction. The
data input lists all six H-E traces and the scalar primitive trace.
No limiting equation, mixed derivative, or identification premise
is assumed. Applying the result to the translated family and proving the second-order
upgrade require separate arguments. -/
theorem bnc0906_quadrant_c1_convergence {η ηe a b E₀ c C Λ : ℝ}
    {e : Edges} {rn ωn φn : ℕ → ℝ × ℝ → ℝ} {r₀ ω₀ φ₀ : ℝ × ℝ → ℝ}
    (he : HasEdgeData e ηe a b E₀) (hΛ : Λ < 0) (hη : 0 < η)
    (hηe : η ≤ ηe) (hc : 0 < c) (hC : 0 ≤ C)
    (hsize : η ≤ AxcEU2.analyticCutoff a b E₀ |Λ| (max E₀ C)
      (|Λ|/2*Real.exp C*C+C^2+|Λ|/2*Real.exp C))
    (hrn : ∀ n, ContDiffOn ℝ 3 (rn n) (quadrant η))
    (hωn : ∀ n, ContDiffOn ℝ 2 (ωn n) (quadrant η))
    (hφn : ∀ n, ContDiffOn ℝ 2 (φn n) (quadrant η))
    (hbr : ∀ n, JetDist 3 (quadrant η) (rn n) (fun _ => 0) C)
    (hbω : ∀ n, JetDist 2 (quadrant η) (ωn n) (fun _ => 0) C)
    (hbφ : ∀ n, JetDist 2 (quadrant η) (φn n) (fun _ => 0) C)
    (hIF : ∀ n, IsIFSolution η Λ (rn n) (ωn n) (φn n))
    (hlinear : ∀ n, ∀ z ∈ quadrant η, c*(z.1+z.2) ≤ rn n z)
    (hφ₀ : ContDiffOn ℝ 1 φ₀ (quadrant η))
    (br₀ : JetDist 1 (quadrant η) r₀ (fun _ => 0) C)
    (bω₀ : JetDist 1 (quadrant η) ω₀ (fun _ => 0) C)
    (bφ₀ : JetDist 1 (quadrant η) φ₀ (fun _ => 0) C)
    (hIF₀ : IsIFSolution η Λ r₀ ω₀ φ₀) (hE₀ : HasIFEdges η e r₀ ω₀ φ₀)
    (hdata : ∀ t ∈ Icc 0 η,
      Tendsto (fun n => rn n (t,0)) atTop (𝓝 (r₀ (t,0))) ∧
      Tendsto (fun n => rn n (0,t)) atTop (𝓝 (r₀ (0,t))) ∧
      Tendsto (fun n => ωn n (t,0)) atTop (𝓝 (ω₀ (t,0))) ∧
      Tendsto (fun n => ωn n (0,t)) atTop (𝓝 (ω₀ (0,t))) ∧
      Tendsto (fun n => scalarP η (φn n) (t,0)) atTop (𝓝 (scalarP η φ₀ (t,0))) ∧
      Tendsto (fun n => scalarQ η (φn n) (0,t)) atTop (𝓝 (scalarQ η φ₀ (0,t))) ∧
      Tendsto (fun n => φn n (0,t)) atTop (𝓝 (φ₀ (0,t)))) :
    UniformJetLimit 2 (quadrant η) rn r₀ ∧
      UniformJetLimit 1 (quadrant η) ωn ω₀ ∧ UniformJetLimit 1 (quadrant η) φn φ₀ := by
  have enlarge {r ω φ : ℝ × ℝ → ℝ}
      (hB : SourceBounds η Λ r ω φ C (|Λ|/2*Real.exp C*C+C^2+|Λ|/2*Real.exp C)) :
      SourceBounds η Λ r ω φ (max E₀ C) (|Λ|/2*Real.exp C*C+C^2+|Λ|/2*Real.exp C) :=
    ⟨fun z hz => (hB.p z hz).trans (le_max_right _ _),hB.gr,hB.gω⟩
  have baseBound := enlarge (bnc0906_uniform_source_bounds hC br₀ bω₀ bφ₀)
  have extract (σ : ℕ → ℕ) (hσ : StrictMono σ) :
      ∃ τ : ℕ → ℕ, StrictMono τ ∧
        UniformJetLimit 2 (quadrant η) (fun n => rn (σ (τ n))) r₀ ∧
        UniformJetLimit 1 (quadrant η) (fun n => ωn (σ (τ n))) ω₀ ∧
        UniformJetLimit 1 (quadrant η) (fun n => φn (σ (τ n))) φ₀ := by
    obtain ⟨τ,r,ω,φ,hτ,hr,hω,hφ,lr,lω,lφ,hi,br,bω,bφ,_⟩ :=
      bnc0906_quadrant_integral_compactness hη hc hC
        (fun n => hrn (σ n)) (fun n => hωn (σ n)) (fun n => hφn (σ n))
        (fun n => hbr (σ n)) (fun n => hbω (σ n)) (fun n => hbφ (σ n))
        (fun n => hIF (σ n)) (fun n => hlinear (σ n))
    have hlsub := (hσ.comp hτ).tendsto_atTop
    have hzero : (0:ℝ) ∈ Icc 0 η := ⟨le_rfl,hη.le⟩
    have edge : HasIFEdges η e r ω φ := by
      refine ⟨?_,?_,?_,?_,?_,?_⟩
      · intro t ht
        exact (tendsto_nhds_unique (lr.1.tendsto_at ⟨ht,hzero⟩)
          ((hdata t ht).1.comp hlsub)).trans (hE₀.r₁ t ht)
      · intro t ht
        exact (tendsto_nhds_unique (lr.1.tendsto_at ⟨hzero,ht⟩)
          ((hdata t ht).2.1.comp hlsub)).trans (hE₀.r₂ t ht)
      · intro t ht
        exact (tendsto_nhds_unique (lω.1.tendsto_at ⟨ht,hzero⟩)
          ((hdata t ht).2.2.1.comp hlsub)).trans (hE₀.ω₁ t ht)
      · intro t ht
        exact (tendsto_nhds_unique (lω.1.tendsto_at ⟨hzero,ht⟩)
          ((hdata t ht).2.2.2.1.comp hlsub)).trans (hE₀.ω₂ t ht)
      · intro t ht
        exact (tendsto_nhds_unique (lφ.2.1.neg.tendsto_at ⟨ht,hzero⟩)
          ((hdata t ht).2.2.2.2.1.comp hlsub)).trans (hE₀.p₁ t ht)
      · intro t ht
        exact (tendsto_nhds_unique (lφ.2.2.tendsto_at ⟨hzero,ht⟩)
          ((hdata t ht).2.2.2.2.2.1.comp hlsub)).trans (hE₀.q₂ t ht)
    have trace : ∀ t ∈ Icc 0 η, φ (0,t)=φ₀ (0,t) := by
      intro t ht
      exact tendsto_nhds_unique (lφ.1.tendsto_at ⟨hzero,ht⟩)
        ((hdata t ht).2.2.2.2.2.2.comp hlsub)
    obtain ⟨er,ew,ep⟩ := bnc0906_identify_integral_limit he hΛ hη hηe
      (le_max_left _ _) hsize hi hIF₀ edge hE₀
      (enlarge (bnc0906_uniform_source_bounds hC br bω bφ)) baseBound hφ hφ₀ trace
    exact ⟨τ,hτ,lr.congr er,lω.congr ew,lφ.congr ep⟩
  refine ⟨bnc0906_whole_jet_sequence ?_,bnc0906_whole_jet_sequence ?_,bnc0906_whole_jet_sequence ?_⟩
  · intro σ hσ
    obtain ⟨τ,hτ,lr,_,_⟩ := extract σ hσ
    exact ⟨τ,hτ,lr⟩
  · intro σ hσ
    obtain ⟨τ,hτ,_,lω,_⟩ := extract σ hσ
    exact ⟨τ,hτ,lω⟩
  · intro σ hσ
    obtain ⟨τ,hτ,_,_,lφ⟩ := extract σ hσ
    exact ⟨τ,hτ,lφ⟩

end CriticalCollapse.BnChainD
