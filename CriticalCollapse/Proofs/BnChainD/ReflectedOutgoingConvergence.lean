module

public import CriticalCollapse.Proofs.BnChainD.OutgoingTraceConvergence
public import CriticalCollapse.Proofs.BnChainD.ReflectedEdgeLimits

@[expose] public section
set_option autoImplicit false

namespace CriticalCollapse.BnChainD

open Set Filter Topology DoubleNull Elem B0 B0x287 YClass Bnc181
  AxcGeo2 AxcK3Verified GGGou2

/-- Graph node BNC09-06, outgoing data for AXC.
The prescribed top data supply the pure outgoing limits on the closed
edge of the common reflected quadrant through the required orders.
The jets are taken in two dimensions, even at the vertex. -/
theorem bnc0906_actual_reflected_right_edge_of_bn05
    {n : ℕ} (hn : 4 ≤ n)
    {Λ uIn V0 εFam εa εb ε₀ η κ₁ : ℝ} {Ω2 r φ : ℝ × ℝ → ℝ}
    {chart inverse : ℝ → ℝ} {I I' : Set ℝ} {X : ℝ → ℝ}
    {Dmax Dv initialXi initialV : ℝ → Set (ℝ × ℝ)}
    {Ωv rv φv : ℝ → ℝ × ℝ → ℝ} {f : ℝ → Fin 3 → ℝ × ℝ → ℝ}
    (hη : 0 < η) (hεa : 0 < εa) (hεb : εb < εFam)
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
    {εn : ℕ → ℝ} (hε₀ : ε₀ ∈ Icc εa εb) (hmem : ∀ l, εn l ∈ Icc εa εb)
    (hl : Tendsto εn atTop (𝓝 ε₀)) :
    let Q := quadrant η
    let τ := fun ε => bnc0906Translate (uEps ε)
    let E := ({0} : Set ℝ) ×ˢ Icc 0 η
    let ω := fun ε p => Real.log (f ε 0 p)
    (∀ j ≤ 3, TendstoUniformlyOn
      (fun k => wordPartial Q (List.replicate j false) (f (εn k) 1 ∘ τ (εn k)))
      (wordPartial Q (List.replicate j false) (f ε₀ 1 ∘ τ ε₀)) atTop E) ∧
    (∀ j ≤ 2, TendstoUniformlyOn
      (fun k => wordPartial Q (List.replicate j false) (f (εn k) 2 ∘ τ (εn k)))
      (wordPartial Q (List.replicate j false) (f ε₀ 2 ∘ τ ε₀)) atTop E) ∧
    (∀ j ≤ 2, TendstoUniformlyOn
      (fun k => wordPartial Q (List.replicate j false) (ω (εn k) ∘ τ (εn k)))
      (wordPartial Q (List.replicate j false) (ω ε₀ ∘ τ ε₀)) atTop E) := by
  intro Q τ E ω
  let D := fun ε => bnc04Domain uIn (uEps ε) (X ε)
  let edge (ε t : ℝ) := (uEps ε,uEps ε+t)
  have hE : E ⊆ Q := by
    intro p hp
    exact ⟨by rw [mem_singleton_iff.mp hp.1]; exact ⟨le_rfl,hη.le⟩,hp.2⟩
  have hτ (ε : ℝ) (he : ε ∈ Icc εa εb) : MapsTo (τ ε) Q (D ε) := by
    intro p hp
    obtain ⟨⟨hx,hx'⟩,⟨hy,hy'⟩⟩ := hp
    change uIn ≤ uEps ε-p.1 ∧ uEps ε-p.1 ≤ uEps ε ∧
      uEps ε-p.1 ≤ uEps ε+p.2 ∧ uEps ε+p.2 ≤ X ε
    exact ⟨by linarith [hleft ε he],by linarith,by linarith,by linarith [hwidth ε he]⟩
  obtain ⟨c₀,hc₀,hFamily⟩ := hBn05
  have hSol (ε : ℝ) (he : ε ∈ Icc εa εb) :
      IsDoubleNullSolution 3 Λ (D ε) (f ε 0) (f ε 1) (f ε 2) :=
    (hFamily ε ⟨hεa.trans_le he.1,he.2.trans_lt hεb⟩).2.1
  have hword (S : Set (ℝ × ℝ)) (F : ℝ × ℝ → ℝ) (j : ℕ) :
      wordPartial S (List.replicate j false) F = (partialV S)^[j] F := by
    induction j with
    | zero => rfl
    | succ j ih => rw [List.replicate_succ, wordPartial, ih, Function.iterate_succ_apply']
  have transfer {F : ℝ → ℝ × ℝ → ℝ} {j : ℕ}
      (hF : ∀ ε ∈ Icc εa εb, ContDiffOn ℝ j (F ε) (D ε))
      (hlim : TendstoUniformlyOn
        (fun k t => ((partialV (D (εn k)))^[j] (F (εn k))) (edge (εn k) t))
        (fun t => ((partialV (D ε₀))^[j] (F ε₀)) (edge ε₀ t)) atTop (Icc 0 η)) :
      TendstoUniformlyOn (fun k => wordPartial Q (List.replicate j false) (F (εn k) ∘ τ (εn k)))
        (wordPartial Q (List.replicate j false) (F ε₀ ∘ τ ε₀)) atTop E := by
    apply bnc0906_reflected_edge_words hη hE _
      (fun k => (hSol _ (hmem k)).2.1) (hSol _ hε₀).2.1
      (fun k => hτ _ (hmem k)) (hτ _ hε₀)
      (fun k => by simpa using hF _ (hmem k)) (by simpa using hF _ hε₀)
    rw [Metric.tendstoUniformlyOn_iff] at hlim ⊢
    intro ρ hρ
    filter_upwards [hlim ρ hρ] with k hk p hp
    have hp₁ : p.1 = 0 := mem_singleton_iff.mp hp.1
    simpa only [Function.comp_apply,hword,τ,bnc0906Translate,hp₁,sub_zero,edge] using hk p.2 hp.2
  obtain ⟨hr,hφ,hω⟩ := bnc0906_actual_outgoing_jets_of_bn05 hn hη hεa hεb
    huIn hV0 hsol hInterior hExterior hchart hmap hwidth
    ⟨c₀,hc₀,hFamily⟩ hε₀ hmem hl
  exact ⟨fun j hj => transfer
      (fun ε he => (hSol ε he).2.2.2.1.of_le (by exact_mod_cast hj.trans (by decide : 3 ≤ 4))) (hr j hj),
    fun j hj => transfer
      (fun ε he => (hSol ε he).2.2.2.2.1.of_le (by exact_mod_cast hj.trans (by decide : 2 ≤ 3))) (hφ j hj),
    fun j hj => transfer
      (fun ε he => ((hSol ε he).2.2.1.log
        (fun p hp => ((hSol ε he).2.2.2.2.2.1 p hp).ne')).of_le
          (by exact_mod_cast hj.trans (by decide : 2 ≤ 3))) (hω j hj)⟩

end CriticalCollapse.BnChainD
