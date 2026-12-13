module

public import CriticalCollapse.Proofs.BnChainD.LeftEdgeJets
public import CriticalCollapse.Proofs.BnChainD.TranslatedJets
public import CriticalCollapse.Proofs.AxcGeo2.Carriers

@[expose] public section
set_option autoImplicit false

namespace CriticalCollapse.BnChainD

open Set Filter Topology Elem GtCt14 Gcc258 Bnc04b Bnc04d GGGou2
  AxcGeo2 AxcK3Verified

/-- Graph node BNC09-06, incoming data for AXC.
The actual shifted centre solutions supply every incoming edge limit
on the reflected closed quadrant. The word derivatives are taken
within the quadrant, so the result also covers the normal derivatives
at the edge and the common vertex. -/
theorem bnc0906_actual_reflected_left_edge_of_bn05
    {q Λ a εa εb ε₂ εStar κ₁ ε₀ η : ℝ} {P : ℝ → Prop} {εn : ℕ → ℝ} {X : ℝ → ℝ}
    {Dmax Dv cone initialXi initialV : ℝ → Set (ℝ × ℝ)}
    {Ω r φ Ωv rv φv Ωd rd φd : ℝ → ℝ × ℝ → ℝ}
    (hq : 0 ≤ q) (hΛ : Λ < 0) (ha : a < 0) (ha1 : |a| < 1)
    (hJ : Icc εa εb ⊆ Ioo 0 (bncFamilyCutoff (eps1 a) ε₂ εStar P))
    (hε₀ : ε₀ ∈ Icc εa εb) (hmem : ∀ k, εn k ∈ Icc εa εb)
    (hl : Tendsto εn atTop (𝓝 ε₀))
    (hη : 0 < η) (hηL : η ≤ bncLeftWidth q Λ a εa εb)
    (hX : ∀ ε ∈ Icc εa εb, uEps ε + η ≤ X ε)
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
      (∀ p ∈ initialV ε, c₀*κ₁ ≤ partialV (Dv ε) (rv ε) p)) :
    let Q := quadrant η
    let τ := fun ε => bnc0906Translate (uEps ε)
    let E := Icc 0 η ×ˢ ({0} : Set ℝ)
    (∀ w : List Bool, w.length ≤ 3 → TendstoUniformlyOn
      (fun k => wordPartial Q w (r (εn k) ∘ τ (εn k)))
      (wordPartial Q w (r ε₀ ∘ τ ε₀)) atTop E) ∧
    (∀ w : List Bool, w.length ≤ 2 → TendstoUniformlyOn
      (fun k => wordPartial Q w ((fun p => Real.log (Ω (εn k) p)) ∘ τ (εn k)))
      (wordPartial Q w ((fun p => Real.log (Ω ε₀ p)) ∘ τ ε₀)) atTop E) ∧
    (∀ w : List Bool, w.length ≤ 2 → TendstoUniformlyOn
      (fun k => wordPartial Q w (φ (εn k) ∘ τ (εn k)))
      (wordPartial Q w (φ ε₀ ∘ τ ε₀)) atTop E) := by
  intro Q τ E
  let δ := bncLeftWidth q Λ a εa εb
  let S := bncQuadrant δ η
  let σ := bnc0906Translate δ
  let shift (ε : ℝ) (p : ℝ × ℝ) := (uEps ε-δ+p.1,uEps ε-δ+p.2)
  let D := fun ε => Bnc181.bnc04Domain a (uEps ε) (X ε)
  have hshift (ε : ℝ) : shift ε ∘ σ = τ ε := by
    funext p
    unfold shift σ τ bnc0906Translate
    exact Prod.ext (by dsimp; ring) (by dsimp; ring)
  have hσ : MapsTo σ Q S := by
    intro p hp
    exact ⟨⟨by dsimp [σ,bnc0906Translate]; linarith [hp.1.2],
      by dsimp [σ,bnc0906Translate]; linarith [hp.1.1]⟩,
      by constructor <;> dsimp [σ,bnc0906Translate] <;> linarith [hp.2.1,hp.2.2]⟩
  have hE : E ⊆ Q := fun p hp => ⟨hp.1, by rw [mem_singleton_iff.mp hp.2]; exact ⟨le_rfl,hη.le⟩⟩
  have hσE : MapsTo σ E {p ∈ S | p.2 = δ} := by
    intro p hp
    have hp₂ := mem_singleton_iff.mp hp.2
    exact ⟨hσ (hE hp),by simp [σ,bnc0906Translate,hp₂]⟩
  have hSol (ε : ℝ) (hε : ε ∈ Icc εa εb) :
      IsDoubleNullSolution 3 Λ (D ε) (Ω ε) (r ε) (φ ε) := by
    obtain ⟨_,_,hf⟩ := hBn05
    have hcut : bncFamilyCutoff (eps1 a) ε₂ εStar P ≤ εStar :=
      (min_le_left _ _).trans (min_le_right _ _)
    exact (hf ε ⟨(hJ hε).1,(hJ hε).2.trans_le hcut⟩).2.1
  have hMap (ε : ℝ) (hε : ε ∈ Icc εa εb) : MapsTo (shift ε) S (D ε) := by
    have hεa : 0 < εa := (hJ ⟨le_rfl,hε.1.trans hε.2⟩).1
    have hmono := bn01_strictAntiOn.antitoneOn (hεa.trans_le hε.1)
      (hεa.trans_le (hε.1.trans hε.2)) hε.2
    have hδ : δ ≤ uEps εb-a := min_le_right _ _
    rintro p ⟨⟨hu,hu'⟩,⟨hv,hv'⟩⟩
    change a ≤ uEps ε-δ+p.1 ∧ uEps ε-δ+p.1 ≤ uEps ε ∧
      uEps ε-δ+p.1 ≤ uEps ε-δ+p.2 ∧ uEps ε-δ+p.2 ≤ X ε
    exact ⟨by linarith,by linarith,by linarith,by linarith [hX ε hε]⟩
  have hQ := Bnc181.uniqueDiffOn_quadrant hη
  have hS := (bnc0904_closed_calculus δ hη).1
  have transfer {j : ℕ} {F : ℝ → ℝ × ℝ → ℝ} (w : List Bool) (hw : w.length ≤ j)
      (hF : ∀ ε ∈ Icc εa εb, ContDiffOn ℝ j (F ε) (D ε))
      (hlim : TendstoUniformlyOn (fun k => wordPartial S w (F (εn k) ∘ shift (εn k)))
        (wordPartial S w (F ε₀ ∘ shift ε₀)) atTop {p ∈ S | p.2 = δ}) :
      TendstoUniformlyOn (fun k => wordPartial Q w (F (εn k) ∘ τ (εn k)))
        (wordPartial Q w (F ε₀ ∘ τ ε₀)) atTop E := by
    have hw' : (w.length : WithTop ℕ∞) ≤ j := by exact_mod_cast hw
    have hreg (ε : ℝ) (hε : ε ∈ Icc εa εb) :
        ContDiffOn ℝ w.length (F ε ∘ shift ε) S :=
      ((hF ε hε).of_le hw').comp (by dsimp [shift]; fun_prop) (hMap ε hε)
    have heq (ε : ℝ) (hε : ε ∈ Icc εa εb) (p : ℝ × ℝ) (hp : p ∈ E) :
        wordPartial Q w (F ε ∘ τ ε) p =
          (-1 : ℝ)^w.count true * wordPartial S w (F ε ∘ shift ε) (σ p) := by
      rw [← hshift ε, ← Function.comp_assoc]
      exact bnc0906_translated_words hQ hS hσ w (hreg ε hε) (hE hp)
    rw [Metric.tendstoUniformlyOn_iff] at hlim ⊢
    intro ρ hρ
    filter_upwards [hlim ρ hρ] with k hk p hp
    rw [heq _ (hmem k) p hp,heq _ hε₀ p hp,Real.dist_eq,← mul_sub,abs_mul]
    simpa [Real.dist_eq] using hk _ (hσE hp)
  obtain ⟨hr,hω,hφ⟩ := bnc0906_actual_quadrant_left_edge_of_bn05
    hq hΛ ha ha1 hJ hε₀ hmem hl hη hηL hX hBn05
  exact ⟨fun w hw => transfer (j := 3) w hw
      (fun ε he => (hSol ε he).2.2.2.1.of_le (by norm_num)) (hr w hw),
    fun w hw => transfer (j := 2) w hw
      (fun ε he => ((hSol ε he).2.2.1.log
        (fun p hp => ((hSol ε he).2.2.2.2.2.1 p hp).ne')).of_le (by norm_num)) (hω w hw),
    fun w hw => transfer (j := 2) w hw
      (fun ε he => (hSol ε he).2.2.2.2.1.of_le (by norm_num)) (hφ w hw)⟩

end CriticalCollapse.BnChainD
