module

public import CriticalCollapse.Proofs.BnChainE.ExtensionGeometry
public import CriticalCollapse.Proofs.BnChainE.DirectContinuity
public import Mathlib

@[expose] public section

namespace CriticalCollapse.BnChainE

open Set Filter Topology Bnc181

/-- Graph node BND-THMp, near-centre and bulk coverage
: the overlapping near-centre and
bulk strips cover the full translated comparison polygon. Thus
their two uniform errors tend to zero on the whole polygon. -/
theorem bndThmp_near_bulk_cover
    {a c X δ : ℝ} {s : ℕ → ℝ} {error : ℕ → ℝ × ℝ → ℝ}
    (hδ : 0 ≤ δ)
    (hnear : ∀ η > 0, ∀ᶠ n in atTop, ∀ p : ℝ × ℝ,
      a-s n ≤ p.1 → p.1 ≤ c → p.1 ≤ p.2 → p.2 ≤ p.1+δ → error n p < η)
    (hbulk : ∀ η > 0, ∀ᶠ n in atTop, ∀ p : ℝ × ℝ,
      a-s n ≤ p.1 → p.1 ≤ c → p.1+δ/2 ≤ p.2 → p.2 ≤ X → error n p < η) :
    ∀ η > 0, ∀ᶠ n in atTop, ∀ p ∈ bnc04Domain (a-s n) c X, error n p < η := by
  intro η hη
  filter_upwards [hnear η hη,hbulk η hη] with n hn hb p hp
  by_cases h : p.2 ≤ p.1+δ
  · exact hn p hp.1 hp.2.1 hp.2.2.1 h
  · exact hb p hp.1 hp.2.1 (by linarith) hp.2.2.2

/-- Graph node BND-THMp, removal of the translated chart
: moving-domain convergence and
uniform continuity of the fixed extended reference imply uniform
convergence on the original fixed cone. Apply this to every source
jet through order two; the extended reference is essential when
the shifted initial coordinate lies below the original initial cone. -/
theorem bndThmp_untranslate_cone
    {E : Type*} [PseudoMetricSpace E]
    {a c Z X σ : ℝ} (hac : a < c) (hZX : Z < X) (hσ : 0 < σ)
    {s : ℕ → ℝ} {fn : ℕ → ℝ × ℝ → E} {f : ℝ × ℝ → E}
    (hs : Tendsto s atTop (𝓝 0))
    (hf : ContinuousOn f (bnc04Domain (a-σ) c X))
    (htranslated : ∀ η > 0, ∀ᶠ n in atTop, ∀ p ∈ bnc04Domain (a-s n) c X,
      dist (fn n (p.1+s n,p.2+s n)) (f p) < η) :
    TendstoUniformlyOn (fun n ζ => fn n (a,ζ)) (fun ζ => f (a,ζ)) atTop (Icc a Z) := by
  have huc := (bndExt_compact_polygon (a-σ) c X).uniformContinuousOn_of_continuous hf
  rw [Metric.tendstoUniformlyOn_iff]
  intro η hη
  obtain ⟨κ,hκ,hmod⟩ := Metric.uniformContinuousOn_iff.mp huc (η/2) (by positivity)
  let margin := min σ (min ((c-a)/2) (min ((X-Z)/2) κ))
  have hm : 0 < margin := by dsimp [margin]; positivity
  have hmσ : margin ≤ σ := min_le_left _ _
  have hmc : margin ≤ (c-a)/2 :=
    (min_le_right _ _).trans (min_le_left _ _)
  have hmX : margin ≤ (X-Z)/2 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hmκ : margin ≤ κ :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  filter_upwards [htranslated (η/2) (by positivity),Metric.tendsto_nhds.mp hs margin hm]
    with n hn hsn ζ hζ
  have hsabs : |s n| < margin := by simpa only [Real.dist_eq,sub_zero] using hsn
  have hslow := (abs_lt.mp hsabs).1
  have hshigh := (abs_lt.mp hsabs).2
  let p : ℝ × ℝ := (a-s n,ζ-s n)
  have hp : p ∈ bnc04Domain (a-s n) c X :=
    ⟨le_rfl,by dsimp [p]; linarith,
      by dsimp [p]; linarith [hζ.1],by dsimp [p]; linarith [hζ.2]⟩
  have hpK : p ∈ bnc04Domain (a-σ) c X :=
    ⟨by dsimp [p]; linarith,hp.2⟩
  have hbK : (a,ζ) ∈ bnc04Domain (a-σ) c X :=
    ⟨by linarith,hac.le,hζ.1,hζ.2.trans hZX.le⟩
  have hdist : dist (a,ζ) p < κ := by
    simp only [p,Prod.dist_eq,Real.dist_eq,sub_sub_cancel,max_self]
    exact hsabs.trans_le hmκ
  have h₁ := hmod (a,ζ) hbK p hpK hdist
  have h₂ := hn p hp
  simp only [p,sub_add_cancel] at h₂
  exact (dist_triangle (f (a,ζ)) (f p) (fn n (a,ζ))).trans_lt
    (by rw [dist_comm (f p) (fn n (a,ζ))]; linarith)

/-- Graph node BND-THMp, final sub-subsequence closure
: the common-segment inverse proof
settles data convergence along every selected sub-subsequence;
the sub-subsequence principle then yields the whole C²-norm limit.
This is a closure lemma, not an assumption that any full BND
predecessor has already been instantiated on the source family. -/
theorem bndThmp_subsequence_closure {rIn : ℝ} {d : ℕ → ℝ → ℝ} {d₀ : ℝ → ℝ}
    (hsub : ∀ σ : ℕ → ℕ, StrictMono σ →
      ∃ τ : ℕ → ℕ, StrictMono τ ∧
        Tendsto (fun n => YClass.ckNorm 2 rIn (d (σ (τ n))-d₀)) atTop (𝓝 0)) :
    Tendsto (fun n => YClass.ckNorm 2 rIn (d n-d₀)) atTop (𝓝 0) := by
  apply Filter.tendsto_of_subseq_tendsto
  intro ns hns
  obtain ⟨φ,_,hφ⟩ := strictMono_subseq_of_tendsto_atTop hns
  obtain ⟨τ,_,hτ⟩ := hsub (ns ∘ φ) hφ
  exact ⟨φ ∘ τ,hτ⟩

end CriticalCollapse.BnChainE
