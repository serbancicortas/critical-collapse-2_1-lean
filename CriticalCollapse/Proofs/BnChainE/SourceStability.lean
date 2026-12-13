module

public import CriticalCollapse.Proofs.BnChainE.CornerToData
public import CriticalCollapse.Proofs.BnChainE.ActualTopConvergence

@[expose] public section

set_option autoImplicit false

namespace CriticalCollapse.BnChainE

open Set Filter Topology BnChainD Bnc181 GtCt14

/-- Graph node BND-THMp, source-field analytic assembly
. The background and exact prescribed
traces supply top-data convergence; the complete BNC09-06 export
and logarithmic centre data supply near-strip convergence. Bulk
stability, removal of translation, actual cone derivatives and
full-cone area-radius inverses give the stated original-reference
C2 norm limit. No near, bulk, top, cone or inverse convergence is
assumed. Background/chart/family instances from the full open
source predecessors remain obligations; this analytic implication
does not claim those graph predecessors unconditionally proved. -/
theorem bndThmp_source_fields
    {a c H σ d δL η Λ q ε₀ R εa εb : ℝ} {cn Xn εn : ℕ → ℝ}
    {Ω r φ : ℕ → ℝ × ℝ → ℝ} {Ω₀ r₀ φ₀ Ωe re φe : ℝ × ℝ → ℝ}
    {Dbg : Set (ℝ × ℝ)} {Ωbg rbg φbg : ℝ × ℝ → ℝ} {X : ℝ → ℝ}
    (hR : 0 < R)
    (hεa : 0 < εa) (hab : εa < εb) (hεmem : ε₀ ∈ Icc εa εb)
    (hεn : ∀ n, εn n ∈ Icc εa εb)
    (hXn : ∀ n, Xn n=X (εn n)) (hHX : H=X ε₀)
    (hX : ContinuousOn X (Icc εa εb))
    (hD : UniqueDiffOn ℝ Dbg)
    (hΩbg : ContDiffOn ℝ 2 Ωbg Dbg) (hrbg : ContDiffOn ℝ 3 rbg Dbg)
    (hφbg : ContDiffOn ℝ 2 φbg Dbg)
    (hposbg : ∀ p ∈ Dbg, 0 < Ωbg p ∧ 0 < partialV Dbg rbg p)
    (hwidth : ∀ ε ∈ Icc εa εb, Elem.uEps ε < X ε)
    (hmap : ∀ ε ∈ Icc εa εb, ∀ ξ ∈ Icc (Elem.uEps ε) (X ε),
      (Elem.uEps ε,ξ) ∈ Dbg)
    (htrace : ∀ n, EqOn (fun ξ => bndField (Ω n) (r n) (φ n) (cn n,ξ))
      (bndTopData Dbg Ωbg rbg φbg (εn n)) (Icc (cn n) (Xn n)))
    (href : EqOn (fun ξ => bndField Ωe re φe (c,ξ))
      (bndTopData Dbg Ωbg rbg φbg ε₀) (Icc c H))
    (hξ : ∀ n, ∀ p ∈ bnc04Domain a (cn n) (Xn n),
      0 < partialV (bnc04Domain a (cn n) (Xn n)) (r n) p)
    (hξ₀ : ∀ p ∈ bnc04Domain a c H, 0 < partialV (bnc04Domain a c H) r₀ p)
    (hmargin : R < r₀ (a,H))
    (hΛ : Λ < 0) (hσ : 0 < σ) (hd : 0 < d)
    (hδL : 0 < δL) (hη : 0 < η)
    (hc : c=Elem.uEps ε₀) (hcn : ∀ n, cn n=Elem.uEps (εn n))
    (hε : Tendsto εn atTop (𝓝 ε₀))
    (ha : a ≤ c-max d η) (hH : c+η ≤ H)
    (han : ∀ n, a ≤ cn n-max d η) (hHn : ∀ n, cn n+η ≤ Xn n)
    (hB : ∀ n, IsDoubleNullSolution 3 Λ (bnc04Domain a (cn n) (Xn n)) (Ω n) (r n) (φ n))
    (hr : ∀ n, ∀ p ∈ bnc04Domain a (cn n) (Xn n), p ∉ centerLine → 0 < r n p)
    (hcentre : ∀ n t, (t,t) ∈ bnc04Domain a (cn n) (Xn n) →
      r n (t,t)=0 ∧ partialV (bnc04Domain a (cn n) (Xn n)) (r n) (t,t)=1/2 ∧
        Ω n (t,t)=1 ∧ φ n (t,t)=(1-εn n)*(-q*Real.log (-t)))
    (hB₀ : IsDoubleNullSolution 3 Λ (bnc04Domain a c H) Ω₀ r₀ φ₀)
    (hBe : IsDoubleNullSolution 3 Λ (bnc04Domain (a-σ) c H) Ωe re φe)
    (hre : ∀ p ∈ bnc04Domain (a-σ) c H, p ∉ centerLine → 0 < re p)
    (hce : ∀ t, (t,t) ∈ bnc04Domain (a-σ) c H →
      re (t,t)=0 ∧ partialV (bnc04Domain (a-σ) c H) re (t,t)=1/2 ∧
        Ωe (t,t)=1 ∧ φe (t,t)=(1-ε₀)*(-q*Real.log (-t)))
    (heq : EqOn Ω₀ Ωe (bnc04Domain a c H) ∧
      EqOn r₀ re (bnc04Domain a c H) ∧ EqOn φ₀ φe (bnc04Domain a c H))
    (hBnc0906 :
      (UniformJetLimit 2 (bndNcWindow d (min δL η) η)
        (fun n => Ω n ∘ bnc0906Translate (cn n)) (Ω₀ ∘ bnc0906Translate c) ∧
       UniformJetLimit 3 (bndNcWindow d (min δL η) η)
        (fun n => r n ∘ bnc0906Translate (cn n)) (r₀ ∘ bnc0906Translate c) ∧
       UniformJetLimit 2 (bndNcWindow d (min δL η) η)
        (fun n => φ n ∘ bnc0906Translate (cn n)) (φ₀ ∘ bnc0906Translate c)) ∧
      (let L := {p : ℝ × ℝ | a ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ c ∧
        p.2-p.1 ≤ δL ∧ p.1 ≤ c-d/2}
       UniformJetLimit 2 L Ω Ω₀ ∧ UniformJetLimit 2 L r r₀ ∧ UniformJetLimit 2 L φ φ₀)) :
    Tendsto (fun n => YClass.ckNorm 2 R
      ((fun ξ => φ n (a,ξ)) ∘ Function.invFunOn (fun ξ => r n (a,ξ)) (Icc a (Xn n)) -
        (fun ξ => φ₀ (a,ξ)) ∘ Function.invFunOn (fun ξ => r₀ (a,ξ)) (Icc a H)))
      atTop (𝓝 0) := by
  have hε₀ : 0 < ε₀ := hεa.trans_le hεmem.1
  have hlimJ : Tendsto εn atTop (𝓝[Icc εa εb] ε₀) :=
    tendsto_nhdsWithin_iff.mpr ⟨hε,Eventually.of_forall hεn⟩
  have hxlim : Tendsto Xn atTop (𝓝 H) := by
    rw [show Xn=(fun n => X (εn n)) from funext hXn,hHX]
    exact (hX ε₀ hεmem).tendsto.comp hlimJ
  have htop : ∀ δ > 0, ∀ θ > 0, c+δ/2 < H-θ → ∀ j ≤ 2, TendstoUniformlyOn
      (fun n => iteratedDerivWithin j
        (fun ξ => bndField (Ω n) (r n) (φ n) (cn n,ξ+(cn n-c)))
        (Icc (c+δ/2) (H-θ)))
      (iteratedDerivWithin j (fun ξ => bndField Ωe re φe (c,ξ))
        (Icc (c+δ/2) (H-θ))) atTop (Icc (c+δ/2) (H-θ)) := by
    intro δ hδ θ hθ hI
    have hi : Elem.uEps ε₀+δ/2 < X ε₀-θ := by simpa only [hc,hHX] using hI
    have hn : ∀ n, EqOn
        (fun ξ => bndField (Ω n) (r n) (φ n) (Elem.uEps (εn n),ξ))
        (bndTopData Dbg Ωbg rbg φbg (εn n))
        (Icc (Elem.uEps (εn n)) (X (εn n))) := by
      simpa only [hcn,hXn] using htrace
    have he : EqOn (fun ξ => bndField Ωe re φe (Elem.uEps ε₀,ξ))
        (bndTopData Dbg Ωbg rbg φbg ε₀) (Icc (Elem.uEps ε₀) (X ε₀)) := by
      simpa only [hc,hHX] using href
    have ht := bndData_actual_top_jets hεa hab hεmem hεn hε hδ hθ hi hX hD
      hΩbg hrbg hφbg hposbg hwidth hmap hn he
    simpa only [hc,hcn,hHX] using ht
  exact bndThmp_data_from_corner hR hxlim hξ hξ₀ hmargin htop hΛ hσ hd hδL hη hε₀
    hc hcn hε ha hH han hHn hB hr hcentre hB₀ hBe hre hce heq hBnc0906

end CriticalCollapse.BnChainE
