module

public import CriticalCollapse.Proofs.BnChainE.BoundaryToCone
public import CriticalCollapse.Proofs.BnChainE.SolutionExtension
public import CriticalCollapse.Proofs.BnChainE.MovingCone

@[expose] public section

set_option autoImplicit false

namespace CriticalCollapse.BnChainE

open Set Filter Topology Bnc181

/-- Graph node BND-THMp, full sequence stability from near/top
boundaries. The actual solutions'
near-centre W convergence and top-data C2 convergence imply C2
convergence of the data formed with the actual full-cone area-radius
inverses. The bulk estimate, cover, removal of translation, closed-
cone jets, positive common slope and inverse/composition argument
are all discharged internally. Only qualitative C3/C4 regularity
of each member is used. These are analytic source-field inputs;
full graph predecessor instantiation is not claimed here. -/
theorem bndThmp_data_from_boundaries
    {a c H σ δ Λ R : ℝ} {s Hn : ℕ → ℝ}
    {Ω r φ : ℕ → ℝ × ℝ → ℝ} {Ω₀ r₀ φ₀ : ℝ × ℝ → ℝ}
    (hR : 0 < R)
    (hgeometry : ∀ n, a < c+s n ∧ c < Hn n)
    (hξ : ∀ n, ∀ p ∈ bnc04Domain a (c+s n) (Hn n+s n),
      0 < partialV (bnc04Domain a (c+s n) (Hn n+s n)) (r n) p)
    (hξ₀ : ∀ p ∈ bnc04Domain (a-σ) c H,
      0 < partialV (bnc04Domain (a-σ) c H) r₀ p)
    (hzero : ∀ n, r n (a,a)=0) (hzero₀ : r₀ (a,a)=0)
    (hmargin : R < r₀ (a,H))
    (hac : a < c) (hσ : 0 < σ) (hδ : 0 < δ) (hH : c+δ/2 < H)
    (hs : Tendsto s atTop (𝓝 0)) (hHn : Tendsto Hn atTop (𝓝 H))
    (hB : ∀ n, IsDoubleNullSolution 3 Λ
      (bnc04Domain a (c+s n) (Hn n+s n)) (Ω n) (r n) (φ n))
    (hr : ∀ n, ∀ p ∈ bnc04Domain a (c+s n) (Hn n+s n),
      p ∉ centerLine → 0 < r n p)
    (hB₀ : IsDoubleNullSolution 3 Λ (bnc04Domain (a-σ) c H) Ω₀ r₀ φ₀)
    (hr₀ : ∀ p ∈ bnc04Domain (a-σ) c H, p ∉ centerLine → 0 < r₀ p)
    (hnear : ∀ ε > 0, ∀ᶠ n in atTop, ∀ p : ℝ × ℝ,
      a-s n ≤ p.1 → p.1 ≤ c → p.1 ≤ p.2 → p.2 ≤ p.1+δ →
        bndJetError
          (bndJet (bnc04Domain (a-s n) c (Hn n))
            (bndField (fun p => Ω n (p.1+s n,p.2+s n))
              (fun p => r n (p.1+s n,p.2+s n))
              (fun p => φ n (p.1+s n,p.2+s n))) p)
          (bndJet (bnc04Domain (a-σ) c H) (bndField Ω₀ r₀ φ₀) p) < ε)
    (htop : ∀ θ > 0, c+δ/2 < H-θ → ∀ j ≤ 2, TendstoUniformlyOn
      (fun n => iteratedDerivWithin j
        (fun ξ => bndField (Ω n) (r n) (φ n) (c+s n,ξ+s n))
        (Icc (c+δ/2) (H-θ)))
      (iteratedDerivWithin j (fun ξ => bndField Ω₀ r₀ φ₀ (c,ξ))
        (Icc (c+δ/2) (H-θ))) atTop (Icc (c+δ/2) (H-θ))) :
    Tendsto (fun n => YClass.ckNorm 2 R
      ((fun ξ => φ n (a,ξ)) ∘
          Function.invFunOn (fun ξ => r n (a,ξ)) (Icc a (Hn n+s n)) -
        (fun ξ => φ₀ (a,ξ)) ∘
          Function.invFunOn (fun ξ => r₀ (a,ξ)) (Icc a H))) atTop (𝓝 0) := by
  let D := fun n => bnc04Domain a (c+s n) (Hn n+s n)
  let K₀ := bnc04Domain (a-σ) c H
  have haH : a < H := by linarith
  have hm (n : ℕ) : MapsTo (fun ξ : ℝ => (a,ξ)) (Icc a (Hn n+s n)) (D n) :=
    fun ξ hξ => ⟨le_rfl,(hgeometry n).1.le,hξ.1,hξ.2⟩
  have hm₀ : MapsTo (fun ξ : ℝ => (a,ξ)) (Icc a H) K₀ :=
    fun ξ hξ => ⟨by linarith,hac.le,hξ.1,hξ.2⟩
  have hregR (n : ℕ) : ContDiffOn ℝ 3 (fun ξ => r n (a,ξ)) (Icc a (Hn n+s n)) :=
    ((hB n).2.2.2.1.of_le (by norm_num)).comp
      (contDiffOn_const.prodMk contDiffOn_id) (hm n)
  have hregF (n : ℕ) : ContDiffOn ℝ 2 (fun ξ => φ n (a,ξ)) (Icc a (Hn n+s n)) :=
    ((hB n).2.2.2.2.1.of_le (by norm_num)).comp
      (contDiffOn_const.prodMk contDiffOn_id) (hm n)
  have hregR₀ : ContDiffOn ℝ 3 (fun ξ => r₀ (a,ξ)) (Icc a H) :=
    (hB₀.2.2.2.1.of_le (by norm_num)).comp
      (contDiffOn_const.prodMk contDiffOn_id) hm₀
  have hregF₀ : ContDiffOn ℝ 2 (fun ξ => φ₀ (a,ξ)) (Icc a H) :=
    (hB₀.2.2.2.2.1.of_le (by norm_num)).comp
      (contDiffOn_const.prodMk contDiffOn_id) hm₀
  have hpos (n : ℕ) (ξ : ℝ) (hξmem : ξ ∈ Icc a (Hn n+s n)) :
      0 < derivWithin (fun ξ => r n (a,ξ)) (Icc a (Hn n+s n)) ξ := by
    rw [bndData_fibre_derivative (path := fun ξ : ℝ => (a,ξ))
      ((hgeometry n).1.trans (by linarith [(hgeometry n).2] : c+s n < Hn n+s n))
      ((hB n).2.2.2.1.differentiableOn (by norm_num))
      (fun x => (hasDerivAt_const x a).prodMk (hasDerivAt_id x)) (hm n) hξmem]
    exact hξ n _ (hm n hξmem)
  have hpos₀ (ξ : ℝ) (hξmem : ξ ∈ Icc a H) :
      0 < derivWithin (fun ξ => r₀ (a,ξ)) (Icc a H) ξ := by
    rw [bndData_fibre_derivative (path := fun ξ : ℝ => (a,ξ)) haH (hB₀.2.2.2.1.differentiableOn (by norm_num))
      (fun x => (hasDerivAt_const x a).prodMk (hasDerivAt_id x)) hm₀ hξmem]
    exact hξ₀ _ (hm₀ hξmem)
  have hjets := bndThmp_cone_jets_from_boundaries hac hσ hδ hH hs hHn
    hB hr hB₀ hr₀ hnear htop
  apply bnc07_routeDirect_moving_cone haH hR
    (by simpa using hHn.add hs) hregR₀ hregF₀ hregR hregF hpos₀ hpos
    hzero₀ hzero hmargin
  · exact fun b hab hbH => (hjets b hab hbH).1
  · exact fun b hab hbH => (hjets b hab hbH).2

end CriticalCollapse.BnChainE
