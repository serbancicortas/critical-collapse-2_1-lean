module

public import CriticalCollapse.Proofs.BnChainE.NearStripAssembly
public import CriticalCollapse.Proofs.BnChainE.BoundaryToData
public import CriticalCollapse.Proofs.BnChainE.ReferenceSlope

@[expose] public section

set_option autoImplicit false

namespace CriticalCollapse.BnChainE

open Set Filter Topology BnChainD Bnc181 GtCt14

/-- Graph node BND-THMp, actual corner-to-data stability
. The complete BNC09-06 conclusion
and the actual logarithmic centre data construct the full near-strip
limit with a reference-only width. The canonical bulk estimate then
gives convergence of the actual original-cone inverse-radius data.
The extended slope is derived by landed BND-POSp and the final data
are identified with the original reference, not merely its extension.
Top-data convergence and actual source-field instantiation remain
analytic inputs, explicitly distinguished from predecessor exports. -/
theorem bndThmp_data_from_corner
    {a c H σ d δL η Λ q ε₀ R : ℝ} {cn Xn εn : ℕ → ℝ}
    {Ω r φ : ℕ → ℝ × ℝ → ℝ} {Ω₀ r₀ φ₀ Ωe re φe : ℝ × ℝ → ℝ}
    (hR : 0 < R) (hXn : Tendsto Xn atTop (𝓝 H))
    (hξ : ∀ n, ∀ p ∈ bnc04Domain a (cn n) (Xn n),
      0 < partialV (bnc04Domain a (cn n) (Xn n)) (r n) p)
    (hξ₀ : ∀ p ∈ bnc04Domain a c H, 0 < partialV (bnc04Domain a c H) r₀ p)
    (hmargin : R < r₀ (a,H))
    (htop : ∀ δ > 0, ∀ θ > 0, c+δ/2 < H-θ → ∀ j ≤ 2, TendstoUniformlyOn
      (fun n => iteratedDerivWithin j
        (fun ξ => bndField (Ω n) (r n) (φ n) (cn n,ξ+(cn n-c)))
        (Icc (c+δ/2) (H-θ)))
      (iteratedDerivWithin j (fun ξ => bndField Ωe re φe (c,ξ))
        (Icc (c+δ/2) (H-θ))) atTop (Icc (c+δ/2) (H-θ)))
    (hΛ : Λ < 0) (hσ : 0 < σ) (hd : 0 < d)
    (hδL : 0 < δL) (hη : 0 < η) (hε₀ : 0 < ε₀)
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
  let s := fun n => cn n-c
  let G := fun t : ℝ => (1-ε₀)*(-q*Real.log (-t))
  let A := fC2Norm (a-2*σ) ((c-d/4)-(a-2*σ)) G+1
  let δ := min (d/2) (min (min δL η) (min η (delta14 (4*(1+|Λ|+A^2)))))
  have hs : Tendsto s atTop (𝓝 0) := by
    have hu := (Elem.bn01_continuousOn.continuousAt (isOpen_Ioi.mem_nhds hε₀)).tendsto.comp hε
    simpa only [s,hcn,hc,Function.comp_def,sub_self] using hu.sub_const (Elem.uEps ε₀)
  have hac : a < c := by linarith [le_max_left d η]
  have hcH : c < H := by linarith
  have hgeom (n : ℕ) : a < cn n ∧ cn n < Xn n := by
    have h := han n
    have hu := hHn n
    have hm := le_max_left d η
    exact ⟨by linarith,by linarith⟩
  obtain ⟨hδ,_,_,hδη,hnear⟩ := bndNc_full_near_strip hΛ hσ hd hδL hη hε₀ hc hcn hε
    ha hH han hHn hB hr hcentre hB₀ hBe hre hce heq hBnc0906
  have hδH : c+δ/2 < H := by linarith
  obtain ⟨c₀,hc₀,hbound⟩ := bndThmp_extended_slope hΛ hac hcH hσ hB₀ hBe hce
    (fun p hp => (heq.2.1 hp).symm) hξ₀
  have hzero (n : ℕ) : r n (a,a)=0 :=
    (hcentre n a ⟨le_rfl,(hgeom n).1.le,le_rfl,((hgeom n).1.trans (hgeom n).2).le⟩).1
  have hzeroe : re (a,a)=0 := (hce a ⟨by linarith,hac.le,le_rfl,(hac.trans hcH).le⟩).1
  have hB' (n : ℕ) : IsDoubleNullSolution 3 Λ
      (bnc04Domain a (c+s n) ((Xn n-s n)+s n)) (Ω n) (r n) (φ n) := by
    simpa only [s,add_sub_cancel,sub_add_cancel] using hB n
  have hr' (n : ℕ) : ∀ p ∈ bnc04Domain a (c+s n) ((Xn n-s n)+s n),
      p ∉ centerLine → 0 < r n p := by
    simpa only [s,add_sub_cancel,sub_add_cancel] using hr n
  have hξ' (n : ℕ) : ∀ p ∈ bnc04Domain a (c+s n) ((Xn n-s n)+s n),
      0 < partialV (bnc04Domain a (c+s n) ((Xn n-s n)+s n)) (r n) p := by
    simpa only [s,add_sub_cancel,sub_add_cancel] using hξ n
  have hgeom' (n : ℕ) : a < c+s n ∧ c < Xn n-s n := by
    dsimp [s]
    have hg := hgeom n
    exact ⟨by linarith,by linarith⟩
  have hlim := bndThmp_data_from_boundaries hR hgeom' hξ'
    (fun p hp => hc₀.trans_le (hbound p hp).2) hzero hzeroe
    (by rw [← heq.2.1 (show (a,H) ∈ bnc04Domain a c H from
      ⟨le_rfl,hac.le,(hac.trans hcH).le,le_rfl⟩)]; exact hmargin)
    hac hσ hδ hδH hs (by simpa using hXn.sub hs) hB' hr' hBe hre hnear
    (by simpa only [s,add_sub_cancel] using htop δ hδ)
  have hm : MapsTo (fun ξ : ℝ => (a,ξ)) (Icc a H) (bnc04Domain a c H) :=
    fun ξ hξ => ⟨le_rfl,hac.le,hξ.1,hξ.2⟩
  have hme : MapsTo (fun ξ : ℝ => (a,ξ)) (Icc a H) (bnc04Domain (a-σ) c H) :=
    fun ξ hξ => ⟨by linarith,hac.le,hξ.1,hξ.2⟩
  have hreg₀ : ContDiffOn ℝ 3 (fun ξ => r₀ (a,ξ)) (Icc a H) :=
    (hB₀.2.2.2.1.of_le (by norm_num)).comp (contDiffOn_const.prodMk contDiffOn_id) hm
  have hrege : ContDiffOn ℝ 3 (fun ξ => re (a,ξ)) (Icc a H) :=
    (hBe.2.2.2.1.of_le (by norm_num)).comp (contDiffOn_const.prodMk contDiffOn_id) hme
  have hpos₀ (ξ : ℝ) (hξmem : ξ ∈ Icc a H) :
      0 < derivWithin (fun ξ => r₀ (a,ξ)) (Icc a H) ξ := by
    rw [bndData_fibre_derivative (path := fun ξ : ℝ => (a,ξ)) (hac.trans hcH)
      (hB₀.2.2.2.1.differentiableOn (by norm_num))
      (fun x => (hasDerivAt_const x a).prodMk (hasDerivAt_id x)) hm hξmem]
    exact hξ₀ _ (hm hξmem)
  have hpose (ξ : ℝ) (hξmem : ξ ∈ Icc a H) :
      0 < derivWithin (fun ξ => re (a,ξ)) (Icc a H) ξ := by
    rw [bndData_fibre_derivative (path := fun ξ : ℝ => (a,ξ)) (hac.trans hcH)
      (hBe.2.2.2.1.differentiableOn (by norm_num))
      (fun x => (hasDerivAt_const x a).prodMk (hasDerivAt_id x)) hme hξmem]
    exact hc₀.trans_le (hbound _ (hme hξmem)).2
  have hzero₀ : r₀ (a,a)=0 := (heq.2.1 (hm ⟨le_rfl,(hac.trans hcH).le⟩)).trans hzeroe
  have hright : R ≤ re (a,H) := by
    rw [← heq.2.1 (hm ⟨(hac.trans hcH).le,le_rfl⟩)]
    exact hmargin.le
  have hchart₀ := bnc07_common_segment_chart (hac.trans hcH) hreg₀ hpos₀ hzero₀ hmargin.le
  have hcharte := bnc07_common_segment_chart (hac.trans hcH) hrege hpose hzeroe hright
  have hmono : StrictMonoOn (fun ξ => r₀ (a,ξ)) (Icc a H) :=
    strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc a H) hreg₀.continuousOn
      (fun x hx => ((hreg₀.differentiableOn (by norm_num) x
        (interior_subset hx)).hasDerivWithinAt).mono interior_subset)
      (fun x hx => hpos₀ x (interior_subset hx))
  have href : EqOn
      ((fun ξ => φe (a,ξ)) ∘ Function.invFunOn (fun ξ => re (a,ξ)) (Icc a H))
      ((fun ξ => φ₀ (a,ξ)) ∘ Function.invFunOn (fun ξ => r₀ (a,ξ)) (Icc a H)) (Icc 0 R) := by
    intro ρ hρ
    have hinv : Function.invFunOn (fun ξ => r₀ (a,ξ)) (Icc a H) ρ =
        Function.invFunOn (fun ξ => re (a,ξ)) (Icc a H) ρ := by
      apply hmono.injOn (hchart₀.2.1 hρ) (hcharte.2.1 hρ)
      exact (hchart₀.2.2 ρ hρ).trans
        ((heq.2.1 (hm (hcharte.2.1 hρ))).trans (hcharte.2.2 ρ hρ)).symm
    simp only [Function.comp_apply]
    rw [hinv]
    exact (heq.2.2 (hm (hcharte.2.1 hρ))).symm
  have hfinal := hlim.congr' (Eventually.of_forall (fun n => bnc07_ckNorm_congr
    (fun ρ hρ => by
      simp only [Pi.sub_apply]
      rw [href hρ])))
  simpa only [sub_add_cancel,Pi.sub_def] using hfinal

end CriticalCollapse.BnChainE
