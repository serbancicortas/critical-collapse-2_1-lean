module

public import CriticalCollapse.Proofs.BnChainD.BulkRadiusConstraints
public import CriticalCollapse.Proofs.BnChainD.ClosedBulkTransport
public import CriticalCollapse.Proofs.Cext206.MixedGeometry

@[expose] public section
set_option autoImplicit false

namespace CriticalCollapse.BnChainD

open Set Filter Topology Bnc181 GGGou2 GtCt14 CtxHol

/-- Graph node BNC09-07. The open clearance
region is dense in the closed bulk, including the two ends of the
starting characteristic. A uniform bound on an ambient third-order
word therefore retains its constant when the clearance is attained. -/
theorem bnc0907_close_clearance_rows {a c X δ : ℝ}
    (ha : a < c) (hδ : 0 < δ) (hX : c+δ ≤ X)
    {f : ℝ × ℝ → ℝ} {B : ℝ} (w : List Bool) (hw : w.length ≤ 3) :
    let D := bnc04Domain a c X
    ContDiffOn ℝ 3 f D →
    (∀ p ∈ D, δ < p.2-p.1 → |wordPartial D w f p| ≤ B) →
    ∀ p ∈ D, δ ≤ p.2-p.1 → |wordPartial D w f p| ≤ B := by
  intro D hf hB p hp hgap
  let E := D ∩ {q : ℝ × ℝ | δ < q.2-q.1}
  let q := (a,X)
  have hq : q ∈ D := ⟨le_rfl,ha.le,by dsimp [q]; linarith,le_rfl⟩
  have hqgap : δ < q.2-q.1 := by dsimp [q]; linarith
  have hseg : openSegment ℝ p q ⊆ E := by
    intro z hz
    have hzD := (Cext206.bn17_convex a c X).segment_subset hp hq
      (openSegment_subset_segment ℝ p q hz)
    obtain ⟨s,t,hs,ht,hst,rfl⟩ := hz
    refine ⟨hzD,?_⟩
    change δ < (s*p.2+t*q.2)-(s*p.1+t*q.1)
    calc
      δ = s*δ+t*δ := by linear_combination -δ*hst
      _ < s*(p.2-p.1)+t*(q.2-q.1) :=
        add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left hgap hs.le)
          (mul_lt_mul_of_pos_left hqgap ht)
      _ = _ := by ring
  have hcl : p ∈ closure E :=
    closure_mono hseg (segment_subset_closure_openSegment (left_mem_segment ℝ p q))
  have hDiff := Cext206.bn17_uniqueDiff ha (by linarith : c < X)
  have hcont := (Gt10Ck.contDiffOn_wordPartial hDiff w 0
    (hf.of_le (by simpa using hw))).continuousOn
  exact ContinuousWithinAt.closure_le hcl ((hcont p hp).abs.mono inter_subset_left)
    continuousWithinAt_const (fun z hz => hB z hz.1 hz.2)

private theorem bulk_clearance_geometry {a c X δ : ℝ}
    (ha : a < c) (hδ : 0 < δ) (hX : c+δ ≤ X) :
    let S := bnc04Domain a c X ∩ {p : ℝ × ℝ | δ ≤ p.2-p.1}
    Convex ℝ S ∧ UniqueDiffOn ℝ S ∧ S ⊆ closure (interior S) := by
  intro S
  let gap : (ℝ × ℝ) →ₗ[ℝ] ℝ := LinearMap.snd ℝ ℝ ℝ - LinearMap.fst ℝ ℝ ℝ
  have hconv : Convex ℝ S :=
    (Cext206.bn17_convex _ _ _).inter ((convex_Ici δ).linear_preimage gap)
  let O := (Prod.fst ⁻¹' Ioo a c ∩ (fun p : ℝ × ℝ => p.2-p.1) ⁻¹' Ioi δ) ∩
    Prod.snd ⁻¹' Iio X
  have ho : IsOpen O := ((isOpen_Ioo.preimage continuous_fst).inter
    (isOpen_Ioi.preimage (continuous_snd.sub continuous_fst))).inter
    (isOpen_Iio.preimage continuous_snd)
  have hsub : O ⊆ S := by
    intro p hp
    change ((a < p.1 ∧ p.1 < c) ∧ δ < p.2-p.1) ∧ p.2 < X at hp
    exact ⟨⟨hp.1.1.1.le,hp.1.1.2.le,by linarith [hp.1.2],hp.2.le⟩,hp.1.2.le⟩
  have hne : (interior S).Nonempty := by
    refine ⟨((a+c)/2,(a+3*c)/4+δ),interior_maximal hsub ho ?_⟩
    change ((a < (a+c)/2 ∧ (a+c)/2 < c) ∧ δ < (a+3*c)/4+δ-(a+c)/2) ∧
      (a+3*c)/4+δ < X
    exact ⟨⟨⟨by linarith,by linarith⟩,by linarith⟩,by linarith⟩
  have hd := uniqueDiffOn_convex hconv hne
  have hcl : S ⊆ closure (interior S) := by
    rw [hconv.closure_interior_eq_closure_of_nonempty_interior hne]
    exact subset_closure
  exact ⟨hconv,hd,hcl⟩

/-- Graph node BNC09-07. The seven uniform
Lipschitz estimates hold in the original within-domain derivatives on
the closed bulk, even when the available pointwise estimates were
proved with a strict clearance. -/
theorem bnc0907_closed_lipschitz_of_clearance_rows {Λ m ρ C : ℝ}
    (hm : 0 < m) (hρ : 0 < ρ) (hC : 0 ≤ C) :
    ∃ L : NNReal, ∀ {a c X δ : ℝ}, a < c → 0 < δ → c+δ ≤ X →
      ∀ {Ω r φ : ℝ × ℝ → ℝ},
      let D := bnc04Domain a c X
      let S := D ∩ {p : ℝ × ℝ | δ ≤ p.2-p.1}
      let ω := fun p => Real.log (Ω p)
      IsDoubleNullSolution 3 Λ D Ω r φ →
      (∀ p ∈ S, m ≤ Ω p ∧ ρ ≤ r p) →
      (∀ p ∈ D, δ < p.2-p.1 →
        (∀ f ∈ [Ω,r,φ], ∀ w : List Bool, w.length ≤ 2 → |wordPartial D w f p| ≤ C) ∧
        |wordPartial D [false,false,false] φ p| ≤ C ∧
        |wordPartial D [false,false,false] ω p| ≤ C) →
      LipschitzOnWith L (partialV D (partialV D φ)) S ∧
      LipschitzOnWith L (partialV D (partialV D ω)) S ∧
      LipschitzOnWith L (partialU D (partialV D ω)) S ∧
      LipschitzOnWith L (fun p =>
        -(partialU D r p*partialV D φ p+partialV D r p*partialU D φ p)/(2*r p)) S ∧
      LipschitzOnWith L (partialU D (partialU D r)) S ∧
      LipschitzOnWith L (partialU D (partialV D r)) S ∧
      LipschitzOnWith L (partialV D (partialV D r)) S := by
  obtain ⟨L,hL⟩ := bnc0907_bulk_lipschitz_of_outgoing_rows (Λ := Λ) hm hρ hC
  refine ⟨L,?_⟩
  intro a c X δ ha hδ hX Ω r φ D S ω hs hlow hrows
  obtain ⟨hconv,hd,hcl⟩ := bulk_clearance_geometry ha hδ hX
  have hSD : S ⊆ D := inter_subset_left
  have hsol := Model2.isDoubleNullSolution_mono hs hSD hd
  have word {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 3 f D) (w : List Bool)
      (hw : w.length ≤ 3) : EqOn (wordPartial S w f) (wordPartial D w f) S :=
    GtCore148.gt22_words_subset hSD hd hs.2.1 w (hf.of_le (by exact_mod_cast hw))
  have cr : ContDiffOn ℝ 3 r D := hs.2.2.2.1.of_le (by norm_num)
  have cφ := hs.2.2.2.2.1
  have cω : ContDiffOn ℝ 3 ω D := hs.2.2.1.log
    (fun p hp => (hs.2.2.2.2.2.1 p hp).ne')
  have bound {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 3 f D) (hfield : f ∈ [Ω,r,φ]) :
      JetDist 2 S f (fun _ => 0) C := by
    apply GtCore148.gt22_jetDist_of_words
    intro w hw p hp
    have hw' : w.length ≤ 3 := hw.trans (by decide)
    rw [word hf w hw' hp]
    exact bnc0907_close_clearance_rows ha hδ hX w hw' hf
      (fun q hq hqg => (hrows q hq hqg).1 f hfield w hw) p hp.1 hp.2
  obtain ⟨lφ,lω,lmix,lG,lUU,lUV,lVV⟩ := hL S Ω r φ hsol hconv hcl
    (fun p hp => (hlow p hp).1) (fun p hp => (hlow p hp).2)
    (bound hs.2.2.1 (by simp)) (bound cr (by simp)) (bound cφ (by simp)) (by
      intro p hp
      change |wordPartial S [false,false,false] φ p| ≤ C ∧
        |wordPartial S [false,false,false] ω p| ≤ C
      rw [word cφ [false,false,false] (by decide) hp,
        word cω [false,false,false] (by decide) hp]
      exact ⟨bnc0907_close_clearance_rows ha hδ hX _ (by decide) cφ
        (fun q hq hqg => (hrows q hq hqg).2.1) p hp.1 hp.2,
        bnc0907_close_clearance_rows ha hδ hX _ (by decide) cω
          (fun q hq hqg => (hrows q hq hqg).2.2) p hp.1 hp.2⟩)
  have lipWord {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 3 f D) (w : List Bool)
      (hw : w.length ≤ 3) (hl : LipschitzOnWith L (wordPartial S w f) S) :
      LipschitzOnWith L (wordPartial D w f) S := by
    intro p hp q hq
    rw [← word hf w hw hp,← word hf w hw hq]
    exact hl hp hq
  refine ⟨lipWord cφ [false,false] (by decide) lφ,lipWord cω [false,false] (by decide) lω,
    lipWord cω [true,false] (by decide) lmix,?_,lipWord cr [true,true] (by decide) lUU,
    lipWord cr [true,false] (by decide) lUV,lipWord cr [false,false] (by decide) lVV⟩
  have he (p : ℝ × ℝ) (hp : p ∈ S) :
      phiForcing S r φ p =
        -(partialU D r p*partialV D φ p+partialV D r p*partialU D φ p)/(2*r p) := by
    change -(wordPartial S [true] r p*wordPartial S [false] φ p+
        wordPartial S [false] r p*wordPartial S [true] φ p)/(2*r p) = _
    rw [word cr [true] (by decide) hp,word cr [false] (by decide) hp,
      word cφ [true] (by decide) hp,word cφ [false] (by decide) hp]
    rfl
  intro p hp q hq
  dsimp only
  rw [← he p hp,← he q hq]
  exact lG hp hq

/-- Graph node BNC09-07. The moving-endpoint
transport uses pointwise second-jet estimates on the strict bulk.
The estimates extend to the starting characteristic before applying
the coupled scalar and log-lapse transport. -/
theorem bnc0907_closed_transport_of_clearance_rows
    {a δ T m ρ C Λ : ℝ} (hδ : 0 < δ) (hm : 0 < m) (hρ : 0 < ρ) (hC : 0 ≤ C)
    {c X : ℕ → ℝ} {Ω r φ : ℕ → ℝ × ℝ → ℝ}
    (ha : ∀ n, a < c n) (hwidth : ∀ n, c n+δ ≤ X n) (hspan : ∀ n, X n-a ≤ T) :
    let D := fun n => bnc04Domain a (c n) (X n)
    let S := fun n => D n ∩ {p : ℝ × ℝ | δ ≤ p.2-p.1}
    let y := fun n => partialU (D n) (partialU (D n) (φ n))
    let w := fun n => partialU (D n) (partialU (D n) (fun p => Real.log (Ω n p)))
    (∀ n, IsDoubleNullSolution 3 Λ (D n) (Ω n) (r n) (φ n)) →
    (∀ n p, p ∈ S n → m ≤ Ω n p ∧ ρ ≤ r n p) →
    (∀ n p, p ∈ D n → δ < p.2-p.1 →
      ∀ f ∈ [Ω n,r n,φ n], ∀ z : List Bool, z.length ≤ 2 → |wordPartial (D n) z f p| ≤ C) →
    (∀ ε > 0, ∃ d > 0, ∀ᶠ n in atTop, ∀ u ∈ Icc a (c n), ∀ v ∈ Icc a (c n),
      |u-v| < d → |y n (u,u+δ)-y n (v,v+δ)| ≤ ε ∧
        |w n (u,u+δ)-w n (v,v+δ)| ≤ ε) →
    ∀ ε > 0, ∃ d > 0, ∀ᶠ n in atTop, ∀ p ∈ S n, ∀ q ∈ S n, dist p q < d →
      |y n p-y n q| < ε ∧ |w n p-w n q| < ε := by
  intro D S y w hs hlower hrows hstart
  apply bnc0907_closed_bulk_transport_of_second_bounds hδ hm hρ hC ha hwidth hspan hs
    hlower _ hstart
  intro n
  have hS := (bulk_clearance_geometry (ha n) hδ (hwidth n)).2.1
  have jet {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 3 f (D n)) (hfield : f ∈ [Ω n,r n,φ n]) :
      JetDist 2 (S n) f (fun _ => 0) C := by
    apply GtCore148.gt22_jetDist_of_words
    intro z hz p hp
    have hz' : z.length ≤ 3 := hz.trans (by decide)
    have he := GtCore148.gt22_words_subset
      (show S n ⊆ D n from inter_subset_left) hS (hs n).2.1 z
      (hf.of_le (by exact_mod_cast hz')) hp
    rw [he]
    exact bnc0907_close_clearance_rows (ha n) hδ (hwidth n) z hz' hf
      (fun q hq hgap => hrows n q hq hgap f hfield z hz) p hp.1 hp.2
  exact ⟨jet (hs n).2.2.1 (by simp),
    jet ((hs n).2.2.2.1.of_le (by norm_num)) (by simp),
    jet (hs n).2.2.2.2.1 (by simp)⟩

end CriticalCollapse.BnChainD
