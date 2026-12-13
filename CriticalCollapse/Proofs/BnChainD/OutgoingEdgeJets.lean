module

public import CriticalCollapse.Proofs.BnChainD.Interpolation
public import CriticalCollapse.Proofs.BnChainA.EdgeDataLimit
public import CriticalCollapse.Proofs.BnChainD.QuadrantScalarUpgrade
public import CriticalCollapse.Proofs.BnChainD.RadiusConstraintConvergence
public import CriticalCollapse.Proofs.CextO2.OldEdges
public import CriticalCollapse.Proofs.Pers259.ConeTrace
public import CriticalCollapse.Proofs.GarfProv.Bridge

@[expose] public section

set_option autoImplicit false

namespace CriticalCollapse.BnChainD

open Set Filter Topology YClass Bnc04b Bnc04d GtCt14 GGGou2

/-- Graph node BNC09-06. On the common outgoing
edge, joint continuity of the translated prescribed values and the
source order-three bound imply uniform convergence through order two.
The derivatives are the ambient outgoing derivatives even at the vertex. -/
theorem bnc0906_outgoing_edge_jets
    {J : Set ℝ} {ε₀ η M : ℝ} {εn : ℕ → ℝ} {c : ℝ → ℝ}
    {D : ℝ → Set (ℝ × ℝ)} {F : ℝ → ℝ × ℝ → ℝ} {data : ℝ × ℝ → ℝ}
    (hJ : IsCompact J) (hε₀ : ε₀ ∈ J) (hmem : ∀ k, εn k ∈ J)
    (hlim : Tendsto εn atTop (𝓝 ε₀)) (hη : 0 < η)
    (hD : ∀ ε ∈ J, UniqueDiffOn ℝ (D ε))
    (hmap : ∀ ε ∈ J, MapsTo (fun t : ℝ => (c ε,c ε+t)) (Icc 0 η) (D ε))
    (hF : ∀ ε ∈ J, ContDiffOn ℝ 2 (F ε) (D ε))
    (hreg : ∀ ε ∈ J, ContDiffOn ℝ 3 (fun t => F ε (c ε,c ε+t)) (Icc 0 η))
    (hdata : ContinuousOn data (J ×ˢ Icc 0 η))
    (htrace : ∀ ε ∈ J, ∀ t ∈ Icc 0 η, F ε (c ε,c ε+t) = data (ε,t))
    (hbound : ∀ ε ∈ J, ckNorm 3 η (fun t => F ε (c ε,c ε+t)) ≤ M) :
    ∀ j ≤ 2, TendstoUniformlyOn
      (fun k t => (partialV (D (εn k)))^[j] (F (εn k)) (c (εn k),c (εn k)+t))
      (fun t => (partialV (D ε₀))^[j] (F ε₀) (c ε₀,c ε₀+t)) atTop (Icc 0 η) := by
  let trace := fun ε t => F ε (c ε,c ε+t)
  have hvalues : TendstoUniformlyOn (fun k => trace (εn k)) (trace ε₀)
      atTop (Icc 0 η) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ρ hρ
    obtain ⟨δ,hδ,hclose⟩ := Metric.uniformContinuousOn_iff.mp
      ((hJ.prod isCompact_Icc).uniformContinuousOn_of_continuous hdata) ρ hρ
    filter_upwards [Metric.tendsto_nhds.mp hlim δ hδ] with k hk t ht
    change dist (F ε₀ (c ε₀,c ε₀+t)) (F (εn k) (c (εn k),c (εn k)+t)) < ρ
    rw [htrace _ hε₀ t ht,htrace _ (hmem k) t ht]
    apply hclose _ ⟨hε₀,ht⟩ _ ⟨hmem k,ht⟩
    simpa [Prod.dist_eq] using (show dist ε₀ (εn k) < δ by rwa [dist_comm])
  have hnorm := bnc07_route_interpolation hη (fun k => hreg _ (hmem k))
    (hreg _ hε₀) (fun k => hbound _ (hmem k)) hvalues
  have hreg2 (ε : ℝ) (he : ε ∈ J) : ContDiffOn ℝ 2 (trace ε) (Icc 0 η) :=
    (hreg ε he).of_le (by norm_num)
  intro j hj
  have hderiv (ε : ℝ) (he : ε ∈ J) (t : ℝ) (ht : t ∈ Icc 0 η) :=
    Bnc293.bnc09RpLoc_trace_v (hD ε he) hη (hmap ε he) j
      ((hF ε he).of_le (by exact_mod_cast hj)) t ht
  have hjet := BnChainA.bnc09RpLoc_ckNorm_jet_limit hη hj
    (fun k => hreg2 _ (hmem k)) (hreg2 _ hε₀) hnorm
  exact (hjet.congr (Eventually.of_forall (fun k t ht => hderiv _ (hmem k) t ht))).congr_right
    (fun t ht => hderiv _ hε₀ t ht)

/-- Graph node BNC09-06. The normalized frozen
solutions have the required pure outgoing scalar and log-lapse second
derivative limits on the closed quadrant. Only the prescribed traces
need order three, as in the BNC09-03 hypotheses. -/
theorem bnc0906_quadrant_outgoing_rows
    {J : Set ℝ} {ε₀ c η M : ℝ} {εn : ℕ → ℝ}
    {Ω r φ : ℝ → ℝ × ℝ → ℝ} {Λ : ℝ}
    (hJ : IsCompact J) (hε₀ : ε₀ ∈ J) (hmem : ∀ k, εn k ∈ J)
    (hlim : Tendsto εn atTop (𝓝 ε₀)) (hη : 0 < η)
    (hs : ∀ ε ∈ J, IsDoubleNullSolution 2 Λ (bncQuadrant c η) (Ω ε) (r ε) (φ ε))
    (hcontφ : ContinuousOn (fun a : ℝ × ℝ => φ a.1 (c,c+a.2)) (J ×ˢ Icc 0 η))
    (hcontΩ : ContinuousOn (fun a : ℝ × ℝ => Ω a.1 (c,c+a.2)) (J ×ˢ Icc 0 η))
    (hreg : ∀ ε ∈ J,
      ContDiffOn ℝ 3 (fun t => φ ε (c,c+t)) (Icc 0 η) ∧
      ContDiffOn ℝ 3 (fun t => Real.log (Ω ε (c,c+t))) (Icc 0 η))
    (hbound : ∀ ε ∈ J, ckNorm 3 η (fun t => φ ε (c,c+t)) ≤ M ∧
      ckNorm 3 η (fun t => Real.log (Ω ε (c,c+t))) ≤ M) :
    let Q := bncQuadrant c η
    let ω := fun ε p => Real.log (Ω ε p)
    TendstoUniformlyOn
      (fun k p => partialV Q (partialV Q (φ (εn k))) (c,p.2))
      (fun p => partialV Q (partialV Q (φ ε₀)) (c,p.2)) atTop Q ∧
    TendstoUniformlyOn
      (fun k p => partialV Q (partialV Q (ω (εn k))) (c,p.2))
      (fun p => partialV Q (partialV Q (ω ε₀)) (c,p.2)) atTop Q := by
  intro Q ω
  have hmap : MapsTo (fun t : ℝ => (c,c+t)) (Icc 0 η) Q := by
    intro t ht
    exact ⟨⟨by linarith,le_rfl⟩,by linarith [ht.1],by linarith [ht.2]⟩
  have hΩ (ε : ℝ) (he : ε ∈ J) (p : ℝ × ℝ) (hp : p ∈ Q) : 0 < Ω ε p :=
    (hs ε he).2.2.2.2.2.1 p hp
  have hcontω : ContinuousOn (fun a : ℝ × ℝ => ω a.1 (c,c+a.2)) (J ×ˢ Icc 0 η) :=
    hcontΩ.log (fun p hp => (hΩ p.1 hp.1 _ (hmap hp.2)).ne')
  have lift {F : ℝ → ℝ × ℝ → ℝ} (hf : ∀ ε ∈ J, ContDiffOn ℝ 2 (F ε) Q)
      (hc : ContinuousOn (fun a : ℝ × ℝ => F a.1 (c,c+a.2)) (J ×ˢ Icc 0 η))
      (hr : ∀ ε ∈ J, ContDiffOn ℝ 3 (fun t => F ε (c,c+t)) (Icc 0 η))
      (hb : ∀ ε ∈ J, ckNorm 3 η (fun t => F ε (c,c+t)) ≤ M) :
      TendstoUniformlyOn
        (fun k p => partialV Q (partialV Q (F (εn k))) (c,p.2))
        (fun p => partialV Q (partialV Q (F ε₀)) (c,p.2)) atTop Q := by
    have hu := (bnc0904_closed_calculus c hη).1
    have h := bnc0906_outgoing_edge_jets (c := fun _ => c) (D := fun _ => Q)
      hJ hε₀ hmem hlim hη (fun _ _ => hu) (fun _ _ => hmap) hf hr hc
      (fun _ _ _ _ => rfl) hb 2 le_rfl
    have hsub : MapsTo (fun p : ℝ × ℝ => p.2-c) Q (Icc 0 η) :=
      fun p hp => ⟨by linarith [hp.2.1],by linarith [hp.2.2]⟩
    have hcancel (y : ℝ) : c+(y-c)=y := by ring
    simpa only [Function.comp_def,Function.iterate_succ_apply',Function.iterate_zero_apply,
      hcancel] using (h.comp (fun p : ℝ × ℝ => p.2-c)).mono hsub
  exact ⟨lift (fun ε he => (hs ε he).2.2.2.2.1) hcontφ
      (fun ε he => (hreg ε he).1) (fun ε he => (hbound ε he).1),
    lift (fun ε he => (hs ε he).2.2.1.log (fun p hp => (hΩ ε he p hp).ne')) hcontω
      (fun ε he => (hreg ε he).2) (fun ε he => (hbound ε he).2)⟩

/-- Graph node BNC09-06. Given the first-jet
quadrant limit and the incoming trace limits, the source outgoing
data give the remaining transport initial values. The scalar AXC2b
upgrade, lapse wave transport, and radius constraints then converge
on the same closed quadrant. -/
theorem bnc0906_quadrant_upgrade_of_edge_data
    {J : Set ℝ} {ε₀ c η m B M Λ : ℝ} {εn : ℕ → ℝ}
    {Ω r φ : ℝ → ℝ × ℝ → ℝ}
    (hJ : IsCompact J) (hε₀ : ε₀ ∈ J) (hmem : ∀ k, εn k ∈ J)
    (hlim : Tendsto εn atTop (𝓝 ε₀)) (hη : 0 < η)
    (hm : (1:ℝ)/4 ≤ m) (hsmall : Ready141.gtCtAxc2bFlatFactor*(B/m)^3 ≤ 1/2)
    (hs : ∀ ε ∈ J, IsDoubleNullSolution 2 Λ (bncQuadrant c η) (Ω ε) (r ε) (φ ε))
    (hg : ∀ ε ∈ J, CornerGeometry c η (r ε) m B)
    (hcontφ : ContinuousOn (fun a : ℝ × ℝ => φ a.1 (c,c+a.2)) (J ×ˢ Icc 0 η))
    (hcontΩ : ContinuousOn (fun a : ℝ × ℝ => Ω a.1 (c,c+a.2)) (J ×ˢ Icc 0 η))
    (hreg : ∀ ε ∈ J,
      ContDiffOn ℝ 3 (fun t => φ ε (c,c+t)) (Icc 0 η) ∧
      ContDiffOn ℝ 3 (fun t => Real.log (Ω ε (c,c+t))) (Icc 0 η))
    (hbound : ∀ ε ∈ J, ckNorm 3 η (fun t => φ ε (c,c+t)) ≤ M ∧
      ckNorm 3 η (fun t => Real.log (Ω ε (c,c+t))) ≤ M) :
    let Q := bncQuadrant c η
    let ω := fun ε p => Real.log (Ω ε p)
    UniformJetLimit 2 Q (fun k => r (εn k)) (r ε₀) →
    UniformJetLimit 1 Q (fun k => ω (εn k)) (ω ε₀) →
    UniformJetLimit 1 Q (fun k => φ (εn k)) (φ ε₀) →
    (∀ w : List Bool, w.length ≤ 2 → TendstoUniformlyOn
      (fun k => wordPartial Q w (φ (εn k))) (wordPartial Q w (φ ε₀))
      atTop {p ∈ Q | p.2 = c}) →
    (∀ w : List Bool, w.length ≤ 2 → TendstoUniformlyOn
      (fun k => wordPartial Q w (ω (εn k))) (wordPartial Q w (ω ε₀))
      atTop {p ∈ Q | p.2 = c}) →
    UniformJetLimit 3 Q (fun k => r (εn k)) (r ε₀) ∧
    UniformJetLimit 2 Q (fun k => ω (εn k)) (ω ε₀) ∧
    UniformJetLimit 2 Q (fun k => φ (εn k)) (φ ε₀) := by
  intro Q ω lr lω lφ hφin hωin
  have hu := (bnc0904_closed_calculus c hη).1
  have left (u : ℝ) (hu : u ∈ Icc (c-η) c) : (u,c) ∈ Q :=
    ⟨hu,le_rfl,by linarith⟩
  have right (v : ℝ) (hv : v ∈ Icc c (c+η)) : (c,v) ∈ Q :=
    ⟨⟨by linarith,le_rfl⟩,hv⟩
  have hΩpos (ε : ℝ) (he : ε ∈ J) (p : ℝ × ℝ) (hp : p ∈ Q) : 0 < Ω ε p :=
    (hs ε he).2.2.2.2.2.1 p hp
  have hlog (ε : ℝ) (he : ε ∈ J) : ContDiffOn ℝ 2 (ω ε) Q :=
    (hs ε he).2.2.1.log (fun p hp => (hΩpos ε he p hp).ne')
  have hExp (ε : ℝ) (he : ε ∈ J) :
      IsDoubleNullSolution 2 Λ Q (fun p => Real.exp (ω ε p)) (r ε) (φ ε) :=
    GarfProv.solution_congr (fun p hp => Real.exp_log (hΩpos ε he p hp))
      (fun _ _ => rfl) (fun _ _ => rfl) (hs ε he)
  have pair := bnc0906_quadrant_outgoing_rows hJ hε₀ hmem hlim hη hs
    hcontφ hcontΩ hreg hbound
  have φU := ((hφin [true,true] (by decide)).comp (fun p : ℝ × ℝ => (p.1,c))).mono
    (s' := Q) (fun p hp => ⟨left p.1 hp.1,rfl⟩)
  have φM := ((hφin [true,false] (by decide)).comp (fun p : ℝ × ℝ => (p.1,c))).mono
    (s' := Q) (fun p hp => ⟨left p.1 hp.1,rfl⟩)
  obtain ⟨cφ,lφ₂⟩ := bnc0906_quadrant_scalar_upgrade hη hm (hg _ hε₀)
    (fun k => hg _ (hmem k)) hsmall (fun k => hs _ (hmem k))
    ((hs _ hε₀).2.2.2.2.1.of_le (by norm_num)) lr lφ
    (by simpa only [Function.comp_def,wordPartial] using φM)
    pair.1 (by simpa only [Function.comp_def,wordPartial] using φU)
  have ωU := ((hωin [true,true] (by decide)).comp (fun u : ℝ => (u,c))).mono
    (s' := Icc (c-η) c) (fun u hu => ⟨left u hu,rfl⟩)
  have ωV := (pair.2.comp (fun v : ℝ => (c,v))).mono (s' := Icc c (c+η)) right
  have hU (ε : ℝ) (he : ε ∈ J) (u : ℝ) (hu' : u ∈ Icc (c-η) c) :
      iteratedDerivWithin 2 (fun t => ω ε (t,c)) (Icc (c-η) c) u =
        partialU Q (partialU Q (ω ε)) (u,c) :=
    CextO2.secondWithin_horizontalTrace hu (uniqueDiffOn_Icc (by linarith))
      (hlog ε he) left hu'
  have hV (ε : ℝ) (he : ε ∈ J) (v : ℝ) (hv : v ∈ Icc c (c+η)) :
      iteratedDerivWithin 2 (fun t => ω ε (c,t)) (Icc c (c+η)) v =
        partialV Q (partialV Q (ω ε)) (c,v) :=
    Pers259.secondWithin_verticalTrace hu (uniqueDiffOn_Icc (by linarith))
      (hlog ε he) right hv
  have lU := ωU.congr (Eventually.of_forall (fun k u hu => (hU _ (hmem k) u hu).symm))
  have lV := ωV.congr (Eventually.of_forall (fun k v hv => (hV _ (hmem k) v hv).symm))
  have hrect : uIcc c (c-η) ×ˢ uIcc c (c+η) = Q := by
    rw [uIcc_comm c (c-η)]
    simp [Q,bncQuadrant,uIcc_of_le (by linarith : c-η ≤ c),uIcc_of_le (by linarith : c ≤ c+η)]
  have hcs := fun k => hExp _ (hmem k)
  obtain ⟨_,lω₂⟩ := bnc0906_lapse_c2_convergence
    (by linarith : c ≠ c-η) (by linarith : c ≠ c+η)
    (by simpa only [hrect] using hcs)
    (by rw [hrect]; exact (hlog _ hε₀).of_le (by norm_num))
    (by rwa [hrect]) (by rwa [hrect]) (by rwa [hrect])
    (by simpa only [uIcc_comm c (c-η),uIcc_of_le (by linarith : c-η ≤ c)] using lU)
    (by simpa only [uIcc_of_le (by linarith : c ≤ c+η)] using lV)
  rw [hrect] at lω₂
  have hconv : Convex ℝ Q := (convex_Icc (c-η) c).prod (convex_Icc c (c+η))
  have hi : (interior Q).Nonempty := by
    rw [← hrect]
    exact rectangle_interior_nonempty (by linarith : c ≠ c-η) (by linarith : c ≠ c+η)
  have hcl : Q ⊆ closure (interior Q) := by
    rw [hconv.closure_interior_eq_closure_of_nonempty_interior hi]
    exact subset_closure
  exact ⟨bnc0906_radius_c3_from_constraints (bnc0904_closed_calculus c hη).2 hcl
    hcs (hExp _ hε₀) lω₂ lr lφ₂,lω₂,lφ₂⟩

end CriticalCollapse.BnChainD
