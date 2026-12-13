module

public import CriticalCollapse.Proofs.BnChainD.OutgoingEdgeJets

@[expose] public section
set_option autoImplicit false

namespace CriticalCollapse.BnChainD

open Set Filter Topology Bnc04b Bnc04d GGGou2 GtCt14

/-- Graph node BNC09-06. The second-order
edge limits themselves suffice for the quadrant upgrade. The scalar
resolvent, lapse wave equation and radius constraints extend the
corresponding jet convergence to the same closed quadrant. -/
theorem bnc0906_quadrant_upgrade_from_second_edge_limits
    {ι : Type*} {i₀ : ι} {i : ℕ → ι} {c η m B Λ : ℝ}
    {Ω r φ : ι → ℝ × ℝ → ℝ} (hη : 0 < η)
    (hm : (1:ℝ)/4 ≤ m) (hsmall : Ready141.gtCtAxc2bFlatFactor*(B/m)^3 ≤ 1/2)
    (hs : ∀ j, IsDoubleNullSolution 2 Λ (bncQuadrant c η) (Ω j) (r j) (φ j))
    (hg : ∀ j, CornerGeometry c η (r j) m B) :
    let Q := bncQuadrant c η
    let ω := fun j p => Real.log (Ω j p)
    UniformJetLimit 2 Q (fun k => r (i k)) (r i₀) →
    UniformJetLimit 1 Q (fun k => ω (i k)) (ω i₀) →
    UniformJetLimit 1 Q (fun k => φ (i k)) (φ i₀) →
    (∀ w : List Bool, w.length ≤ 2 → TendstoUniformlyOn
      (fun k => wordPartial Q w (φ (i k))) (wordPartial Q w (φ i₀))
      atTop {p ∈ Q | p.2 = c}) →
    (∀ w : List Bool, w.length ≤ 2 → TendstoUniformlyOn
      (fun k => wordPartial Q w (ω (i k))) (wordPartial Q w (ω i₀))
      atTop {p ∈ Q | p.2 = c}) →
    TendstoUniformlyOn (fun k => partialV Q (partialV Q (φ (i k))))
      (partialV Q (partialV Q (φ i₀))) atTop {p ∈ Q | p.1 = c} →
    TendstoUniformlyOn (fun k => partialV Q (partialV Q (ω (i k))))
      (partialV Q (partialV Q (ω i₀))) atTop {p ∈ Q | p.1 = c} →
    UniformJetLimit 3 Q (fun k => r (i k)) (r i₀) ∧
    UniformJetLimit 2 Q (fun k => ω (i k)) (ω i₀) ∧
    UniformJetLimit 2 Q (fun k => φ (i k)) (φ i₀) := by
  intro Q ω lr lω lφ hφin hωin hφout hωout
  have hu := (bnc0904_closed_calculus c hη).1
  have left (u : ℝ) (hu : u ∈ Icc (c-η) c) : (u,c) ∈ Q :=
    ⟨hu,le_rfl,by linarith⟩
  have right (v : ℝ) (hv : v ∈ Icc c (c+η)) : (c,v) ∈ Q :=
    ⟨⟨by linarith,le_rfl⟩,hv⟩
  have hΩpos (ε : ι) (p : ℝ × ℝ) (hp : p ∈ Q) : 0 < Ω ε p :=
    (hs ε).2.2.2.2.2.1 p hp
  have hlog (ε : ι) : ContDiffOn ℝ 2 (ω ε) Q :=
    (hs ε).2.2.1.log (fun p hp => (hΩpos ε p hp).ne')
  have hExp (ε : ι) :
      IsDoubleNullSolution 2 Λ Q (fun p => Real.exp (ω ε p)) (r ε) (φ ε) :=
    GarfProv.solution_congr (fun p hp => Real.exp_log (hΩpos ε p hp))
      (fun _ _ => rfl) (fun _ _ => rfl) (hs ε)
  have φU := ((hφin [true,true] (by decide)).comp (fun p : ℝ × ℝ => (p.1,c))).mono
    (s' := Q) (fun p hp => ⟨left p.1 hp.1,rfl⟩)
  have φM := ((hφin [true,false] (by decide)).comp (fun p : ℝ × ℝ => (p.1,c))).mono
    (s' := Q) (fun p hp => ⟨left p.1 hp.1,rfl⟩)
  obtain ⟨_,lφ₂⟩ := bnc0906_quadrant_scalar_upgrade hη hm (hg i₀)
    (fun k => hg (i k)) hsmall (fun k => hs (i k))
    ((hs i₀).2.2.2.2.1.of_le (by norm_num)) lr lφ
    (by simpa only [Function.comp_def,wordPartial] using φM)
    (by simpa only [Function.comp_def,wordPartial] using
      ((hφout.comp (fun p : ℝ × ℝ => (c,p.2))).mono
        (s' := Q) (fun p hp => ⟨right p.2 hp.2,rfl⟩)))
    (by simpa only [Function.comp_def,wordPartial] using φU)
  have ωU := ((hωin [true,true] (by decide)).comp (fun u : ℝ => (u,c))).mono
    (s' := Icc (c-η) c) (fun u hu => ⟨left u hu,rfl⟩)
  have ωV := (hωout.comp (fun v : ℝ => (c,v))).mono (s' := Icc c (c+η))
    (fun v hv => ⟨right v hv,rfl⟩)
  have hU (ε : ι) (u : ℝ) (hu' : u ∈ Icc (c-η) c) :
      iteratedDerivWithin 2 (fun t => ω ε (t,c)) (Icc (c-η) c) u =
        partialU Q (partialU Q (ω ε)) (u,c) :=
    CextO2.secondWithin_horizontalTrace hu (uniqueDiffOn_Icc (by linarith))
      (hlog ε) left hu'
  have hV (ε : ι) (v : ℝ) (hv : v ∈ Icc c (c+η)) :
      iteratedDerivWithin 2 (fun t => ω ε (c,t)) (Icc c (c+η)) v =
        partialV Q (partialV Q (ω ε)) (c,v) :=
    Pers259.secondWithin_verticalTrace hu (uniqueDiffOn_Icc (by linarith))
      (hlog ε) right hv
  have lU := ωU.congr (Eventually.of_forall (fun k u hu => (hU (i k) u hu).symm))
  have lV := ωV.congr (Eventually.of_forall (fun k v hv => (hV (i k) v hv).symm))
  have hrect : uIcc c (c-η) ×ˢ uIcc c (c+η) = Q := by
    rw [uIcc_comm c (c-η)]
    simp [Q,bncQuadrant,uIcc_of_le (by linarith : c-η ≤ c),uIcc_of_le (by linarith : c ≤ c+η)]
  have hcs := fun k => hExp (i k)
  obtain ⟨_,lω₂⟩ := bnc0906_lapse_c2_convergence
    (by linarith : c ≠ c-η) (by linarith : c ≠ c+η)
    (by simpa only [hrect] using hcs)
    (by rw [hrect]; exact (hlog i₀).of_le (by norm_num))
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
    hcs (hExp i₀) lω₂ lr lφ₂,lω₂,lφ₂⟩


end CriticalCollapse.BnChainD
