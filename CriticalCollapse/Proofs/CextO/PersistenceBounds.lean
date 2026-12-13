module

public import CriticalCollapse.Proofs.CextO.Geometry
public import CriticalCollapse.Proofs.CextO.WithinRestrict

@[expose] public section

namespace CriticalCollapse.CextO

open Set Filter Topology CentreExt DoubleNull ZClass

/-- Graph node GT-CT-CEXT-O/route-pers-extension ( closure step): every
interior point lies below the final incoming edge v=2R. -/
theorem snd_lt_of_mem_interior_triangle {R : ℝ} {p : ℝ × ℝ}
    (hp : p ∈ interior (domainOfDependence R)) : p.2 < 2 * R := by
  obtain ⟨δ, hδ, hb⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hp)
  have hq : (p.1, p.2 + δ / 2) ∈ Metric.ball p δ := by
    rw [Metric.mem_ball, Prod.dist_eq]
    simp only [Real.dist_eq, sub_self, abs_zero]
    rw [show p.2 + δ / 2 - p.2 = δ / 2 by ring, abs_of_pos (by positivity)]
    exact max_lt hδ (by linarith)
  have h := (hb hq).2.2
  dsimp at h
  linarith

/-- Graph node GT-CT-CEXT-O/route-pers-extension ( closure step): a fixed
Holder bound passes from a dense subset to a larger carrier by continuity. -/
theorem holder_bound_of_dense {A D : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ} {β C : ℝ}
    (hAD : A ⊆ D) (hdense : D ⊆ closure A) (hβ : 0 ≤ β)
    (hf : ContinuousOn f D)
    (hbound : ∀ x ∈ A, ∀ y ∈ A, |f x - f y| ≤ C * zDist x y ^ β) :
    ∀ x ∈ D, ∀ y ∈ D, |f x - f y| ≤ C * zDist x y ^ β := by
  have hleft : ContinuousOn (fun p : (ℝ × ℝ) × (ℝ × ℝ) => |f p.1 - f p.2|) (D ×ˢ D) :=
    ((hf.comp continuousOn_fst (fun p hp => hp.1)).sub
      (hf.comp continuousOn_snd (fun p hp => hp.2))).abs
  have hz : Continuous (fun p : (ℝ × ℝ) × (ℝ × ℝ) => zDist p.1 p.2) := by
    unfold zDist
    fun_prop
  have hright : Continuous (fun p : (ℝ × ℝ) × (ℝ × ℝ) => C * zDist p.1 p.2 ^ β) :=
    continuous_const.mul (hz.rpow_const (fun _ => Or.inr hβ))
  intro x hx y hy
  have hxy : (x, y) ∈ closure (A ×ˢ A) := by
    rw [closure_prod_eq]
    exact ⟨hdense hx, hdense hy⟩
  exact ContinuousWithinAt.closure_le hxy
    ((hleft (x, y) ⟨hx, hy⟩).mono (prod_mono hAD hAD))
    hright.continuousWithinAt (fun p hp => hbound p.1 hp.1 p.2 hp.2)

/-- Graph node GT-CT-CEXT-O/route-pers-extension ( closure step): a scalar
partial's uniform Holder bounds on all truncated triangles extend to the final
incoming edge, using its known continuity within the punctured development. -/
theorem uniformContinuousOn_of_truncated_holder {R β C : ℝ} {f : ℝ × ℝ → ℝ}
    {fτ : ℝ → ℝ × ℝ → ℝ} (hR : 0 < R) (hβ : 0 < β) (hC : 0 ≤ C)
    (hf : ContinuousOn f (rhoTDomain (puncturedTriangle R)))
    (he : ∀ τ ∈ Ioo 0 (2 * R),
      EqOn (fτ τ) f (rhoTDomain (centreTriangle 0 τ)))
    (hsemi : ∀ τ ∈ Ioo 0 (2 * R),
      holderSemi β (rhoTDomain (centreTriangle 0 τ)) (fτ τ) ≤ ENNReal.ofReal C) :
    UniformContinuousOn f (rhoTDomain (puncturedTriangle R)) := by
  let A := rhoTDomain (interior (domainOfDependence R))
  let D := rhoTDomain (puncturedTriangle R)
  have hAD : A ⊆ D := by
    intro p hp
    refine ⟨interior_subset hp, ?_⟩
    intro he
    exact top_not_mem_interior R (he ▸ hp)
  have hclA : rhoTDomain (domainOfDependence R) = closure A := by
    have h := rhoTInvEquiv.toHomeomorph.preimage_closure (interior (domainOfDependence R))
    rw [closure_interior_triangle hR] at h
    simpa only [ContinuousLinearEquiv.coe_toHomeomorph, coe_rhoTInvEquiv, A, rhoTDomain] using h
  have hdense : D ⊆ closure A := by
    intro p hp
    rw [← hclA]
    exact hp.1
  have hb : ∀ x ∈ A, ∀ y ∈ A, |f x - f y| ≤ C * zDist x y ^ β := by
    intro x hx y hy
    have hxT : rhoTInv x ∈ domainOfDependence R := interior_subset hx
    have hyT : rhoTInv y ∈ domainOfDependence R := interior_subset hy
    have hxlt := snd_lt_of_mem_interior_triangle hx
    have hylt := snd_lt_of_mem_interior_triangle hy
    have hmax : max 0 (max (rhoTInv x).2 (rhoTInv y).2) < 2 * R :=
      max_lt (by linarith) (max_lt hxlt hylt)
    obtain ⟨τ, hτlo, hτhi⟩ := exists_between hmax
    have hτ : τ ∈ Ioo 0 (2 * R) := ⟨lt_of_le_of_lt (le_max_left _ _) hτlo, hτhi⟩
    have hxQ : x ∈ rhoTDomain (centreTriangle 0 τ) :=
      ⟨hxT.1, hxT.2.1, le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hτlo.le⟩
    have hyQ : y ∈ rhoTDomain (centreTriangle 0 τ) :=
      ⟨hyT.1, hyT.2.1, le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hτlo.le⟩
    have hfin := ((hsemi τ hτ).trans_lt ENNReal.ofReal_lt_top).ne
    have hreal : (holderSemi β (rhoTDomain (centreTriangle 0 τ)) (fτ τ)).toReal ≤ C := by
      simpa only [ENNReal.toReal_ofReal hC] using
        ENNReal.toReal_mono ENNReal.ofReal_ne_top (hsemi τ hτ)
    rw [← he τ hτ hxQ, ← he τ hτ hyQ]
    exact (abs_sub_le_holderSemi hfin hxQ hyQ).trans
      (mul_le_mul_of_nonneg_right hreal (Real.rpow_nonneg (zDist_nonneg x y) β))
  have hbD := holder_bound_of_dense hAD hdense hβ.le hf hb
  have hfin : holderSemi β D f < ⊤ :=
    (holderSemi_le_ofReal (fun x hx y hy _ => hbD x hx y hy)).trans_lt ENNReal.ofReal_lt_top
  exact uniformContinuousOn_of_holderSemi hβ hfin

/-- Graph node GT-CT-CEXT-O/route-pers-extension ( closure step): the top
second partials are continuous within a C2 carrier, including its boundary. -/
theorem continuousOn_secondPartials {D : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ}
    (hD : UniqueDiffOn ℝ D) (hf : ContDiffOn ℝ 2 f D) (i : Fin 3) :
    ContinuousOn (secondPartials D f i) D := by
  fin_cases i
  · exact (contDiffOn_partialU (n := 0) (contDiffOn_partialU (n := 1) hf hD) hD).continuousOn
  · exact (contDiffOn_partialU (n := 0) (contDiffOn_partialV (n := 1) hf hD) hD).continuousOn
  · exact (contDiffOn_partialV (n := 0) (contDiffOn_partialV (n := 1) hf hD) hD).continuousOn

/-- Graph node GT-CT-CEXT-O/route-pers-extension ( closure step): the top
third radius partials are continuous within a C3 carrier. -/
theorem continuousOn_thirdPartials {D : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ}
    (hD : UniqueDiffOn ℝ D) (hf : ContDiffOn ℝ 3 f D) (i : Fin 4) :
    ContinuousOn (thirdPartials D f i) D := by
  fin_cases i
  · exact continuousOn_secondPartials hD (contDiffOn_partialU (n := 2) hf hD) 0
  · exact continuousOn_secondPartials hD (contDiffOn_partialV (n := 2) hf hD) 0
  · exact continuousOn_secondPartials hD (contDiffOn_partialV (n := 2) hf hD) 1
  · exact continuousOn_secondPartials hD (contDiffOn_partialV (n := 2) hf hD) 2

/-- The uniform topTwo clause (i) of CTX-PERS, GT-CT-X L675-L677,L795-L796,
instantiated at a=2R. C_P is chosen after the fixed data and K; it is uniform in tau.
Fields here are in model (u,v) coordinates and are pulled back for the tracked norm. -/
def PersistenceTopTwoBound (α R : ℝ) (ω r φ : ℝ × ℝ → ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ τ ∈ Ioo 0 (2 * R),
    topTwo α (rhoTDomain (centreTriangle 0 τ)) (pullbackRhoT ω)
      (pullbackRhoT r) (pullbackRhoT φ) ≤ ENNReal.ofReal C

/-- Graph node GT-CT-CEXT-O/route-pers-extension ( closure step): the exact
uniform truncated-triangle bounds of CTX-PERS(i) give uniform continuity of all
source top components on the whole punctured triangle, including the final edge. -/
theorem persistence_uniformContinuous_components {R α : ℝ} {ω r φ : ℝ × ℝ → ℝ}
    (hR : 0 < R) (hα : 1 / 2 < α) (hD : UniqueDiffOn ℝ (puncturedTriangle R))
    (hω : ContDiffOn ℝ 2 ω (puncturedTriangle R))
    (hr : ContDiffOn ℝ 3 r (puncturedTriangle R))
    (hφ : ContDiffOn ℝ 2 φ (puncturedTriangle R))
    (hP : PersistenceTopTwoBound α R ω r φ) :
    (∀ i : Fin 3, UniformContinuousOn
      (secondPartials (rhoTDomain (puncturedTriangle R)) (pullbackRhoT φ) i)
      (rhoTDomain (puncturedTriangle R))) ∧
    (∀ i : Fin 3, UniformContinuousOn
      (secondPartials (rhoTDomain (puncturedTriangle R)) (pullbackRhoT ω) i)
      (rhoTDomain (puncturedTriangle R))) ∧
    (∀ i : Fin 4, UniformContinuousOn
      (thirdPartials (rhoTDomain (puncturedTriangle R)) (pullbackRhoT r) i)
      (rhoTDomain (puncturedTriangle R))) := by
  obtain ⟨C, hC, hP⟩ := hP
  have hDc := uniqueDiffOn_rhoTDomain hD
  have hωc := contDiffOn_pullbackRhoT hω
  have hrc := contDiffOn_pullbackRhoT hr
  have hφc := contDiffOn_pullbackRhoT hφ
  have hβ : 0 < α - 1 / 2 := by linarith
  have hQ (τ : ℝ) (hτ : τ ∈ Ioo 0 (2 * R)) :
      rhoTDomain (centreTriangle 0 τ) ⊆ rhoTDomain (puncturedTriangle R) := by
    intro p hp
    refine ⟨⟨hp.1, hp.2.1, hp.2.2.trans hτ.2.le⟩, ?_⟩
    intro he
    have he' := congrArg Prod.snd he
    dsimp [topVertex] at he'
    have hV : (rhoTInv p).2 ≤ τ := hp.2.2
    linarith [hτ.2]
  have hQU (τ : ℝ) (hτ : τ ∈ Ioo 0 (2 * R)) :=
    uniqueDiffOn_rhoTDomain (uniqueDiffOn_centreTriangle hτ.1)
  refine ⟨fun i => ?_, fun i => ?_, fun i => ?_⟩
  · apply uniformContinuousOn_of_truncated_holder hR hβ hC (continuousOn_secondPartials hDc hφc i)
    · intro τ hτ
      exact secondPartials_subset (hQ τ hτ) (hQU τ hτ) hDc hφc i
    · intro τ hτ
      exact ((topTwo_holder_components_le (α := α)).1 i).trans (hP τ hτ)
  · apply uniformContinuousOn_of_truncated_holder hR hβ hC (continuousOn_secondPartials hDc hωc i)
    · intro τ hτ
      exact secondPartials_subset (hQ τ hτ) (hQU τ hτ) hDc hωc i
    · intro τ hτ
      exact ((topTwo_holder_components_le (α := α)).2.1 i).trans (hP τ hτ)
  · apply uniformContinuousOn_of_truncated_holder hR hβ hC (continuousOn_thirdPartials hDc hrc i)
    · intro τ hτ
      exact thirdPartials_subset (hQ τ hτ) (hQU τ hτ) hDc hrc i
    · intro τ hτ
      exact ((topTwo_holder_components_le (α := α)).2.2 i).trans (hP τ hτ)

end CriticalCollapse.CextO
