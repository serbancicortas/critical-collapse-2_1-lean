module

public import CriticalCollapse.Proofs.BnChainE.BulkActualStability
public import CriticalCollapse.Proofs.Model2.Restrict

@[expose] public section

set_option autoImplicit false

namespace CriticalCollapse.BnChainE

open Set

/-- Graph node BND-BULK, source bulk polygon geometry
. Its closed edges have unique
within derivatives, and every boundary point is accumulated
by interior points. Compactness also supplies the source maxima. -/
theorem bndBulk_domain_calculus {a b H δ : ℝ}
    (hab : a < b) (hH : b+δ/2 < H) :
    IsCompact (bndBulkDomain a b H δ) ∧ Convex ℝ (bndBulkDomain a b H δ) ∧
      (interior (bndBulkDomain a b H δ)).Nonempty ∧
      UniqueDiffOn ℝ (bndBulkDomain a b H δ) ∧
      bndBulkDomain a b H δ ⊆ closure (interior (bndBulkDomain a b H δ)) := by
  let D := bndBulkDomain a b H δ
  have heq : D = (Icc a b ×ˢ Icc (a+δ/2) H) ∩ {p : ℝ × ℝ | δ/2 ≤ p.2-p.1} := by
    ext p
    constructor
    · intro hp
      refine ⟨⟨⟨hp.1,hp.2.1⟩,⟨by linarith [hp.1,hp.2.2.1],hp.2.2.2⟩⟩,?_⟩
      change δ/2 ≤ p.2-p.1
      linarith [hp.2.2.1]
    · rintro ⟨⟨hu,hv⟩,hd⟩
      change δ/2 ≤ p.2-p.1 at hd
      exact ⟨hu.1,hu.2,by linarith,hv.2⟩
  have hc : IsCompact D := by
    rw [heq]
    exact (isCompact_Icc.prod isCompact_Icc).inter_right
      (isClosed_le continuous_const (continuous_snd.sub continuous_fst))
  have hconv : Convex ℝ D := by
    rw [heq]
    exact ((convex_Icc _ _).prod (convex_Icc _ _)).inter
      (convex_halfSpace_ge ((LinearMap.snd ℝ ℝ ℝ)-(LinearMap.fst ℝ ℝ ℝ)).isLinear (δ/2))
  let O := {p : ℝ × ℝ | a < p.1 ∧ p.1 < b ∧ p.1+δ/2 < p.2 ∧ p.2 < H}
  have ho : IsOpen O :=
    (isOpen_lt continuous_const continuous_fst).inter
      ((isOpen_lt continuous_fst continuous_const).inter
        ((isOpen_lt (continuous_fst.add_const _) continuous_snd).inter
          (isOpen_lt continuous_snd continuous_const)))
  have hOD : O ⊆ D := fun p hp => ⟨hp.1.le,hp.2.1.le,hp.2.2.1.le,hp.2.2.2.le⟩
  let p : ℝ × ℝ := ((a+b)/2,(b+δ/2+H)/2)
  have hp : p ∈ O := by
    dsimp [p,O]
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  have hi : (interior D).Nonempty := ⟨p,mem_interior_iff_mem_nhds.mpr
    (Filter.mem_of_superset (ho.mem_nhds hp) hOD)⟩
  refine ⟨hc,hconv,hi,uniqueDiffOn_convex hconv hi,?_⟩
  rw [hconv.closure_interior_eq_closure_of_nonempty_interior hi]
  exact subset_closure

/-- Graph node BND-BULK, restriction of actual vector
partials to a moving polygon.
All derivatives, including closed-edge derivatives, agree. -/
theorem bndBulk_partial_restrict
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {D Q : Set (ℝ × ℝ)} {f : ℝ × ℝ → E}
    (hQD : Q ⊆ D) (hQ : UniqueDiffOn ℝ Q) (hf : DifferentiableOn ℝ f D)
    {p : ℝ × ℝ} (hp : p ∈ Q) (v : ℝ × ℝ) :
    bndPartial Q v f p = bndPartial D v f p := by
  exact congrArg (fun A : (ℝ × ℝ) →L[ℝ] E => A v)
    (fderivWithin_subset hQD (hQ p hp) (hf p (hQD hp)))

/-- Graph node BND-BULK, the complete actual W jet on a
moving subpolygon. This supplies
the reference norm bound on every P_k from the one bound on P_*. -/
theorem bndBulk_jet_restrict {D Q : Set (ℝ × ℝ)} {X : ℝ × ℝ → ℝ × ℝ × ℝ}
    (hQD : Q ⊆ D) (hD : UniqueDiffOn ℝ D) (hQ : UniqueDiffOn ℝ Q)
    (hX : ContDiffOn ℝ 2 X D) {p : ℝ × ℝ} (hp : p ∈ Q) :
    bndJet Q X p = bndJet D X p := by
  have hfirst (v : ℝ × ℝ) : EqOn (bndPartial Q v X) (bndPartial D v X) Q :=
    fun p hp => bndBulk_partial_restrict hQD hQ (hX.differentiableOn two_ne_zero) hp v
  have hsecond (v : ℝ × ℝ) : bndPartial Q v (bndPartial Q v X) p =
      bndPartial D v (bndPartial D v X) p := by
    change fderivWithin ℝ (bndPartial Q v X) Q p v = _
    rw [fderivWithin_congr (hfirst v) (hfirst v hp)]
    exact bndBulk_partial_restrict hQD hQ
      ((bndBulk_partial_regular v hD hX).differentiableOn one_ne_zero) hp v
  simp only [bndJet,hfirst (1,0) hp,hfirst (0,1) hp,hsecond (1,0),hsecond (0,1)]

/-- Graph node BND-BULK, construction of the single reference
constants. Compactness and the
positive reference radius give r0>0 and a finite jet bound.
No competing-solution bound or uniform family estimate is used. -/
theorem bndBulk_reference_bounds {Λ : ℝ} {D P : Set (ℝ × ℝ)}
    {Ω r φ : ℝ × ℝ → ℝ} (hs : IsDoubleNullSolution 3 Λ D Ω r φ)
    (hP : IsCompact P) (hne : P.Nonempty) (hPD : P ⊆ D)
    (hr : ∀ p ∈ P, 0 < r p) :
    ∃ r₀ > 0, ∃ R₀ > 0, ∀ p ∈ P,
      r₀ ≤ r p ∧ ‖bndJet D (bndField Ω r φ) p‖ ≤ R₀ := by
  have hD := hs.2.1
  have hX : ContDiffOn ℝ 3 (bndField Ω r φ) D :=
    (hs.2.2.2.1.of_le (by norm_num)).prodMk
      ((hs.2.2.1.log (fun p hp => (hs.2.2.2.2.2.1 p hp).ne')).prodMk hs.2.2.2.2.1)
  have hu : ContDiffOn ℝ 2 (bndPartial D (1,0) (bndField Ω r φ)) D :=
    bndBulk_partial_regular (1,0) hD hX
  have hv : ContDiffOn ℝ 2 (bndPartial D (0,1) (bndField Ω r φ)) D :=
    bndBulk_partial_regular (0,1) hD hX
  have hW : ContDiffOn ℝ 1 (bndJet D (bndField Ω r φ)) D :=
    (hX.of_le (by norm_num)).prodMk ((hu.of_le (by norm_num)).prodMk
      ((hv.of_le (by norm_num)).prodMk ((bndBulk_partial_regular (1,0) hD hu).prodMk
        (bndBulk_partial_regular (0,1) hD hv))))
  obtain ⟨p₀,hp₀,hmin⟩ := hP.exists_isMinOn hne (hs.2.2.2.1.continuousOn.mono hPD)
  obtain ⟨B,hB⟩ := hP.exists_bound_of_continuousOn (hW.continuousOn.mono hPD)
  exact ⟨r p₀,hr p₀ hp₀,max 1 B,zero_lt_one.trans_le (le_max_left _ _),
    fun p hp => ⟨hmin hp,(hB p hp).trans (le_max_right _ _)⟩⟩

end CriticalCollapse.BnChainE
