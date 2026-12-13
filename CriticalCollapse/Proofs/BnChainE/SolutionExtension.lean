module

public import CriticalCollapse.Proofs.BnChainE.MixedExtension
public import CriticalCollapse.Proofs.Elem.BN01

@[expose] public section

set_option autoImplicit false

namespace CriticalCollapse.BnChainE

open Set Geom LocRi191 Gcc258 Bnc181

/-- Graph node BND-EXT, top derivative trace
. The tangential derivative of the
actual top radius equals its frozen within-domain outgoing partial. -/
theorem bndExt_top_derivative
    {Λ a c X : ℝ} {Ω r φ : ℝ × ℝ → ℝ}
    (hac : a < c) (hcX : c < X)
    (hs : IsDoubleNullSolution 3 Λ (kM a c X) Ω r φ)
    {v : ℝ} (hv : v ∈ Icc c X) :
    derivWithin (fun w => r (c,w)) (Icc c X) v = partialV (kM a c X) r (c,v) := by
  have hm : MapsTo (fun w : ℝ => (c,w)) (Icc c X) (kM a c X) :=
    fun _ hw => ⟨hac.le,le_rfl,hw.1,hw.2⟩
  have hd := (hs.2.2.2.1.differentiableOn (by norm_num) _ (hm hv)).hasFDerivWithinAt
  have hline : HasDerivWithinAt (fun w : ℝ => (c,w)) (0,1) (Icc c X) v :=
    (hasDerivWithinAt_const v _ c).prodMk (hasDerivWithinAt_id v _)
  exact (hd.comp_hasDerivWithinAt v hline hm).derivWithin (uniqueDiffOn_Icc hcX v hv)

/-- Graph node BND-EXT, source-data construction and continuation
. The old C3 solution supplies its own
corner solution on a smaller mixed polygon. All DM cone regularity,
Raychaudhuri data, corner agreement and positivity are derived.
The only centre extension input is the source smooth datum on the
longer negative interval. No independent corner/DM/continuation
hypothesis remains. -/
theorem bndExt_from_solution
    {Λ a c X : ℝ} {datum : ℝ → ℝ} {Ω r φ : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (hac : a < c) (hcX : c < X)
    (ha : ContDiffOn ℝ 4 datum (Icc (a-1) c))
    (hs : IsDoubleNullSolution 3 Λ (kM a c X) Ω r φ)
    (hcentre : ∀ p ∈ kM a c X ∩ centerLine,
      r p=0 ∧ partialV (kM a c X) r p=1/2 ∧ Ω p=1 ∧ φ p=datum p.1)
    (hξ : ∀ p ∈ kM a c X, 0 < partialV (kM a c X) r p) :
    ∃ σ > 0, σ < 1 ∧ ∃ Ωe re φe : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 3 Λ (bnc04Domain (a-σ) c X) Ωe re φe ∧
      (EqOn Ωe Ω (bnc04Domain a c X) ∧
        EqOn re r (bnc04Domain a c X) ∧ EqOn φe φ (bnc04Domain a c X)) ∧
      (∀ p ∈ bnc04Domain (a-σ) c X ∩ centerLine,
        re p=0 ∧ partialV (bnc04Domain (a-σ) c X) re p=1/2 ∧ Ωe p=1 ∧ φe p=datum p.1) ∧
      (∀ p ∈ bnc04Domain (a-σ) c X, p ∉ centerLine → 0 < re p) ∧
      (∀ v ∈ Icc c X, Ωe (c,v)=Ω (c,v) ∧ re (c,v)=r (c,v) ∧ φe (c,v)=φ (c,v)) := by
  let K := kM a c X
  let XL := fun v => (r (c,v),Real.log (Ω (c,v)),φ (c,v))
  have hm : MapsTo (fun v : ℝ => (c,v)) (Icc c X) K :=
    fun _ hv => ⟨hac.le,le_rfl,hv.1,hv.2⟩
  have hr : ContDiffOn ℝ 4 (fun v => r (c,v)) (Icc c X) :=
    hs.2.2.2.1.comp (contDiffOn_const.prodMk contDiffOn_id) hm
  have hd : ContinuousOn (derivWithin (fun v => r (c,v)) (Icc c X)) (Icc c X) :=
    hr.continuousOn_derivWithin (uniqueDiffOn_Icc hcX) (by norm_num)
  obtain ⟨v₀,hv₀,hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hcX.le) hd
  let c₁ := derivWithin (fun v => r (c,v)) (Icc c X) v₀
  have hc₁ : 0 < c₁ := by
    dsimp [c₁]
    rw [bndExt_top_derivative hac hcX hs hv₀]
    exact hξ _ (hm hv₀)
  have hsl : ∀ v ∈ Icc c X, c₁ ≤ derivWithin (fun w => r (c,w)) (Icc c X) v := hmin
  have hb := Tr215.bndPosp hΛ hac hcX hc₁ hs
    (fun p hp he => hcentre p ⟨hp,he⟩) hsl
  have hpos : ∀ p ∈ K, p ∉ centerLine → 0 < r p := by
    intro p hp hoff
    have hgap : 0 < p.2-p.1 := sub_pos.mpr (lt_of_le_of_ne hp.2.2.1 hoff)
    exact (mul_pos (lt_min (by norm_num) hc₁) hgap).trans_le (hb p hp).1
  let η := min ((c-a)/2) ((X-c)/2)
  have hη : 0 < η := lt_min (by linarith) (by linarith)
  have hηa : η ≤ (c-a)/2 := min_le_left _ _
  have hηX : η ≤ (X-c)/2 := min_le_right _ _
  have hKK : kM (c-η) c (c+η) ⊆ K := by
    intro p hp
    exact ⟨by linarith [hp.1],hp.2.1,hp.2.2.1,by linarith [hp.2.2.2]⟩
  have hcorner := Model2.isDoubleNullSolution_mono hs hKK
    (gtContU_uniqueDiff_kM (by linarith : c-η<c) (by linarith : c<c+η))
  have hcornerC : ∀ t ∈ Icc (c-η) c, r (t,t)=0 ∧
      partialV (kM (c-η) c (c+η)) r (t,t)=1/2 ∧ Ω (t,t)=1 ∧ φ (t,t)=datum t := by
    intro t ht
    have hp : (t,t) ∈ kM (c-η) c (c+η) := ⟨ht.1,ht.2,le_rfl,by linarith [ht.2]⟩
    obtain ⟨hz,hv,hΩ,hφ⟩ := hcentre (t,t) ⟨hKK hp,rfl⟩
    refine ⟨hz,?_,hΩ,hφ⟩
    rw [Model2.partialV_subset hKK hcorner.2.1 hp
      (hs.2.2.2.1.differentiableOn (by norm_num) _ (hKK hp))]
    exact hv
  let Q := uIcc c a ×ˢ uIcc c X
  have hQ : Q ⊆ K := by
    intro p hp
    dsimp [Q] at hp
    rw [uIcc_of_ge hac.le,uIcc_of_le hcX.le] at hp
    exact ⟨hp.1.1,hp.1.2,hp.1.2.trans hp.2.1,hp.2.2⟩
  have huQ : UniqueDiffOn ℝ Q := by
    dsimp [Q]
    rw [uIcc_of_ge hac.le,uIcc_of_le hcX.le]
    exact (uniqueDiffOn_Icc hac).prod (uniqueDiffOn_Icc hcX)
  have hsQ := Model2.isDoubleNullSolution_mono hs hQ huQ
  obtain ⟨_,hXL,_,_,_,hRay⟩ := gt23_rectangle_edgeData hac.ne' hcX.ne hsQ
  rw [uIcc_of_le hcX.le] at hXL hRay
  have hdata : MixedData 3 Λ (a-1) c X η datum XL Ω r φ := {
    order := by norm_num
    u_lt := by linarith
    eta_pos := hη
    eta_left := by linarith
    eta_right := by linarith
    centre_regular := ha
    cone_regular := hXL
    cone_radius_regular := hr
    cone_ray := hRay
    cone_vertex := by
      have hp : (c,c) ∈ K := ⟨hac.le,le_rfl,le_rfl,hcX.le⟩
      obtain ⟨hz,hv,hΩ,_⟩ := hcentre (c,c) ⟨hp,rfl⟩
      exact ⟨hz,(bndExt_top_derivative hac hcX hs ⟨le_rfl,hcX.le⟩).trans hv,
        by dsimp [XL]; rw [hΩ,Real.log_one]⟩
    cone_positive := fun v hv => hpos (c,v) (hm ⟨hv.1.le,hv.2⟩) hv.1.ne
    corner_solution := hcorner
    corner_positive := fun p hp => hpos p (hKK hp)
    corner_centre := hcornerC
    corner_cone := fun _ _ => rfl }
  apply bndExt_of_mixed_data hΛ hac hcX hc₁ hdata hs hcentre _ hsl
  intro v hv
  exact ⟨(Real.exp_log (hs.2.2.2.2.2.1 _ (hm hv))).symm,rfl,rfl⟩

/-- Graph node BND-EXT, actual epsilon-family export
. The complete BN-05 conclusion is
retained as the named open predecessor. Its single-solution,
centre and outgoing-positivity clauses construct the longer mixed
problem; the actual logarithmic centre datum is smooth on the
longer negative interval. The sole remaining predecessor
instantiation is BN-05. No corner, maximal-development, or
continuation conclusion is an additional hypothesis. -/
theorem bndExt_of_bn05
    {q Λ uIn εStar κ₁ : ℝ}
    {X : ℝ → ℝ} {Dv cone initialXi initialV : ℝ → Set (ℝ × ℝ)}
    {Ω r φ Ωv rv φv Ωd rd φd : ℝ → ℝ × ℝ → ℝ}
    (hΛ : Λ < 0)
    (hBn05 : ∃ c₀ > 0, ∀ ε ∈ Ioo (0 : ℝ) εStar,
      IsDoubleNullSolution 3 Λ (bnc04Domain uIn (Elem.uEps ε) (X ε)) (Ω ε) (r ε) (φ ε) ∧
      IsDoubleNullSolution 3 Λ (Dv ε) (Ωv ε) (rv ε) (φv ε) ∧
      (∀ p ∈ cone ε, Ω ε p=Ωd ε p ∧ r ε p=rd ε p ∧ φ ε p=φd ε p) ∧
      (∀ p ∈ bnc04Domain uIn (Elem.uEps ε) (X ε) ∩ centerLine,
        r ε p=0 ∧ Ω ε p=1 ∧
        partialV (bnc04Domain uIn (Elem.uEps ε) (X ε)) (r ε) p=1/2 ∧
        hawkingMass Λ (bnc04Domain uIn (Elem.uEps ε) (X ε)) (Ω ε) (r ε) p=0 ∧
        φ ε p=(1-ε)*(-q*Real.log (-p.1))) ∧
      (∀ p ∈ bnc04Domain uIn (Elem.uEps ε) (X ε),
        0 < partialV (bnc04Domain uIn (Elem.uEps ε) (X ε)) (r ε) p) ∧
      (∀ p ∈ bnc04Domain uIn (Elem.uEps ε) (X ε), p ∉ centerLine → 0 < r ε p) ∧
      (∀ p ∈ initialXi ε, c₀ ≤ partialV (bnc04Domain uIn (Elem.uEps ε) (X ε)) (r ε) p) ∧
      (∀ p ∈ initialV ε, c₀*κ₁ ≤ partialV (Dv ε) (rv ε) p)) :
    ∀ ε ∈ Ioo (0 : ℝ) εStar,
      uIn < Elem.uEps ε → Elem.uEps ε < X ε →
      ∃ σ > 0, σ < 1 ∧ ∃ Ωe re φe : ℝ × ℝ → ℝ,
        IsDoubleNullSolution 3 Λ (bnc04Domain (uIn-σ) (Elem.uEps ε) (X ε)) Ωe re φe ∧
        (EqOn Ωe (Ω ε) (bnc04Domain uIn (Elem.uEps ε) (X ε)) ∧
          EqOn re (r ε) (bnc04Domain uIn (Elem.uEps ε) (X ε)) ∧
          EqOn φe (φ ε) (bnc04Domain uIn (Elem.uEps ε) (X ε))) ∧
        (∀ p ∈ bnc04Domain (uIn-σ) (Elem.uEps ε) (X ε) ∩ centerLine,
          re p=0 ∧ partialV (bnc04Domain (uIn-σ) (Elem.uEps ε) (X ε)) re p=1/2 ∧
          Ωe p=1 ∧ φe p=(1-ε)*(-q*Real.log (-p.1))) ∧
        (∀ p ∈ bnc04Domain (uIn-σ) (Elem.uEps ε) (X ε), p ∉ centerLine → 0 < re p) ∧
        (∀ v ∈ Icc (Elem.uEps ε) (X ε),
          Ωe (Elem.uEps ε,v)=Ω ε (Elem.uEps ε,v) ∧
          re (Elem.uEps ε,v)=r ε (Elem.uEps ε,v) ∧
          φe (Elem.uEps ε,v)=φ ε (Elem.uEps ε,v)) := by
  obtain ⟨_,_,hB⟩ := hBn05
  intro ε hε hac hcX
  obtain ⟨hs,_,_,hc,hξ,_,_,_⟩ := hB ε hε
  have hneg := Elem.uEps_neg hε.1
  apply bndExt_from_solution (datum := fun u => (1-ε)*(-q*Real.log (-u))) hΛ hac hcX _ hs _ hξ
  · have hlog : ContDiffOn ℝ 4 (fun u : ℝ => Real.log (-u))
        (Icc (uIn-1) (Elem.uEps ε)) :=
      contDiffOn_id.neg.log (fun u hu => ne_of_gt (by linarith [hu.2] : 0 < -u))
    exact contDiffOn_const.mul (contDiffOn_const.mul hlog)
  · intro p hp
    obtain ⟨hr,hΩ,hv,_,hφ⟩ := hc p hp
    exact ⟨hr,hv,hΩ,hφ⟩

end CriticalCollapse.BnChainE
