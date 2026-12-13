module

public import CriticalCollapse.Proofs.Gcc258.BncRoot
public import CriticalCollapse.Proofs.Core239.IntervalTranslation
public import CriticalCollapse.Proofs.Core239.Translation
public import CriticalCollapse.Proofs.GtCore148.HigherWords
public import CriticalCollapse.Proofs.BnChainC.SourceStrip
public import CriticalCollapse.Proofs.BnChainC.CompleteStripTransfer
public import CriticalCollapse.Proofs.C3Fwd.WordJetErrors
public import CriticalCollapse.Proofs.BnChainD.ClampedSigma

@[expose] public section

set_option autoImplicit false

namespace CriticalCollapse.BnChainD

open Set Filter Topology Elem Loc4 GtCt14 Gcc258 Bnc238 Core239 SmallSet2.Unique CentreExt Loc4b GGGou2

private theorem clamped_nullWord_difference {δ η : ℝ} (hδ : 0 < δ) (hη : 0 ≤ η)
    {n : ℕ} {f g : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ n f (deltaJ 0 δ))
    (hg : ContDiffOn ℝ n g (deltaJ 0 δ)) (h : JetDist n (deltaJ 0 δ) f g η)
    (w : List Bool) (hw : w.length ≤ n) {p : ℝ × ℝ} (hp : p ∈ centreTriangle 0 (0+δ)) :
    |wordPartial (centreTriangle 0 (0+δ)) w (toNullField f) p -
      wordPartial (centreTriangle 0 (0+δ)) w (toNullField g) p| ≤ 2^w.length*η := by
  have hD := uniqueDiffOn_deltaJ 0 hδ
  have hT := uniqueDiffOn_centreTriangle (show (0 : ℝ) < 0+δ by linarith)
  have hf' : ContDiffOn ℝ w.length f (deltaJ 0 δ) := hf.of_le (by exact_mod_cast hw)
  have hg' : ContDiffOn ℝ w.length g (deltaJ 0 δ) := hg.of_le (by exact_mod_cast hw)
  have hd := jetDist_sub hD hf hg h
  have hword (d : Fin w.length → Bool) (x : ℝ × ℝ) (hx : x ∈ deltaJ 0 δ) :
      |((List.ofFn d).foldr (fun b F => pd (deltaJ 0 δ) b F) (fun x => f x-g x)) x| ≤ η := by
    have H := GtCore148.gt22_words_of_jetDist (List.ofFn d) hd (by simpa using hw) x hx
    simpa only [BnChainC.bnc0901B_word_fold] using H
  have H := bnc0901S_null_word_bound hδ hη w.length (hf'.sub hg') hword w.get p hp
  rw [List.ofFn_get,← BnChainC.bnc0901B_word_fold] at H
  have he := C3Fwd.p53gConv_word_sub hT w (gtCt14Uniqueness_nullRegular hf')
    (gtCt14Uniqueness_nullRegular hg') hp
  change wordPartial _ w (toNullField (fun x => f x-g x)) p = _ at he
  rwa [he] at H

private theorem clamped_null_shift {s δ : ℝ} (hδ : 0 < δ) (w : List Bool)
    {F : ℝ × ℝ → ℝ} (hF : ContDiffOn ℝ w.length F (centreTriangle s (s+δ))) :
    EqOn (wordPartial (centreTriangle 0 (0+δ)) w (fun x => F (s+x.1,s+x.2)))
      (fun x => wordPartial (centreTriangle s (s+δ)) w F (s+x.1,s+x.2))
      (centreTriangle 0 (0+δ)) := by
  let T := centreTriangle 0 (0+δ)
  let A := centreTriangle s (s+δ)
  let L := fun x : ℝ × ℝ => (s+x.1,s+x.2)
  have hu := uniqueDiffOn_centreTriangle (show (0 : ℝ) < 0+δ by linarith)
  have hv := uniqueDiffOn_centreTriangle (show s < s+δ by linarith)
  have hm : MapsTo L T A := by
    intro x hx
    rcases hx with ⟨h1,h2,h3⟩
    exact ⟨by dsimp [L]; linarith,by dsimp [L]; linarith,by dsimp [L]; linarith⟩
  have hd (x : ℝ × ℝ) : HasFDerivAt L (ContinuousLinearMap.id ℝ (ℝ × ℝ)) x :=
    (hasFDerivAt_id x).const_add ((s,s) : ℝ × ℝ)
  change EqOn (wordPartial T w (F ∘ L)) (wordPartial A w F ∘ L) T
  induction w generalizing F with
  | nil => intro x hx; rfl
  | cons b w ih =>
    have hF' : ContDiffOn ℝ w.length F A := hF.of_le (by exact_mod_cast w.length.le_succ)
    have hw : ContDiffOn ℝ 1 (wordPartial A w F) A :=
      Gt10Ck.contDiffOn_wordPartial hv w 1 (by simpa only [List.length_cons,Nat.add_comm] using hF)
    have he := ih hF'
    intro x hx
    have hder :=
      ((hw.differentiableOn one_ne_zero _ (hm hx)).hasFDerivWithinAt.comp x
        (hd x).hasFDerivWithinAt hm).fderivWithin (hu x hx)
    rw [ContinuousLinearMap.comp_id] at hder
    cases b
    · change partialV T (wordPartial T w (F ∘ L)) x = partialV A (wordPartial A w F) (L x)
      rw [Calc.partialV_congr he hx]
      exact congrArg (fun D : (ℝ × ℝ) →L[ℝ] ℝ => D (0,1)) hder
    · change partialU T (wordPartial T w (F ∘ L)) x = partialU A (wordPartial A w F) (L x)
      rw [Calc.partialU_congr he hx]
      exact congrArg (fun D : (ℝ × ℝ) →L[ℝ] ℝ => D (1,0)) hder

/-- Graph node BNC09-06.
The actual ambient jets approach the reference jets uniformly over
the fixed substrip after clamping to the moving left strip. -/
theorem bnc0906_actual_clamped_left_substrip_of_bn05
    {q Λ a εa εb ε₂ εStar κ₁ ε₀ d δ : ℝ} {P : ℝ → Prop} {εn : ℕ → ℝ}
    {X : ℝ → ℝ} {Dmax Dv cone initialXi initialV : ℝ → Set (ℝ × ℝ)}
    {Ω r φ Ωv rv φv Ωd rd φd : ℝ → ℝ × ℝ → ℝ}
    (hq : 0 ≤ q) (hΛ : Λ < 0) (ha : |a| < 1)
    (hJ : Icc εa εb ⊆ Ioo 0 (bncFamilyCutoff (eps1 a) ε₂ εStar P))
    (hε₀ : ε₀ ∈ Icc εa εb) (hmem : ∀ k, εn k ∈ Icc εa εb)
    (hl : Tendsto εn atTop (𝓝 ε₀))
    (hδ : 0 < δ) (hw : δ ≤ bncLeftWidth q Λ a εa εb)
    (hd : 0 < d)
    (hX : ∀ ε ∈ Icc εa εb, uEps ε ≤ X ε)
    (hBn05 : ∃ c₀ > 0, ∀ ε ∈ Ioo (0 : ℝ) εStar,
      Bnc181.bnc04Domain a (uEps ε) (X ε) ⊆ Dmax ε ∧
      IsDoubleNullSolution 3 Λ (Bnc181.bnc04Domain a (uEps ε) (X ε)) (Ω ε) (r ε) (φ ε) ∧
      IsDoubleNullSolution 3 Λ (Dv ε) (Ωv ε) (rv ε) (φv ε) ∧
      (∀ p ∈ cone ε, Ω ε p=Ωd ε p ∧ r ε p=rd ε p ∧ φ ε p=φd ε p) ∧
      (∀ p ∈ Bnc181.bnc04Domain a (uEps ε) (X ε) ∩ centerLine,
        r ε p=0 ∧ Ω ε p=1 ∧
        partialV (Bnc181.bnc04Domain a (uEps ε) (X ε)) (r ε) p=1/2 ∧
        hawkingMass Λ (Bnc181.bnc04Domain a (uEps ε) (X ε)) (Ω ε) (r ε) p=0 ∧
        φ ε p=(1-ε)*(-q*Real.log (-p.1))) ∧
      (∀ p ∈ Bnc181.bnc04Domain a (uEps ε) (X ε),
        0 < partialV (Bnc181.bnc04Domain a (uEps ε) (X ε)) (r ε) p) ∧
      (∀ p ∈ Bnc181.bnc04Domain a (uEps ε) (X ε), p ∉ centerLine → 0 < r ε p) ∧
      (∀ p ∈ initialXi ε, c₀ ≤ partialV (Bnc181.bnc04Domain a (uEps ε) (X ε)) (r ε) p) ∧
      (∀ p ∈ initialV ε, c₀*κ₁ ≤ partialV (Dv ε) (rv ε) p)) :
    let D := fun ε => Bnc181.bnc04Domain a (uEps ε) (X ε)
    let L := BnChainC.leftStrip a (uEps ε₀) δ ∩ {p | p.1 ≤ uEps ε₀-d/2}
    let clamp := fun ε (p : ℝ × ℝ) => (p.1,min p.2 (uEps ε))
    (∀ w : List Bool, w.length ≤ 3 → TendstoUniformlyOn
      (fun k p => wordPartial (D (εn k)) w (r (εn k)) (clamp (εn k) p))
      (wordPartial (D ε₀) w (r ε₀)) atTop L) ∧
    (∀ w : List Bool, w.length ≤ 2 → TendstoUniformlyOn
      (fun k p => wordPartial (D (εn k)) w (fun x => Real.log (Ω (εn k) x)) (clamp (εn k) p))
      (wordPartial (D ε₀) w (fun x => Real.log (Ω ε₀ x))) atTop L) ∧
    (∀ w : List Bool, w.length ≤ 2 → TendstoUniformlyOn
      (fun k p => wordPartial (D (εn k)) w (φ (εn k)) (clamp (εn k) p))
      (wordPartial (D ε₀) w (φ ε₀)) atTop L) := by
  intro D L clamp
  let s := fun ε (p : ℝ × ℝ) => min p.1 (uEps ε-δ)
  let C := fun ε p => bncSigma Λ (bncCentreDatum q ε) (s ε p) δ
  let F := fun ε p => shiftTriple (s ε p) (C ε p)
  let A := fun ε p => centreTriangle (s ε p) (s ε p+δ)
  let T := centreTriangle 0 (0+δ)
  let back := fun ε p (v : ℝ × ℝ) => (s ε p+v.1,s ε p+v.2)
  have hεa := (bnc0901S_compact_upper (hε₀.1.trans hε₀.2) hJ).1
  have hseq := tendsto_nhdsWithin_iff.mpr ⟨hl,Eventually.of_forall hmem⟩
  have hu := ((bn01_continuousOn.mono (fun _ h => hεa.trans_le h.1)) ε₀ hε₀).tendsto.comp hseq
  have hgeo := bnc0906_clamped_left_triangles hεa hε₀ hd
    (hw.trans (min_le_right _ _)) hmem hl
  have hCanon := bnc0906_clamped_left_sigma_uniform hq hΛ ha hJ hε₀ hmem hl hd hδ hw
  have hSol (ε : ℝ) (hε : ε ∈ Icc εa εb) :
      IsDoubleNullSolution 3 Λ (D ε) (Ω ε) (r ε) (φ ε) := by
    obtain ⟨_,_,H⟩ := hBn05
    have hm : bncFamilyCutoff (eps1 a) ε₂ εStar P ≤ εStar :=
      (min_le_left _ _).trans (min_le_right _ _)
    exact (H ε ⟨(hJ hε).1,(hJ hε).2.trans_le hm⟩).2.1
  have hSource := fun ε hε p hs htop =>
    BnChainC.bnc0901B_triangle_all_jets_of_bn05 hq hΛ ha hJ hX
      (let ⟨c₀,hc₀,H⟩ := hBn05; ⟨c₀,hc₀,fun ε hε => (H ε hε).2⟩)
      ε hε (s ε p) δ hδ hw hs htop
  have hRegC (ε : ℝ) (hε : ε ∈ Icc εa εb) (p : ℝ × ℝ)
      (hs : a ≤ s ε p) (htop : s ε p+δ ≤ uEps ε) :
      ContDiffOn ℝ 3 (F ε p).1 (deltaJ 0 δ) ∧
      ContDiffOn ℝ 2 (F ε p).2.1 (deltaJ 0 δ) ∧
      ContDiffOn ℝ 2 (F ε p).2.2 (deltaJ 0 δ) := by
    obtain ⟨hF,hnorm,_⟩ := bnc0901S_datumBounds hq hε hJ ha hδ hs
      (by linarith [uEps_neg (hJ hε).1])
    have hclass := (bnc0901S_sigma_spec hΛ hδ (hw.trans (min_le_left _ _)) hF hnorm).1
    have hh := classUJ_shift (s := s ε p) hδ hclass
    rw [sub_self] at hh
    exact ⟨hh.1,hh.2.1,hh.2.2.1⟩
  have hmap (ε : ℝ) (p : ℝ × ℝ) : MapsTo (back ε p) T (A ε p) := by
    intro v hv
    rcases hv with ⟨h0,h1,h2⟩
    exact ⟨by dsimp [back]; linarith,by dsimp [back]; linarith,by dsimp [back]; linarith⟩
  have htri {ε : ℝ} {p : ℝ × ℝ} (hs : a ≤ s ε p) (htop : s ε p+δ ≤ uEps ε) :
      A ε p ⊆ centreTriangle a (uEps ε) :=
    fun _ hx => ⟨hs.trans hx.1,hx.2.1,hx.2.2.trans htop⟩
  have hsub {ε : ℝ} (hε : ε ∈ Icc εa εb) : centreTriangle a (uEps ε) ⊆ D ε :=
    fun _ hx => ⟨hx.1,hx.2.1.trans hx.2.2,hx.2.1,hx.2.2.trans (hX ε hε)⟩
  have lift {Y : ℝ → ℝ × ℝ → ℝ} {G : ℝ → ℝ × ℝ → ℝ × ℝ → ℝ} {j : ℕ}
      (hY : ∀ ε ∈ Icc εa εb, ContDiffOn ℝ j (Y ε) (D ε))
      (hne : ∀ ε ∈ Icc εa εb, ∀ p, a ≤ s ε p → s ε p+δ ≤ uEps ε →
        EqOn (Y ε) (toNullField (G ε p)) (A ε p))
      (hG : ∀ ε ∈ Icc εa εb, ∀ p, a ≤ s ε p → s ε p+δ ≤ uEps ε →
        ContDiffOn ℝ j (shiftField (s ε p) (G ε p)) (deltaJ 0 δ))
      (hcomp : ∀ η k p, TripleDist (deltaJ 0 δ) (F (εn k) p) (F ε₀ p) η →
        JetDist j (deltaJ 0 δ) (shiftField (s (εn k) p) (G (εn k) p))
          (shiftField (s ε₀ p) (G ε₀ p)) η)
      (w : List Bool) (hj : w.length ≤ j) :
      TendstoUniformlyOn (fun k p => wordPartial (D (εn k)) w (Y (εn k)) (clamp (εn k) p))
        (wordPartial (D ε₀) w (Y ε₀)) atTop L := by
    let W := fun ε => wordPartial (D ε) w (Y ε)
    have hYr (ε : ℝ) (hε : ε ∈ Icc εa εb) : ContDiffOn ℝ w.length (Y ε) (D ε) :=
      (hY ε hε).of_le (by exact_mod_cast hj)
    have hEq (ε : ℝ) (hε : ε ∈ Icc εa εb) (p : ℝ × ℝ)
        (hs : a ≤ s ε p) (htop : s ε p+δ ≤ uEps ε) (v : ℝ × ℝ) (hv : v ∈ T) :
        W ε (back ε p v) =
          wordPartial T w (toNullField (shiftField (s ε p) (G ε p))) v := by
      have hA := (htri hs htop).trans (hsub hε)
      have hsmall := uniqueDiffOn_centreTriangle (show s ε p < s ε p+δ by linarith)
      have hcoord (x : ℝ × ℝ) : rhoTMap (back ε p x) = timeShift (s ε p) (rhoTMap x) := by
        ext <;> (dsimp [back,rhoTMap,timeShift]; ring)
      have hcongr : EqOn (fun x => Y ε (back ε p x))
          (toNullField (shiftField (s ε p) (G ε p))) T := by
        intro x hx
        simpa only [toNullField,Function.comp_apply,shiftField,hcoord] using
          hne ε hε p hs htop (hmap ε p hx)
      exact (GtCore148.gt22_words_subset hA hsmall (hSol ε hε).2.1 w (hYr ε hε)
        (hmap ε p hv)).symm.trans ((clamped_null_shift hδ w ((hYr ε hε).mono hA) hv).symm.trans
          (BnChainC.bnc0901B_words_congr hcongr w hv))
    have hCont : ContinuousOn (W ε₀) (D ε₀) :=
      (Gt10Ck.contDiffOn_wordPartial (hSol ε₀ hε₀).2.1 w 0
        (by simpa only [Nat.zero_add] using hYr ε₀ hε₀)).continuousOn
    have hUniform := (LocPos.isCompact_centreTriangle a (uEps ε₀)).uniformContinuousOn_of_continuous
      (hCont.mono (hsub hε₀))
    rw [Metric.tendstoUniformlyOn_iff]
    intro η hη
    let b := η/(4*(2:ℝ)^w.length)
    have hb : 0 < b := by dsimp [b]; positivity
    obtain ⟨ρ,hρ,hclose⟩ := Metric.uniformContinuousOn_iff.mp hUniform (η/2) (half_pos hη)
    have hnear := Metric.tendsto_nhds.mp hu (ρ/2) (half_pos hρ)
    filter_upwards [hgeo,hCanon b hb,hnear] with k hk hNorm hnear p hp
    let v := ((clamp (εn k) p).1-s (εn k) p,(clamp (εn k) p).2-s (εn k) p)
    let v₀ := (p.1-s ε₀ p,p.2-s ε₀ p)
    obtain ⟨hs,hsTop,ht,htTop,hv,_,_,hDist⟩ := hk p hp
    have hv' : v ∈ T := by simpa only [T,zero_add] using hv
    have hclamp : back (εn k) p v = clamp (εn k) p := by ext <;> (dsimp [back,v]; ring)
    have hp' : p ∈ centreTriangle a (uEps ε₀) := hp.1.1
    have ht' : back ε₀ p v ∈ centreTriangle a (uEps ε₀) := htri ht htTop (hmap ε₀ p hv')
    have hDist' : dist (back ε₀ p v) p = dist v v₀ := by
      simp only [back,v₀,Prod.dist_eq,Real.dist_eq]
      congr 2 <;> ring
    have hnear' : dist (back ε₀ p v) p < ρ := by
      rw [hDist']
      rw [Real.dist_eq] at hnear
      change |uEps (εn k)-uEps ε₀| < ρ/2 at hnear
      exact hDist.trans_lt (by linarith)
    have H := clamped_nullWord_difference hδ hb.le (hG _ (hmem k) p hs hsTop)
      (hG _ hε₀ p ht htTop) (hcomp b k p (hNorm p hp)) w hj hv'
    rw [← hEq _ (hmem k) p hs hsTop v hv',← hEq _ hε₀ p ht htTop v hv',hclamp] at H
    have hquarter : (2:ℝ)^w.length*b = η/4 := by
      have hpw : (2:ℝ)^w.length ≠ 0 := by positivity
      dsimp [b]
      field_simp
    rw [hquarter] at H
    have hcmp := hclose _ ht' _ hp' hnear'
    have h1 : dist (W (εn k) (clamp (εn k) p)) (W ε₀ (back ε₀ p v)) ≤ η/4 := by
      rwa [Real.dist_eq]
    change dist (W ε₀ p) (W (εn k) (clamp (εn k) p)) < η
    rw [dist_comm]
    exact (dist_triangle _ (W ε₀ (back ε₀ p v)) _).trans_lt (by linarith)
  refine ⟨lift (j := 3) (fun ε hε => (hSol ε hε).2.2.2.1.of_le (by norm_num))
      (fun ε hε p hs ht => (hSource ε hε p hs ht).2.1)
      (fun ε hε p hs ht => (hRegC ε hε p hs ht).1) (fun _ _ _ H => H.1),?_,?_⟩
  · refine lift (j := 2) (fun ε hε => ((hSol ε hε).2.2.1.log
      (fun p hp => ((hSol ε hε).2.2.2.2.2.1 p hp).ne')).of_le (by norm_num)) ?_
      (fun ε hε p hs ht => (hRegC ε hε p hs ht).2.1) (fun _ _ _ H => H.2.1)
    intro ε hε p hs ht x hx
    exact (congrArg Real.log ((hSource ε hε p hs ht).1 hx)).trans (Real.log_exp _)
  · exact lift (j := 2) (fun ε hε => (hSol ε hε).2.2.2.2.1.of_le (by norm_num))
      (fun ε hε p hs ht => (hSource ε hε p hs ht).2.2.1)
      (fun ε hε p hs ht => (hRegC ε hε p hs ht).2.2) (fun _ _ _ H => H.2.2)

end CriticalCollapse.BnChainD
