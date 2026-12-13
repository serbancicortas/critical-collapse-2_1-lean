module

public import CriticalCollapse.Proofs.BnChainC.CentreIdentification
public import CriticalCollapse.Proofs.BnChainC.NearCentre
public import CriticalCollapse.Proofs.GtCore148.HigherWords

@[expose] public section

set_option autoImplicit false

namespace CriticalCollapse.BnChainC

open Set CentreExt Gcc258 Loc4 Loc4b GtCt14 Bnc238 Bnc181 SmallSet2.Unique GGGou2

/-- Graph node BNC09-01B, derivative transfer:
the word convention in the canonical estimates is exactly the frozen
within-domain word convention. -/
theorem bnc0901B_word_fold (D : Set (ℝ × ℝ)) (w : List Bool)
    (f : ℝ × ℝ → ℝ) :
    wordPartial D w f = w.foldr (fun b g => pd D b g) f := by
  induction w with
  | nil => rfl
  | cons b w ih => cases b <;> simp only [wordPartial, List.foldr_cons, pd, ih,
      Bool.false_eq_true, ite_false, ite_true]

/-- Graph node BNC09-01B, derivative transfer:
identification on a closed triangle transfers all frozen derivative
words on that triangle, including its three edges. -/
theorem bnc0901B_words_congr {D : Set (ℝ × ℝ)} {f g : ℝ × ℝ → ℝ}
    (he : EqOn f g D) (w : List Bool) :
    EqOn (wordPartial D w f) (wordPartial D w g) D := by
  induction w with
  | nil => exact he
  | cons b w ih =>
    cases b
    · exact fun p hp => Calc.partialV_congr ih hp
    · exact fun p hp => Calc.partialU_congr ih hp

/-- Graph node BNC09-01B, quantitative identification
: every third scalar/log-lapse and fourth radius
jet, and every second scalar jet, obeys the proved canonical estimates
on each admissible triangle. Only the source C2 solution and regular
centre are assumed; the top regularities and bounds are derived. -/
theorem bnc0901B_triangle_bounds {Λ lo hi a δ A2 A3 : ℝ} {F : ℝ → ℝ}
    {Ω r φ : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (hδ : 0 < δ) (ha : lo ≤ a) (hb : a+δ ≤ hi)
    (hwidth : δ ≤ delta14' (4*(1+|Λ|+A2^2)))
    (hF : ContDiffOn ℝ 3 F (Icc a (a+δ)))
    (hn2 : fC2Norm a δ F ≤ A2) (hn3 : fC3Norm a δ F ≤ A3)
    (hs : IsDoubleNullSolution 2 Λ (centreTriangle lo hi) Ω r φ)
    (hpos : ∀ p ∈ centreTriangle lo hi, p.1 < p.2 → 0 < r p)
    (hcen : ∀ t ∈ Icc lo hi, r (t,t)=0 ∧
      partialV (centreTriangle lo hi) r (t,t)=1/2 ∧ Ω (t,t)=1 ∧ φ (t,t)=F t) :
    let T := centreTriangle a (a+δ)
    let K := bncKL3 (4*(1+|Λ|+A2^2)) A2 A3
    ContDiffOn ℝ 3 φ T ∧
      ContDiffOn ℝ 3 (fun p => Real.log (Ω p)) T ∧ ContDiffOn ℝ 4 r T ∧
      (∀ w : List Bool, w.length=3 → ∀ p ∈ T,
        |wordPartial T w φ p| ≤ K ∧
        |wordPartial T w (fun q => Real.log (Ω q)) p| ≤ K) ∧
      (∀ w : List Bool, w.length=4 → ∀ p ∈ T,
        |wordPartial T w r p| ≤ K) ∧
      (∀ w : List Bool, w.length=2 → ∀ p ∈ T,
        |wordPartial T w φ p| ≤ 4*(1+A2)) := by
  intro T K
  let X := bncSigma Λ F a δ
  obtain ⟨eΩ,er,eφ,cφ,cω,cr⟩ :=
    bnc0901B_triangle hΛ hδ ha hb hwidth hF hn2 hs hpos hcen
  have eω : EqOn (fun p => Real.log (Ω p)) (toNullField X.2.1) T := by
    intro p hp
    change Real.log (Ω p) = _
    rw [eΩ hp, Real.log_exp]
  have hA2 : 0 ≤ A2 := (fC2Norm_nonneg a δ F).trans hn2
  have hA3 : 0 ≤ A3 := ENNReal.toReal_nonneg.trans hn3
  obtain ⟨hX,cf,cw,_⟩ := bnc0901S_sigma_spec hΛ hδ hwidth hF hn2
  obtain ⟨nf,nw,nr⟩ := bnc0901S_null_uniformData hΛ hA2 hA3 hδ hwidth hF hn2 hn3 hX
  have hs2 := (bnc0901S_uniformData hΛ hA2 hA3 hδ hwidth hF hn2 hn3 hX).2.2.1
  have low : ∀ d : Fin 2 → Bool, ∀ p ∈ deltaJ a δ,
      |((List.ofFn d).foldr (fun b g => pd (deltaJ a δ) b g) X.2.2) p| ≤ 1+A2 := by
    intro d p hp
    simpa [List.ofFn_succ] using hs2 p hp (d 0) (d 1)
  have n2 := bnc0901S_null_word_bound hδ (show 0 ≤ 1+A2 by linarith)
    2 (cf.of_le (by norm_num)) low
  have cv (w : List Bool) {n : ℕ} (hw : w.length=n) :
      ∃ d : Fin n → Bool, List.ofFn d=w := by
    subst n
    exact ⟨w.get, List.ofFn_get w⟩
  refine ⟨cφ,cω,cr,?_,?_,?_⟩
  · intro w hw p hp
    obtain ⟨d,hd⟩ := cv w hw
    rw [bnc0901B_words_congr eφ w hp, bnc0901B_words_congr eω w hp,
      bnc0901B_word_fold, bnc0901B_word_fold, ← hd]
    exact ⟨nf d p hp,nw d p hp⟩
  · intro w hw p hp
    obtain ⟨d,hd⟩ := cv w hw
    rw [bnc0901B_words_congr er w hp, bnc0901B_word_fold, ← hd]
    exact nr d p hp
  · intro w hw p hp
    obtain ⟨d,hd⟩ := cv w hw
    rw [bnc0901B_words_congr eφ w hp, bnc0901B_word_fold, ← hd]
    simpa only [show (2:ℝ)^2=4 by norm_num] using n2 d p hp

/-- Graph node BNC09-01B, ambient-domain estimates: the source covering transfers the canonical estimates to
the actual backward-domain derivatives. The lower scalar jet in the
BNC09-THM residual is included. Datum controls concern the source
datum, rather than any derivative of the unknown solution. -/
theorem bnc0901B_left_strip_bounds {Λ lo hi X δ A2 A3 : ℝ} {F : ℝ → ℝ}
    {Ω r φ : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (hδ : 0 < δ) (hwide : δ ≤ hi-lo)
    (hwidth : δ ≤ delta14' (4*(1+|Λ|+A2^2)))
    (hdata : ∀ a, lo ≤ a → a+δ ≤ hi →
      ContDiffOn ℝ 3 F (Icc a (a+δ)) ∧
        fC2Norm a δ F ≤ A2 ∧ fC3Norm a δ F ≤ A3)
    (hs : IsDoubleNullSolution 3 Λ (bnc04Domain lo hi X) Ω r φ)
    (hX : hi ≤ X)
    (hpos : ∀ p ∈ centreTriangle lo hi, p.1 < p.2 → 0 < r p)
    (hcen : ∀ t ∈ Icc lo hi, r (t,t)=0 ∧
      partialV (bnc04Domain lo hi X) r (t,t)=1/2 ∧ Ω (t,t)=1 ∧ φ (t,t)=F t) :
    let D := bnc04Domain lo hi X
    let K := max (bncKL3 (4*(1+|Λ|+A2^2)) A2 A3) (4*(1+A2))
    ∀ p ∈ leftStrip lo hi δ,
      (|partialU D (partialU D φ) p| +
        |partialU D (partialU D (partialV D φ)) p| +
        |partialU D (partialU D (partialU D φ)) p| ≤ 8*K) ∧
      (∀ w : List Bool, w.length=3 →
        |wordPartial D w φ p|+|wordPartial D w (fun q => Real.log (Ω q)) p| ≤ 8*K) ∧
      (∀ w : List Bool, w.length=4 → |wordPartial D w r p| ≤ 8*K) := by
  intro D K
  have hlohi : lo < hi := by linarith
  have hTD : centreTriangle lo hi ⊆ D := by
    intro p hp
    exact ⟨hp.1,hp.2.1.trans hp.2.2,hp.2.1,hp.2.2.trans hX⟩
  have hT := uniqueDiffOn_centreTriangle hlohi
  have hsT := Model2.isDoubleNullSolution_mono hs hTD hT
  have hs2 := GtMisc.gt19_solution_two hsT
  have hc : ∀ t ∈ Icc lo hi, r (t,t)=0 ∧
      partialV (centreTriangle lo hi) r (t,t)=1/2 ∧ Ω (t,t)=1 ∧ φ (t,t)=F t := by
    intro t ht
    have hp : (t,t) ∈ centreTriangle lo hi := ⟨ht.1,le_rfl,ht.2⟩
    rw [Model2.partialV_subset hTD hT hp
      (hs.2.2.2.1.differentiableOn (by norm_num) _ (hTD hp))]
    exact hcen t ht
  have cω : ContDiffOn ℝ 3 (fun p => Real.log (Ω p)) D :=
    hs.2.2.1.log (fun p hp => (hs.2.2.2.2.2.1 p hp).ne')
  intro p hp
  obtain ⟨ha,hb,hpT,hsub⟩ := bnc0901B_cover hwide hp.1 hp.2
  let a := min p.1 (hi-δ)
  let T := centreTriangle a (a+δ)
  obtain ⟨hF,hn2,hn3⟩ := hdata a ha hb
  obtain ⟨_,_,_,top,rad,low⟩ :=
    bnc0901B_triangle_bounds hΛ hδ ha hb hwidth hF hn2 hn3 hs2 hpos hc
  have hTK : UniqueDiffOn ℝ T := uniqueDiffOn_centreTriangle (by linarith)
  have hsubD : T ⊆ D := hsub.trans hTD
  have tr {f : ℝ × ℝ → ℝ} {n : ℕ} (hf : ContDiffOn ℝ n f D)
      (w : List Bool) (hw : w.length ≤ n) :
      wordPartial D w f p = wordPartial T w f p :=
    (GtCore148.gt22_words_subset hsubD hTK hs.2.1 w
      (hf.of_le (by exact_mod_cast hw)) hpT).symm
  have hlow : |partialU D (partialU D φ) p| ≤ K := by
    change |wordPartial D [true,true] φ p| ≤ K
    rw [tr hs.2.2.2.2.1 [true,true] (by simp)]
    exact (low [true,true] (by simp) p hpT).trans (le_max_right _ _)
  have htop (w : List Bool) (hw : w.length=3) :
      |wordPartial D w φ p|+|wordPartial D w (fun q => Real.log (Ω q)) p| ≤ 2*K := by
    rw [tr hs.2.2.2.2.1 w hw.le, tr cω w hw.le]
    obtain ⟨hf,hw'⟩ := top w hw p hpT
    have hbound := le_max_left (bncKL3 (4*(1+|Λ|+A2^2)) A2 A3) (4*(1+A2))
    exact (add_le_add (hf.trans hbound) (hw'.trans hbound)).trans_eq (by ring)
  have hK : 0 ≤ K := (abs_nonneg _).trans hlow
  have ht1 := htop [true,true,false] (by simp)
  have ht2 := htop [true,true,true] (by simp)
  have hn1 := abs_nonneg (wordPartial D [true,true,false] (fun q => Real.log (Ω q)) p)
  have hn2 := abs_nonneg (wordPartial D [true,true,true] (fun q => Real.log (Ω q)) p)
  refine ⟨?_,?_,?_⟩
  · change |wordPartial D [true,true] φ p| +
      |wordPartial D [true,true,false] φ p|+|wordPartial D [true,true,true] φ p| ≤ 8*K
    change |wordPartial D [true,true] φ p| ≤ K at hlow
    linarith
  · intro w hw
    exact (htop w hw).trans (by linarith)
  · intro w hw
    rw [tr hs.2.2.2.1 w (by omega)]
    exact (rad w hw p hpT).trans ((le_max_left _ _).trans (by linarith))

/-- Graph node BNC09-01B, actual logarithmic family: the explicit source datum and source compact
parameter interval provide all datum controls. The entire closed
left strip has the quantitative bounds for the actual backward
solution, with one constant fixed before epsilon and the point. -/
theorem bnc0901B_logarithmic_left_strip
    {q Λ uIn εa εb ε ε₂ εStar X δ : ℝ} {P : ℝ → Prop}
    {Ω r φ : ℝ × ℝ → ℝ}
    (hq : 0 ≤ q) (hΛ : Λ < 0) (hε : ε ∈ Icc εa εb)
    (hJ : Icc εa εb ⊆ Ioo 0 (bncFamilyCutoff (Elem.eps1 uIn) ε₂ εStar P))
    (huIn : |uIn| < 1) (hδ : 0 < δ)
    (hwidth : δ ≤ bncLeftWidth q Λ uIn εa εb)
    (hX : Elem.uEps ε ≤ X)
    (hs : IsDoubleNullSolution 3 Λ (bnc04Domain uIn (Elem.uEps ε) X) Ω r φ)
    (hpos : ∀ p ∈ centreTriangle uIn (Elem.uEps ε), p.1 < p.2 → 0 < r p)
    (hcen : ∀ t ∈ Icc uIn (Elem.uEps ε), r (t,t)=0 ∧
      partialV (bnc04Domain uIn (Elem.uEps ε) X) r (t,t)=1/2 ∧
      Ω (t,t)=1 ∧ φ (t,t)=bncCentreDatum q ε t) :
    let D := bnc04Domain uIn (Elem.uEps ε) X
    let K := max (bncKL3 (bncFamilyRadius q Λ εa) (bncA2 q εa) (bncA3 q εa))
      (4*(1+bncA2 q εa))
    ∀ p ∈ leftStrip uIn (Elem.uEps ε) δ,
      (|partialU D (partialU D φ) p| +
        |partialU D (partialU D (partialV D φ)) p| +
        |partialU D (partialU D (partialU D φ)) p| ≤ 8*K) ∧
      (∀ w : List Bool, w.length=3 →
        |wordPartial D w φ p|+|wordPartial D w (fun z => Real.log (Ω z)) p| ≤ 8*K) ∧
      (∀ w : List Bool, w.length=4 → |wordPartial D w r p| ≤ 8*K) := by
  have hεpos : 0 < ε := (hJ hε).1
  have hεbpos : 0 < εb := hεpos.trans_le hε.2
  have hu := Elem.bn01_strictAntiOn.antitoneOn hεpos hεbpos hε.2
  have hwide : δ ≤ Elem.uEps ε-uIn :=
    (hwidth.trans (min_le_right _ _)).trans (by linarith)
  have hδ14 : δ ≤ delta14' (4*(1+|Λ|+(bncA2 q εa)^2)) :=
    hwidth.trans (min_le_left _ _)
  have hdata (a : ℝ) (ha : uIn ≤ a) (hb : a+δ ≤ Elem.uEps ε) :=
    bnc0901S_datumBounds hq hε hJ huIn hδ ha
      (show a+δ ≤ Elem.uEps ε/2 by linarith [Elem.uEps_neg hεpos])
  exact bnc0901B_left_strip_bounds hΛ hδ hwide hδ14 hdata hs hX hpos hcen

end CriticalCollapse.BnChainC
