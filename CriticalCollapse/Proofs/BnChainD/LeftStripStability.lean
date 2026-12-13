module

public import CriticalCollapse.Proofs.Gcc258.BncRoot
public import CriticalCollapse.Proofs.Core239.IntervalTranslation
public import CriticalCollapse.Proofs.Core239.Translation
public import CriticalCollapse.Proofs.GtCore148.HigherWords
public import CriticalCollapse.Proofs.BnChainC.SourceStrip
public import CriticalCollapse.Proofs.BnChainC.CompleteStripTransfer
public import CriticalCollapse.Proofs.C3Fwd.WordJetErrors
public import CriticalCollapse.Proofs.BnChainD.TranslatedJets

@[expose] public section

set_option autoImplicit false

namespace CriticalCollapse.BnChainD

open Set Filter Topology Elem Loc4 GtCt14 Gcc258 Bnc238 Core239 SmallSet2.Unique CentreExt Loc4b GGGou2

/-- Graph node BNC09-06.
On a compact parameter window the normalized logarithmic centre data
converge in C2 uniformly over every admissible choice of triangle start
at a bounded offset from the moving seam. -/
theorem bnc0906_left_strip_datum_uniform {q εa εb ε₀ δ R : ℝ} {εn : ℕ → ℝ}
    (hεa : 0 < εa) (hε₀ : ε₀ ∈ Icc εa εb) (hδ : 0 < δ)
    (hmem : ∀ k, εn k ∈ Icc εa εb) (hl : Tendsto εn atTop (𝓝 ε₀)) :
    ∀ η > 0, ∀ᶠ k in atTop, ∀ o ∈ Icc (-R) (-δ),
      fC2Norm 0 δ (fun t => bncCentreDatum q (εn k) (uEps (εn k)+o+t) -
        bncCentreDatum q ε₀ (uEps ε₀+o+t)) < η := by
  let J := Icc εa εb
  let K := J ×ˢ Icc (-R) 0
  let U := fun p : ℝ × ℝ => uEps p.1+p.2
  let Q := fun p : ℝ × ℝ => (1-p.1)*q
  have hu : ContinuousOn uEps J := bn01_continuousOn.mono (fun _ hp => hεa.trans_le hp.1)
  have ht : ContinuousOn U K := (hu.comp continuousOn_fst (fun _ hp => hp.1)).add continuousOn_snd
  have hn (p : ℝ × ℝ) (hp : p ∈ K) : U p < 0 := by
    dsimp [U]
    linarith [uEps_neg (hεa.trans_le hp.1.1),hp.2.2]
  have hq : ContinuousOn Q K := (continuousOn_const.sub continuousOn_fst).mul continuousOn_const
  let G := fun (j : ℕ) (p : ℝ × ℝ) => match j with
    | 0 => -Q p * Real.log (-U p)
    | 1 => -Q p / U p
    | _ => Q p / U p ^ 2
  have hG (j : ℕ) (hj : j ≤ 2) : ContinuousOn (G j) K := by
    interval_cases j
    · exact hq.neg.mul (ht.neg.log (fun p hp => (neg_pos.mpr (hn p hp)).ne'))
    · exact hq.neg.div ht (fun p hp => (hn p hp).ne)
    · exact hq.div (ht.pow 2) (fun p hp => pow_ne_zero _ (hn p hp).ne)
  let F := fun ε o t => bncCentreDatum q ε (uEps ε+o+t)
  have hpoint {ε o t : ℝ} (hε : ε ∈ J) (ho : o ∈ Icc (-R) (-δ)) (ht : t ∈ Icc 0 δ) :
      (ε,o+t) ∈ K := ⟨hε,by constructor <;> linarith [ho.1,ho.2,ht.1,ht.2]⟩
  have hjet (ε : ℝ) (hε : ε ∈ J) (o : ℝ) (ho : o ∈ Icc (-R) (-δ))
      (j : ℕ) (hj : j ≤ 2) (t : ℝ) (ht : t ∈ Icc 0 δ) :
      iteratedDerivWithin j (F ε o) (Icc 0 δ) t = G j (ε,o+t) := by
    rw [interval_deriv_shift]
    have hneg : uEps ε+o+δ < 0 := by linarith [uEps_neg (hεa.trans_le hε.1),ho.2]
    have ht' : uEps ε+o+t ∈ Icc (uEps ε+o) (uEps ε+o+δ) :=
      ⟨by linarith [ht.1],by linarith [ht.2]⟩
    have H := bnc0901S_logJets (q := Q (ε,o+t)) hδ hneg j (by omega) ht'
    have hU : U (ε,o+t) = uEps ε+o+t := by dsimp [U]; ring
    have he : bncCentreDatum q ε = (fun x => -Q (ε,o+t) * Real.log (-x)) := by
      funext x
      unfold bncCentreDatum
      dsimp [Q]
    rw [he]
    interval_cases j <;> simpa only [G,hU] using H
  have hreg (ε : ℝ) (hε : ε ∈ J) (o : ℝ) (ho : o ∈ Icc (-R) (-δ)) :
      ContDiffOn ℝ 2 (F ε o) (Icc 0 δ) := by
    exact contDiffOn_const.mul ((contDiffOn_const.add contDiffOn_id).neg.log
      (fun t ht => by
        have h := hn (ε,o+t) (hpoint hε ho ht)
        dsimp [U] at h
        change -(uEps ε + o + t) ≠ 0
        exact (neg_pos.mpr (by linarith)).ne'))
  intro η hη
  have hclose (j : ℕ) (hj : j ≤ 2) :
      ∀ᶠ k in atTop, ∀ o ∈ Icc (-R) (-δ), ∀ t ∈ Icc 0 δ,
        |G j (εn k,o+t)-G j (ε₀,o+t)| ≤ η/2 := by
    have hC := (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous (hG j hj)
    obtain ⟨ρ,hρ,hclose⟩ := Metric.uniformContinuousOn_iff.mp hC (η/2) (half_pos hη)
    filter_upwards [Metric.tendsto_nhds.mp hl ρ hρ] with k hk o ho t ht
    have hh := hclose _ (hpoint (hmem k) ho ht) _ (hpoint hε₀ ho ht)
      (by simpa [Prod.dist_eq] using hk)
    simpa only [Real.dist_eq] using hh.le
  filter_upwards [hclose 0 (by omega),hclose 1 (by omega),hclose 2 (by omega)]
    with k hk0 hk1 hk2 o ho
  refine (fC2Norm_le_of_pointwise (half_pos hη).le ?_).trans_lt (half_lt_self hη)
  intro j hj t ht
  simp only [zero_add] at ht ⊢
  change |iteratedDerivWithin j (F (εn k) o - F ε₀ o) (Icc 0 δ) t| ≤ η/2
  rw [iteratedDerivWithin_sub ht (uniqueDiffOn_Icc hδ)
    (((hreg _ (hmem k) o ho).of_le (by exact_mod_cast hj)) t ht)
    (((hreg _ hε₀ o ho).of_le (by exact_mod_cast hj)) t ht),
    hjet _ (hmem k) o ho j hj t ht,hjet _ hε₀ o ho j hj t ht]
  interval_cases j
  · exact hk0 o ho t ht
  · exact hk1 o ho t ht
  · exact hk2 o ho t ht

/-- Graph node BNC09-06.
GT-CT-14 gives one comparison bound for the normalized centre solutions
on every pair of admissible triangles at the same seam-relative offset. -/
theorem bnc0906_left_strip_sigma_uniform
    {q Λ a εa εb ε₂ εStar ε₀ δ R : ℝ} {P : ℝ → Prop} {εn : ℕ → ℝ}
    (hq : 0 ≤ q) (hΛ : Λ < 0) (ha : |a| < 1)
    (hJ : Icc εa εb ⊆ Ioo 0 (bncFamilyCutoff (eps1 a) ε₂ εStar P))
    (hε₀ : ε₀ ∈ Icc εa εb) (hmem : ∀ k, εn k ∈ Icc εa εb)
    (hl : Tendsto εn atTop (𝓝 ε₀)) (hδ : 0 < δ)
    (hwidth : δ ≤ bncLeftWidth q Λ a εa εb)
    (hR : R ≤ uEps εb-a) :
    let X := fun ε o => shiftTriple (uEps ε+o)
      (bncSigma Λ (bncCentreDatum q ε) (uEps ε+o) δ)
    ∀ η > 0, ∀ᶠ k in atTop, ∀ o ∈ Icc (-R) (-δ),
      TripleDist (deltaJ 0 δ) (X (εn k) o) (X ε₀ o) η := by
  intro X η hη
  let M := bncFamilyRadius q Λ εa
  let s := fun ε o => uEps ε+o
  let F := fun ε o t => bncCentreDatum q ε (s ε o+t)
  have hεa := (bnc0901S_compact_upper (hε₀.1.trans hε₀.2) hJ).1
  have hw := hwidth.trans (min_le_left _ _)
  have hM : 4*(1+|Λ|) ≤ M := by dsimp [M,bncFamilyRadius]; nlinarith [sq_nonneg (bncA2 q εa)]
  obtain ⟨_,_,hGT⟩ := GtCt14e.gtCt14 Λ hΛ M hM
  have hδ14 : δ ≤ delta14 M := hw.trans (min_le_left _ _)
  obtain ⟨S,hSol,_⟩ := hGT 0 δ hδ hδ14
  have hfamily (ε : ℝ) (hε : ε ∈ Icc εa εb) (o : ℝ) (ho : o ∈ Icc (-R) (-δ)) :
      ContDiffOn ℝ 2 (F ε o) (Icc 0 (0+δ)) ∧
      4*(1+|Λ|+fC2Norm 0 δ (F ε o)^2) ≤ M ∧ X ε o ∈ classUJ Λ (F ε o) 0 δ := by
    have hεpos := (hJ hε).1
    have hmono := bn01_strictAntiOn.antitoneOn hεpos (hεpos.trans_le hε.2) hε.2
    have hs : a ≤ s ε o := by dsimp [s]; linarith [ho.1]
    obtain ⟨hF,hnorm,_⟩ := bnc0901S_datumBounds hq hε hJ ha hδ hs
      (by dsimp [s]; linarith [uEps_neg hεpos,ho.2])
    have hmap : MapsTo (fun t : ℝ => s ε o+t) (Icc 0 δ) (Icc (s ε o) (s ε o+δ)) :=
      fun _ ht => ⟨by linarith [ht.1],by linarith [ht.2]⟩
    refine ⟨?_,?_,?_⟩
    · rw [zero_add]
      change ContDiffOn ℝ 2 (bncCentreDatum q ε ∘ (fun t : ℝ => s ε o+t)) (Icc 0 δ)
      exact (hF.comp (contDiffOn_const.add contDiffOn_id) hmap).of_le (by norm_num)
    · change 4*(1+|Λ|+fC2Norm 0 δ (fun t => bncCentreDatum q ε (s ε o+t))^2) ≤ M
      rw [fC2Norm_shift]
      dsimp [M,bncFamilyRadius]
      linarith [pow_le_pow_left₀ (fC2Norm_nonneg _ _ _) hnorm 2]
    · simpa only [sub_self] using classUJ_shift (s := s ε o) hδ
        (bnc0901S_sigma_spec hΛ hδ hw hF hnorm).1
  let C := 2 * (2*M+1)
  have hC : 0 < C := by dsimp [C,M,bncFamilyRadius]; positivity
  filter_upwards [bnc0906_left_strip_datum_uniform (q := q) (R := R) hεa hε₀ hδ hmem hl
    (η/C) (div_pos hη hC)] with k hk o ho
  have Hk := hfamily _ (hmem k) o ho
  have H₀ := hfamily _ hε₀ o ho
  have hSk := hSol (F (εn k) o) Hk.1 Hk.2.1
  have hS₀ := hSol (F ε₀ o) H₀.1 H₀.2.1
  have h := gtCt14_fixedPoint_lipschitz hδ hδ14 Hk.1 H₀.1 Hk.2.1 H₀.2.1
    hSk.1 hS₀.1 hSk.2.1 hS₀.2.1
  have ek := hSk.2.2.2.1 _ Hk.2.2
  have e₀ := hS₀.2.2.2.1 _ H₀.2.2
  have hbound : C * fC2Norm 0 δ (fun t => F (εn k) o t-F ε₀ o t) ≤ η := by
    rw [mul_comm]
    exact ((lt_div_iff₀ hC).mp (hk o ho)).le
  exact ⟨(h.1.congr ek.1.symm e₀.1.symm).mono hbound,
    (h.2.1.congr ek.2.1.symm e₀.2.1.symm).mono hbound,
    (h.2.2.congr ek.2.2.symm e₀.2.2.symm).mono hbound⟩

private theorem strip_word_difference {D : Set (ℝ × ℝ)} (w : List Bool)
    {n : ℕ} {f g : ℝ × ℝ → ℝ} {B : ℝ} (h : JetDist n D f g B) (hw : w.length ≤ n)
    {p : ℝ × ℝ} (hp : p ∈ D) : |wordPartial D w f p-wordPartial D w g p| ≤ B := by
  induction w using List.reverseRecOn generalizing n f g with
  | nil => exact h.zero p hp
  | append_singleton w b ih =>
    cases n with
    | zero => simp at hw
    | succ n =>
      have hw' : w.length ≤ n := by simpa using hw
      cases b
      · simpa only [GtCore148.gt22_word_append,wordPartial] using ih h.2.2 hw'
      · simpa only [GtCore148.gt22_word_append,wordPartial] using ih h.2.1 hw'

private theorem strip_word_shift {s δ : ℝ} (hδ : 0 < δ) (w : List Bool)
    {F : ℝ × ℝ → ℝ} (hF : ContDiffOn ℝ w.length F (deltaJ s δ)) :
    EqOn (wordPartial (deltaJ 0 δ) w (shiftField s F))
      (shiftField s (wordPartial (deltaJ s δ) w F)) (deltaJ 0 δ) := by
  induction w generalizing F with
  | nil => intro x hx; rfl
  | cons b w ih =>
    have hF' : ContDiffOn ℝ w.length F (deltaJ s δ) :=
      hF.of_le (by exact_mod_cast w.length.le_succ)
    have hword := Gt10Ck.contDiffOn_wordPartial (uniqueDiffOn_deltaJ s hδ) w 1
      (by simpa only [List.length_cons,Nat.add_comm] using hF)
    have hd := hword.differentiableOn one_ne_zero
    have hU := partialU_shift (s := s) hδ hd
    have hV := partialV_shift (s := s) hδ hd
    rw [sub_self] at hU hV
    have he := ih hF'
    intro x hx
    cases b
    · exact (Calc.partialV_congr he hx).trans (hV hx)
    · exact (Calc.partialU_congr he hx).trans (hU hx)

private theorem strip_nullWord_difference {δ η : ℝ} (hδ : 0 < δ) (hη : 0 ≤ η)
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

private theorem strip_null_shift {s δ : ℝ} (hδ : 0 < δ) (w : List Bool)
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

private theorem strip_translated_uniqueDiff {d δ : ℝ} (hd : 0 < d) (hδ : 0 < δ) :
    UniqueDiffOn ℝ {p : ℝ × ℝ | p.2 ≤ 0 ∧ 0 ≤ p.1+p.2 ∧ p.1+p.2 ≤ δ ∧ p.1 ≤ d} := by
  let S : Set (ℝ × ℝ) := {p | p.2 ≤ 0 ∧ 0 ≤ p.1+p.2 ∧ p.1+p.2 ≤ δ ∧ p.1 ≤ d}
  have hS : Convex ℝ S := by
    intro x hx y hy a b ha hb hab
    rcases hx with ⟨hx1,hx2,hx3,hx4⟩
    rcases hy with ⟨hy1,hy2,hy3,hy4⟩
    change a*x.2+b*y.2 ≤ 0 ∧ 0 ≤ a*x.1+b*y.1+(a*x.2+b*y.2) ∧
      a*x.1+b*y.1+(a*x.2+b*y.2) ≤ δ ∧ a*x.1+b*y.1 ≤ d
    refine ⟨?_,?_,?_,?_⟩
    · nlinarith [mul_nonpos_of_nonneg_of_nonpos ha hx1,mul_nonpos_of_nonneg_of_nonpos hb hy1]
    · nlinarith [mul_nonneg ha hx2,mul_nonneg hb hy2]
    · nlinarith [mul_le_mul_of_nonneg_left hx3 ha,mul_le_mul_of_nonneg_left hy3 hb,congrArg (δ*·) hab]
    · nlinarith [mul_le_mul_of_nonneg_left hx4 ha,mul_le_mul_of_nonneg_left hy4 hb,congrArg (d*·) hab]
  let t := min d δ / 4
  have ht : 0 < t := div_pos (lt_min hd hδ) (by norm_num)
  have htd : 4*t ≤ d := by dsimp [t]; linarith [min_le_left d δ]
  have htδ : 4*t ≤ δ := by dsimp [t]; linarith [min_le_right d δ]
  apply uniqueDiffOn_convex hS
  refine ⟨(2*t,-t),mem_interior_iff_mem_nhds.mpr (Metric.mem_nhds_iff.mpr ⟨t/4,by positivity,?_⟩)⟩
  intro x hx
  have hdist : max |x.1-2*t| |x.2-(-t)| < t/4 := by
    simpa only [Metric.mem_ball,Prod.dist_eq,Real.dist_eq] using hx
  obtain ⟨h1,h2⟩ := max_lt_iff.mp hdist
  exact ⟨by linarith [(abs_lt.mp h2).2],
    by linarith [(abs_lt.mp h1).1,(abs_lt.mp h2).1],
    by linarith [(abs_lt.mp h1).2,(abs_lt.mp h2).2],
    by linarith [(abs_lt.mp h1).2]⟩

/-- Graph node BNC09-06.
The complete translated left part is covered by admissible centre
triangles whose starts have equal offsets from the two seams.
The actual ambient derivative words converge in both coordinate systems
through orders three, two and two for radius, log-lapse and scalar. -/
theorem bnc0906_actual_translated_left_strip_of_bn05
    {q Λ a εa εb ε₂ εStar κ₁ ε₀ d δ : ℝ} {P : ℝ → Prop} {εn : ℕ → ℝ}
    {X : ℝ → ℝ} {Dmax Dv cone initialXi initialV : ℝ → Set (ℝ × ℝ)}
    {Ω r φ Ωv rv φv Ωd rd φd : ℝ → ℝ × ℝ → ℝ}
    (hq : 0 ≤ q) (hΛ : Λ < 0) (ha : |a| < 1)
    (hJ : Icc εa εb ⊆ Ioo 0 (bncFamilyCutoff (eps1 a) ε₂ εStar P))
    (hε₀ : ε₀ ∈ Icc εa εb) (hmem : ∀ k, εn k ∈ Icc εa εb)
    (hl : Tendsto εn atTop (𝓝 ε₀))
    (hδ : 0 < δ) (hw : δ ≤ bncLeftWidth q Λ a εa εb)
    (hd : 0 < d ∧ d < uEps εb-a)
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
    let S : Set (ℝ × ℝ) := {p | p.2 ≤ 0 ∧ 0 ≤ p.1+p.2 ∧ p.1+p.2 ≤ δ ∧ p.1 ≤ d}
    let T := fun ε => deltaJ a (uEps ε-a)
    let z := fun ε (p : ℝ × ℝ) => ((p.1+p.2)/2,uEps ε+(p.2-p.1)/2)
    let τ := fun ε => bnc0906Translate (uEps ε)
    (∀ w : List Bool, w.length ≤ 3 → TendstoUniformlyOn
      (fun k p => wordPartial (T (εn k)) w (pullbackRhoT (r (εn k))) (z (εn k) p))
      (fun p => wordPartial (T ε₀) w (pullbackRhoT (r ε₀)) (z ε₀ p)) atTop S) ∧
    (∀ w : List Bool, w.length ≤ 2 → TendstoUniformlyOn
      (fun k p => wordPartial (T (εn k)) w
        (pullbackRhoT (fun x => Real.log (Ω (εn k) x))) (z (εn k) p))
      (fun p => wordPartial (T ε₀) w (pullbackRhoT (fun x => Real.log (Ω ε₀ x)))
        (z ε₀ p)) atTop S) ∧
    (∀ w : List Bool, w.length ≤ 2 → TendstoUniformlyOn
      (fun k p => wordPartial (T (εn k)) w (pullbackRhoT (φ (εn k))) (z (εn k) p))
      (fun p => wordPartial (T ε₀) w (pullbackRhoT (φ ε₀)) (z ε₀ p)) atTop S) ∧
    (∀ w : List Bool, w.length ≤ 3 → TendstoUniformlyOn
      (fun k => wordPartial S w (r (εn k) ∘ τ (εn k)))
      (wordPartial S w (r ε₀ ∘ τ ε₀)) atTop S) ∧
    (∀ w : List Bool, w.length ≤ 2 → TendstoUniformlyOn
      (fun k => wordPartial S w ((fun x => Real.log (Ω (εn k) x)) ∘ τ (εn k)))
      (wordPartial S w ((fun x => Real.log (Ω ε₀ x)) ∘ τ ε₀)) atTop S) ∧
    (∀ w : List Bool, w.length ≤ 2 → TendstoUniformlyOn
      (fun k => wordPartial S w (φ (εn k) ∘ τ (εn k)))
      (wordPartial S w (φ ε₀ ∘ τ ε₀)) atTop S) := by
  intro S T z τ
  let D := fun ε => Bnc181.bnc04Domain a (uEps ε) (X ε)
  let R := max d δ
  let s := fun ε o => uEps ε+o
  let C := fun ε o => bncSigma Λ (bncCentreDatum q ε) (s ε o) δ
  let F := fun ε o => shiftTriple (s ε o) (C ε o)
  have hR : R ≤ uEps εb-a := max_le hd.2.le (hw.trans (min_le_right _ _))
  have hstart (ε : ℝ) (hε : ε ∈ Icc εa εb) (o : ℝ) (ho : o ∈ Icc (-R) (-δ)) :
      a ≤ s ε o ∧ s ε o+δ ≤ uEps ε := by
    have he := (hJ hε).1
    have hmono := bn01_strictAntiOn.antitoneOn he (he.trans_le hε.2) hε.2
    dsimp [s]
    constructor <;> linarith [ho.1,ho.2]
  have hcover (p : ℝ × ℝ) (hp : p ∈ S) :
      let o := min (-p.1) (-δ)
      o ∈ Icc (-R) (-δ) ∧ ((p.1+p.2)/2,(p.2-p.1)/2-o) ∈ deltaJ 0 δ := by
    rcases hp with ⟨hy,hzero,hwidth,hx⟩
    refine ⟨⟨le_min ?_ ?_,min_le_right _ _⟩,?_⟩
    · linarith [le_max_left d δ]
    · linarith [le_max_right d δ]
    · change 0 ≤ (p.1+p.2)/2 ∧ (p.1+p.2)/2 ≤ δ/2 ∧
        0+(p.1+p.2)/2 ≤ (p.2-p.1)/2-min (-p.1) (-δ) ∧
        (p.2-p.1)/2-min (-p.1) (-δ) ≤ 0+δ-(p.1+p.2)/2
      refine ⟨by linarith,by linarith,?_,?_⟩
      · linarith [min_le_left (-p.1) (-δ)]
      · rcases le_total (-p.1) (-δ) with h | h
        · rw [min_eq_left h]; linarith
        · rw [min_eq_right h]; linarith
  have hSource := fun ε hε o ho =>
    BnChainC.bnc0901B_triangle_all_jets_of_bn05 hq hΛ ha hJ hX
      (let ⟨c₀,hc₀,H⟩ := hBn05; ⟨c₀,hc₀,fun ε hε => (H ε hε).2⟩)
      ε hε (s ε o) δ hδ hw (hstart ε hε o ho).1 (hstart ε hε o ho).2
  have hSol (ε : ℝ) (hε : ε ∈ Icc εa εb) :
      IsDoubleNullSolution 3 Λ (Bnc181.bnc04Domain a (uEps ε) (X ε)) (Ω ε) (r ε) (φ ε) := by
    obtain ⟨_,_,H⟩ := hBn05
    have hm : bncFamilyCutoff (eps1 a) ε₂ εStar P ≤ εStar :=
      (min_le_left _ _).trans (min_le_right _ _)
    exact (H ε ⟨(hJ hε).1,(hJ hε).2.trans_le hm⟩).2.1
  have hMaps (ε : ℝ) (hε : ε ∈ Icc εa εb) :
      MapsTo rhoTInv (T ε) (Bnc181.bnc04Domain a (uEps ε) (X ε)) := by
    intro p hp
    rcases hp with ⟨h0,hρ,hta,htb⟩
    change a ≤ p.2-p.1 ∧ p.2-p.1 ≤ uEps ε ∧ p.2-p.1 ≤ p.2+p.1 ∧ p.2+p.1 ≤ X ε
    have hx := hX ε hε
    constructor
    · linarith
    exact ⟨by linarith,by linarith,by linarith⟩
  have hInv : ContDiff ℝ 3 rhoTInv := by
    rw [← coe_rhoTInvLinear]
    exact rhoTInvLinear.contDiff
  have hReg {ε : ℝ} (hε : ε ∈ Icc εa εb) {Y : ℝ × ℝ → ℝ}
      (hY : ContDiffOn ℝ 3 Y (Bnc181.bnc04Domain a (uEps ε) (X ε))) :
      ContDiffOn ℝ 3 (pullbackRhoT Y) (T ε) := hY.comp hInv.contDiffOn (hMaps ε hε)
  have hr (ε : ℝ) (hε : ε ∈ Icc εa εb) := hReg hε ((hSol ε hε).2.2.2.1.of_le (by norm_num))
  have hφ (ε : ℝ) (hε : ε ∈ Icc εa εb) := hReg hε (hSol ε hε).2.2.2.2.1
  have hΩ (ε : ℝ) (hε : ε ∈ Icc εa εb) := hReg hε
    ((hSol ε hε).2.2.1.log (fun p hp => ((hSol ε hε).2.2.2.2.2.1 p hp).ne'))
  have hEq (ε : ℝ) (hε : ε ∈ Icc εa εb) (o : ℝ) (ho : o ∈ Icc (-R) (-δ))
      {Y G : ℝ × ℝ → ℝ} (w : List Bool)
      (hY : ContDiffOn ℝ w.length (pullbackRhoT Y) (T ε))
      (hne : ∀ v, EqOn (wordPartial (deltaJ (s ε o) δ) v (pullbackRhoT Y))
        (wordPartial (deltaJ (s ε o) δ) v G) (deltaJ (s ε o) δ))
      {p : ℝ × ℝ} (hp : p ∈ deltaJ 0 δ) :
      wordPartial (T ε) w (pullbackRhoT Y) (timeShift (s ε o) p) =
        wordPartial (deltaJ 0 δ) w (shiftField (s ε o) G) p := by
    have hs := hstart ε hε o ho
    have hMap : timeShift (s ε o) p ∈ deltaJ (s ε o) δ :=
      timeShift_maps (s ε o) (s ε o) δ (by simpa only [sub_self] using hp)
    have hsub : deltaJ (s ε o) δ ⊆ T ε := by
      intro x hx
      rcases hx with ⟨h0,hρ,hta,htb⟩
      exact ⟨h0,by linarith [hs.1,hs.2],by linarith [hs.1],by linarith [hs.2]⟩
    have hT := uniqueDiffOn_deltaJ a (show 0 < uEps ε-a by linarith [hs.1,hs.2])
    have hsmall := uniqueDiffOn_deltaJ (s ε o) hδ
    have hY' := hY.mono hsub
    have he := GtCore148.gt22_words_subset hsub hsmall hT w hY hMap
    have hshift := strip_word_shift hδ w hY' hp
    have hcongr : EqOn (shiftField (s ε o) (pullbackRhoT Y)) (shiftField (s ε o) G)
        (deltaJ 0 δ) := by
      intro x hx
      have hx' : timeShift (s ε o) x ∈ deltaJ (s ε o) δ :=
        timeShift_maps (s ε o) (s ε o) δ (by simpa only [sub_self] using hx)
      exact hne [] hx'
    exact he.symm.trans (hshift.symm.trans (BnChainC.bnc0901B_words_congr hcongr w hp))
  have hCanon := bnc0906_left_strip_sigma_uniform hq hΛ ha hJ hε₀ hmem hl hδ hw hR
  have lift {Y : ℝ → ℝ × ℝ → ℝ} {G : ℝ → ℝ → ℝ × ℝ → ℝ} {j : ℕ}
      (hY : ∀ ε ∈ Icc εa εb, ContDiffOn ℝ j (pullbackRhoT (Y ε)) (T ε))
      (hne : ∀ ε ∈ Icc εa εb, ∀ o ∈ Icc (-R) (-δ), ∀ w,
        EqOn (wordPartial (deltaJ (s ε o) δ) w (pullbackRhoT (Y ε)))
          (wordPartial (deltaJ (s ε o) δ) w (G ε o)) (deltaJ (s ε o) δ))
      (hcomp : ∀ η, ∀ k o, TripleDist (deltaJ 0 δ) (F (εn k) o) (F ε₀ o) η →
        JetDist j (deltaJ 0 δ) (shiftField (s (εn k) o) (G (εn k) o))
          (shiftField (s ε₀ o) (G ε₀ o)) η)
      (w : List Bool) (hj : w.length ≤ j) :
      TendstoUniformlyOn (fun k p => wordPartial (T (εn k)) w (pullbackRhoT (Y (εn k))) (z (εn k) p))
        (fun p => wordPartial (T ε₀) w (pullbackRhoT (Y ε₀)) (z ε₀ p)) atTop S := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro η hη
    filter_upwards [hCanon (η/2) (half_pos hη)] with k hk p hp
    let o := min (-p.1) (-δ)
    let v := ((p.1+p.2)/2,(p.2-p.1)/2-o)
    have ho : o ∈ Icc (-R) (-δ) := (hcover p hp).1
    have hv : v ∈ deltaJ 0 δ := (hcover p hp).2
    have hz (ε : ℝ) : timeShift (s ε o) v = z ε p := by
      apply Prod.ext
      · rfl
      · dsimp [timeShift,s,z,v]
        ring
    have he (ε : ℝ) (hε : ε ∈ Icc εa εb) :=
      hEq ε hε o ho w ((hY ε hε).of_le (by exact_mod_cast hj)) (hne ε hε o ho) hv
    have E := strip_word_difference w (hcomp (η/2) k o (hk o ho)) hj hv
    rw [← hz ε₀, ← hz (εn k), he _ hε₀, he _ (hmem k), Real.dist_eq,abs_sub_comm]
    exact E.trans_lt (half_lt_self hη)
  have hRegC (ε : ℝ) (hε : ε ∈ Icc εa εb) (o : ℝ) (ho : o ∈ Icc (-R) (-δ)) :
      ContDiffOn ℝ 3 (F ε o).1 (deltaJ 0 δ) ∧
      ContDiffOn ℝ 2 (F ε o).2.1 (deltaJ 0 δ) ∧
      ContDiffOn ℝ 2 (F ε o).2.2 (deltaJ 0 δ) := by
    have hh := hstart ε hε o ho
    have hw' := hw.trans (min_le_left _ _)
    obtain ⟨hF,hnorm,_⟩ := bnc0901S_datumBounds hq hε hJ ha hδ hh.1
      (by linarith [hh.2,uEps_neg (hJ hε).1])
    have hclass := (bnc0901S_sigma_spec hΛ hδ hw' hF hnorm).1
    have hs := classUJ_shift (s := s ε o) hδ hclass
    rw [sub_self] at hs
    exact ⟨hs.1,hs.2.1,hs.2.2.1⟩
  have liftNull {Y : ℝ → ℝ × ℝ → ℝ} {G : ℝ → ℝ → ℝ × ℝ → ℝ} {j : ℕ}
      (hY : ∀ ε ∈ Icc εa εb, ContDiffOn ℝ j (Y ε) (D ε))
      (hne : ∀ ε ∈ Icc εa εb, ∀ o ∈ Icc (-R) (-δ),
        EqOn (Y ε) (toNullField (G ε o)) (centreTriangle (s ε o) (s ε o+δ)))
      (hG : ∀ ε ∈ Icc εa εb, ∀ o ∈ Icc (-R) (-δ),
        ContDiffOn ℝ j (shiftField (s ε o) (G ε o)) (deltaJ 0 δ))
      (hcomp : ∀ η, ∀ k o, TripleDist (deltaJ 0 δ) (F (εn k) o) (F ε₀ o) η →
        JetDist j (deltaJ 0 δ) (shiftField (s (εn k) o) (G (εn k) o))
          (shiftField (s ε₀ o) (G ε₀ o)) η)
      (w : List Bool) (hj : w.length ≤ j) :
      TendstoUniformlyOn (fun k p => wordPartial (D (εn k)) w (Y (εn k)) (τ (εn k) p))
        (fun p => wordPartial (D ε₀) w (Y ε₀) (τ ε₀ p)) atTop S := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro η hη
    let b := η/(2*(2:ℝ)^w.length)
    have hb : 0 < b := by dsimp [b]; positivity
    filter_upwards [hCanon b hb] with k hk p hp
    let o := min (-p.1) (-δ)
    let v := (-p.1-o,p.2-o)
    have ho : o ∈ Icc (-R) (-δ) := (hcover p hp).1
    have hv : v ∈ centreTriangle 0 (0+δ) := by
      rcases hp with ⟨hy,hzero,hwidth,hx⟩
      change 0 ≤ -p.1-o ∧ -p.1-o ≤ p.2-o ∧ p.2-o ≤ 0+δ
      refine ⟨sub_nonneg.mpr (min_le_left _ _),by linarith,?_⟩
      rcases le_total (-p.1) (-δ) with h | h
      · dsimp [o]; rw [min_eq_left h]; linarith
      · dsimp [o]; rw [min_eq_right h]; linarith
    have he (ε : ℝ) (hε : ε ∈ Icc εa εb) :
        wordPartial (D ε) w (Y ε) (τ ε p) =
          wordPartial (centreTriangle 0 (0+δ)) w (toNullField (shiftField (s ε o) (G ε o))) v := by
      let A := centreTriangle (s ε o) (s ε o+δ)
      let L := fun x : ℝ × ℝ => (s ε o+x.1,s ε o+x.2)
      have hh := hstart ε hε o ho
      have hlim : L v = τ ε p := by ext <;> (dsimp [L,s,v,τ,bnc0906Translate]; ring)
      have hm : MapsTo L (centreTriangle 0 (0+δ)) A := by
        intro x hx
        rcases hx with ⟨h0,h1,h2⟩
        exact ⟨by dsimp [L]; linarith,by dsimp [L]; linarith,by dsimp [L]; linarith⟩
      have hsub : A ⊆ D ε := by
        intro x hx
        rcases hx with ⟨h0,h1,h2⟩
        exact ⟨hh.1.trans h0,h1.trans (h2.trans hh.2),h1,h2.trans (hh.2.trans (hX ε hε))⟩
      have hsmall := uniqueDiffOn_centreTriangle (show s ε o < s ε o+δ by linarith)
      have hD := (hSol ε hε).2.1
      have hYr : ContDiffOn ℝ w.length (Y ε) (D ε) := (hY ε hε).of_le (by exact_mod_cast hj)
      have hcoord (x : ℝ × ℝ) : rhoTMap (L x) = timeShift (s ε o) (rhoTMap x) := by
        ext <;> (dsimp [L,rhoTMap,timeShift]; ring)
      have hcongr : EqOn (fun x => Y ε (L x)) (toNullField (shiftField (s ε o) (G ε o)))
          (centreTriangle 0 (0+δ)) := by
        intro x hx
        simpa only [toNullField,Function.comp_apply,shiftField,hcoord] using hne ε hε o ho (hm hx)
      rw [← hlim]
      exact (GtCore148.gt22_words_subset hsub hsmall hD w hYr (hm hv)).symm.trans
        ((strip_null_shift hδ w (hYr.mono hsub) hv).symm.trans
          (BnChainC.bnc0901B_words_congr hcongr w hv))
    have H := strip_nullWord_difference hδ hb.le (hG _ (hmem k) o ho) (hG _ hε₀ o ho)
      (hcomp b k o (hk o ho)) w hj hv
    rw [he _ hε₀, he _ (hmem k), Real.dist_eq,abs_sub_comm]
    refine H.trans_lt ?_
    dsimp [b]
    have Hpos : 0 < (2:ℝ)^w.length := by positivity
    calc
      (2:ℝ)^w.length * (η/(2*(2:ℝ)^w.length)) = η/2 := by field_simp
      _ < η := half_lt_self hη
  have hMapNull (ε : ℝ) (hε : ε ∈ Icc εa εb) : MapsTo (τ ε) S (D ε) := by
    have he := (hJ hε).1
    have hmono := bn01_strictAntiOn.antitoneOn he (he.trans_le hε.2) hε.2
    intro p hp
    rcases hp with ⟨hy,hzero,hwidth,hx⟩
    change a ≤ uEps ε-p.1 ∧ uEps ε-p.1 ≤ uEps ε ∧
      uEps ε-p.1 ≤ uEps ε+p.2 ∧ uEps ε+p.2 ≤ X ε
    exact ⟨by linarith [hd.2],by linarith,by linarith,by linarith [hX ε hε]⟩
  have toWithin {Y : ℝ → ℝ × ℝ → ℝ} {j : ℕ}
      (hY : ∀ ε ∈ Icc εa εb, ContDiffOn ℝ j (Y ε) (D ε))
      (hwlim : ∀ w : List Bool, w.length ≤ j →
        TendstoUniformlyOn (fun k p => wordPartial (D (εn k)) w (Y (εn k)) (τ (εn k) p))
          (fun p => wordPartial (D ε₀) w (Y ε₀) (τ ε₀ p)) atTop S)
      (w : List Bool) (hj : w.length ≤ j) :
      TendstoUniformlyOn (fun k => wordPartial S w (Y (εn k) ∘ τ (εn k)))
        (wordPartial S w (Y ε₀ ∘ τ ε₀)) atTop S := by
    have hS := strip_translated_uniqueDiff hd.1 hδ
    have eqw (ε : ℝ) (hε : ε ∈ Icc εa εb) :=
      bnc0906_translated_words hS (hSol ε hε).2.1 (hMapNull ε hε) w
        ((hY ε hε).of_le (by exact_mod_cast hj))
    have H := hwlim w hj
    rw [Metric.tendstoUniformlyOn_iff] at H ⊢
    intro η hη
    filter_upwards [H η hη] with k hk p hp
    have h := hk p hp
    rw [Real.dist_eq] at h ⊢
    rw [eqw ε₀ hε₀ hp, eqw (εn k) (hmem k) hp, ← mul_sub, abs_mul, abs_pow]
    simpa using h
  refine ⟨lift hr (fun ε hε o ho => (hSource ε hε o ho).2.2.2.1) (fun _ _ _ H => H.1),
    lift (j := 2) (fun ε hε => (hΩ ε hε).of_le (by norm_num))
      (fun ε hε o ho => (hSource ε hε o ho).2.2.2.2.1) (fun _ _ _ H => H.2.1),
    lift (j := 2) (fun ε hε => (hφ ε hε).of_le (by norm_num))
      (fun ε hε o ho => (hSource ε hε o ho).2.2.2.2.2.1) (fun _ _ _ H => H.2.2),?_,?_,?_⟩
  · have hg (ε : ℝ) (hε : ε ∈ Icc εa εb) : ContDiffOn ℝ 3 (r ε) (D ε) :=
      (hSol ε hε).2.2.2.1.of_le (by norm_num)
    exact toWithin (j := 3) hg (liftNull hg
      (fun ε hε o ho => (hSource ε hε o ho).2.1)
      (fun ε hε o ho => (hRegC ε hε o ho).1) (fun _ _ _ H => H.1))
  · have hg (ε : ℝ) (hε : ε ∈ Icc εa εb) :
        ContDiffOn ℝ 2 (fun x => Real.log (Ω ε x)) (D ε) :=
      ((hSol ε hε).2.2.1.log (fun p hp => ((hSol ε hε).2.2.2.2.2.1 p hp).ne')).of_le
        (by norm_num)
    refine toWithin (j := 2) hg (liftNull hg ?_
      (fun ε hε o ho => (hRegC ε hε o ho).2.1) (fun _ _ _ H => H.2.1))
    intro ε hε o ho x hx
    exact (congrArg Real.log ((hSource ε hε o ho).1 hx)).trans (Real.log_exp _)
  · have hg (ε : ℝ) (hε : ε ∈ Icc εa εb) : ContDiffOn ℝ 2 (φ ε) (D ε) :=
      (hSol ε hε).2.2.2.2.1.of_le (by norm_num)
    exact toWithin (j := 2) hg (liftNull hg
      (fun ε hε o ho => (hSource ε hε o ho).2.2.1)
      (fun ε hε o ho => (hRegC ε hε o ho).2.2) (fun _ _ _ H => H.2.2))

end CriticalCollapse.BnChainD
