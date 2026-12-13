module

public import CriticalCollapse.Proofs.Gcc258.BncRoot
public import CriticalCollapse.Proofs.Core239.IntervalTranslation
public import CriticalCollapse.Proofs.Core239.Translation
public import CriticalCollapse.Proofs.GtCore148.HigherWords
public import CriticalCollapse.Proofs.BnChainC.SourceStrip

@[expose] public section

set_option autoImplicit false

namespace CriticalCollapse.BnChainD

open Set Filter Topology Elem Loc4 GtCt14 Gcc258 Bnc238 Core239 SmallSet2.Unique CentreExt Loc4b GGGou2

/-- Graph node BNC09-06.
The prescribed logarithmic centre data, with the centre triangle's
right endpoint moved to the origin, converge in the closed-interval
C2 norm tested by GT-CT-14. -/
theorem bnc0906_shifted_centre_norm {q εa εb ε₀ δ : ℝ} {εn : ℕ → ℝ}
    (hεa : 0 < εa) (hε₀ : ε₀ ∈ Icc εa εb) (hδ : 0 < δ)
    (hmem : ∀ k, εn k ∈ Icc εa εb) (hl : Tendsto εn atTop (𝓝 ε₀)) :
    let F := fun ε t => bncCentreDatum q ε (uEps ε-δ+t)
    Tendsto (fun k => fC2Norm 0 δ (fun t => F (εn k) t-F ε₀ t)) atTop (𝓝 0) := by
  let s := fun ε => uEps ε-δ
  let F := fun ε t => bncCentreDatum q ε (s ε+t)
  let J := Icc εa εb
  let I := Icc (0 : ℝ) δ
  let K := J ×ˢ I
  have hu : ContinuousOn uEps J := bn01_continuousOn.mono (fun _ hp => hεa.trans_le hp.1)
  have ht : ContinuousOn (fun p : ℝ × ℝ => s p.1+p.2) K :=
    ((hu.comp continuousOn_fst fun _ hp => hp.1).sub continuousOn_const).add continuousOn_snd
  have hn (p : ℝ × ℝ) (hp : p ∈ K) : s p.1+p.2 < 0 := by
    dsimp [s]
    linarith [uEps_neg (hεa.trans_le hp.1.1),hp.2.2]
  let Q := fun ε => (1-ε)*q
  have hq : ContinuousOn (fun p : ℝ × ℝ => Q p.1) K :=
    (continuousOn_const.sub continuousOn_fst).mul continuousOn_const
  let G := fun (j : ℕ) (p : ℝ × ℝ) => match j with
    | 0 => -Q p.1 * Real.log (-(s p.1+p.2))
    | 1 => -Q p.1 / (s p.1+p.2)
    | _ => Q p.1 / (s p.1+p.2)^2
  have hG (j : ℕ) (hj : j ≤ 2) : ContinuousOn (G j) K := by
    interval_cases j
    · exact hq.neg.mul (ht.neg.log (fun p hp => (neg_pos.mpr (hn p hp)).ne'))
    · exact hq.neg.div ht (fun p hp => (hn p hp).ne)
    · exact hq.div (ht.pow 2) (fun p hp => pow_ne_zero _ (hn p hp).ne)
  have hjet (ε : ℝ) (hε : ε ∈ J) (j : ℕ) (hj : j ≤ 2) (t : ℝ) (ht : t ∈ I) :
      iteratedDerivWithin j (F ε) I t = G j (ε,t) := by
    rw [interval_deriv_shift]
    have hneg : s ε+δ < 0 := by dsimp [s]; linarith [uEps_neg (hεa.trans_le hε.1)]
    have hpoint : s ε+t ∈ Icc (s ε) (s ε+δ) :=
      ⟨by linarith [ht.1],by linarith [ht.2]⟩
    have Hj := bnc0901S_logJets (q := Q ε) hδ hneg j (by omega) hpoint
    interval_cases j <;> exact Hj
  have hreg (ε : ℝ) (hε : ε ∈ J) : ContDiffOn ℝ 2 (F ε) I := by
    exact contDiffOn_const.mul ((contDiffOn_const.add contDiffOn_id).neg.log
      (fun t ht => (neg_pos.mpr (hn (ε,t) ⟨hε,ht⟩)).ne'))
  have hUniform (j : ℕ) (hj : j ≤ 2) : TendstoUniformlyOn
      (fun k t => G j (εn k,t)) (fun t => G j (ε₀,t)) atTop I := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro η hη
    have hC := (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous (hG j hj)
    obtain ⟨ρ,hρ,hclose⟩ := Metric.uniformContinuousOn_iff.mp hC η hη
    filter_upwards [Metric.tendsto_nhds.mp hl ρ hρ] with k hk t ht
    exact hclose _ ⟨hε₀,ht⟩ _ ⟨hmem k,ht⟩ (by simpa [Prod.dist_eq,dist_comm] using hk)
  rw [Metric.tendsto_nhds]
  intro η hη
  have h0 := Metric.tendstoUniformlyOn_iff.mp (hUniform 0 (by omega)) (η/2) (half_pos hη)
  have h1 := Metric.tendstoUniformlyOn_iff.mp (hUniform 1 (by omega)) (η/2) (half_pos hη)
  have h2 := Metric.tendstoUniformlyOn_iff.mp (hUniform 2 (by omega)) (η/2) (half_pos hη)
  filter_upwards [h0,h1,h2] with k hk0 hk1 hk2
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (fC2Norm_nonneg _ _ _)]
  refine (fC2Norm_le_of_pointwise (half_pos hη).le ?_).trans_lt (half_lt_self hη)
  intro j hj t ht
  simp only [zero_add] at ht
  simp only [zero_add]
  change |iteratedDerivWithin j (F (εn k) - F ε₀) I t| ≤ η/2
  rw [iteratedDerivWithin_sub ht (uniqueDiffOn_Icc hδ)
    (((hreg _ (hmem k)).of_le (by exact_mod_cast hj)) t ht)
    (((hreg _ hε₀).of_le (by exact_mod_cast hj)) t ht),hjet _ (hmem k) j hj t ht,hjet _ hε₀ j hj t ht]
  have h (j : ℕ) (H : dist (G j (ε₀,t)) (G j (εn k,t)) < η/2) :
      |G j (εn k,t)-G j (ε₀,t)| ≤ η/2 := by simpa [Real.dist_eq,abs_sub_comm] using H.le
  interval_cases j
  · exact h 0 (hk0 t ht)
  · exact h 1 (hk1 t ht)
  · exact h 2 (hk2 t ht)

/-- A common bound tending to zero gives uniform convergence of the closed-carrier jets. -/
private theorem jetLimit_of_dist {D : Set (ℝ × ℝ)} {A : ℕ → ℝ}
    (hA : Tendsto A atTop (𝓝 0)) :
    ∀ (j : ℕ) {fn : ℕ → ℝ × ℝ → ℝ} {f : ℝ × ℝ → ℝ},
      (∀ k, JetDist j D (fn k) f (A k)) → UniformJetLimit j D fn f := by
  have h₀ {fn : ℕ → ℝ × ℝ → ℝ} {f : ℝ × ℝ → ℝ}
      (h : ∀ k, ∀ p ∈ D, |fn k p-f p| ≤ A k) : TendstoUniformlyOn fn f atTop D := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro η hη
    filter_upwards [hA.eventually (gt_mem_nhds hη)] with k hk p hp
    rw [Real.dist_eq,abs_sub_comm]
    exact (h k p hp).trans_lt hk
  intro j
  induction j with
  | zero =>
    intro fn f h
    exact h₀ fun k => (h k).zero
  | succ j ih =>
    intro fn f h
    exact ⟨h₀ (fun k => (h k).1),ih (fun k => (h k).2.1),ih (fun k => (h k).2.2)⟩

private theorem leftTriangle_word_eq_fold (D : Set (ℝ × ℝ))
    (w : List Bool) (f : ℝ × ℝ → ℝ) :
    wordPartial D w f = w.foldr (fun b g => pd D b g) f := by
  induction w with
  | nil => rfl
  | cons b w ih => cases b <;> simp [wordPartial,pd,ih]

/-- The landed null-coordinate word bound applies to differences on the closed triangle. -/
private theorem null_jetDist {δ A : ℝ} (hδ : 0 < δ) (hA : 0 ≤ A) {j : ℕ}
    {f g : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ j f (deltaJ 0 δ))
    (hg : ContDiffOn ℝ j g (deltaJ 0 δ)) (h : JetDist j (deltaJ 0 δ) f g A) :
    JetDist j (centreTriangle 0 (0+δ)) (toNullField f) (toNullField g) (2^j*A) := by
  let D := deltaJ 0 δ
  let T := centreTriangle 0 (0+δ)
  have hT := uniqueDiffOn_centreTriangle (by linarith : (0 : ℝ) < 0+δ)
  have hs := jetDist_sub (uniqueDiffOn_deltaJ 0 hδ) hf hg h
  apply jetDist_of_sub hT (gtCt14Uniqueness_nullRegular hf) (gtCt14Uniqueness_nullRegular hg)
  apply GtCore148.gt22_jetDist_of_words j
  intro w hw p hp
  have hdiff : ContDiffOn ℝ w.length (fun x => f x-g x) D :=
    (hf.sub hg).of_le (by exact_mod_cast hw)
  have hword (d : Fin w.length → Bool) (x : ℝ × ℝ) (hx : x ∈ D) :
      |((List.ofFn d).foldr (fun b F => pd D b F) (fun x => f x-g x)) x| ≤ A := by
    have H := GtCore148.gt22_words_of_jetDist (List.ofFn d) hs (by simpa using hw) x hx
    simpa only [leftTriangle_word_eq_fold] using H
  have hb := bnc0901S_null_word_bound hδ hA w.length hdiff hword w.get p hp
  rw [List.ofFn_get,← leftTriangle_word_eq_fold] at hb
  have hm : (2 : ℝ)^w.length*A ≤ 2^j*A :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hw) hA
  exact (show |wordPartial T w (fun x => toNullField f x-toNullField g x) p| ≤ _ from hb).trans hm

/-- Graph node BNC09-06.
The canonical triangles with right endpoint at the moving centre have
uniformly convergent normalized radius, log-lapse and scalar jets,
in radial-time and null coordinates.
Both the datum estimates and the solution comparison come from the
landed centre results, using the same source width and free radius. -/
theorem bnc0906_shifted_sigma_convergence
    {q Λ uIn εa εb ε₂ εStar ε₀ δ : ℝ} {P : ℝ → Prop} {εn : ℕ → ℝ}
    (hq : 0 ≤ q) (hΛ : Λ < 0) (huIn : |uIn| < 1)
    (hJ : Icc εa εb ⊆ Ioo 0 (bncFamilyCutoff (eps1 uIn) ε₂ εStar P))
    (hε₀ : ε₀ ∈ Icc εa εb) (hmem : ∀ k, εn k ∈ Icc εa εb)
    (hl : Tendsto εn atTop (𝓝 ε₀))
    (hδ : 0 < δ) (hw : δ ≤ bncLeftWidth q Λ uIn εa εb) :
    let X := fun ε => shiftTriple (uEps ε-δ) (bncSigma Λ (bncCentreDatum q ε) (uEps ε-δ) δ)
    let Y := fun ε => (toNullField (X ε).1, toNullField (X ε).2.1, toNullField (X ε).2.2)
    TripleJetLimit (deltaJ 0 δ) (fun k => X (εn k)) (X ε₀) ∧
    TripleJetLimit (centreTriangle 0 (0+δ)) (fun k => Y (εn k)) (Y ε₀) := by
  let M := bncFamilyRadius q Λ εa
  let s := fun ε => uEps ε-δ
  let F := fun ε t => bncCentreDatum q ε (s ε+t)
  let X := fun ε => shiftTriple (s ε) (bncSigma Λ (bncCentreDatum q ε) (s ε) δ)
  have hεa := (bnc0901S_compact_upper (hε₀.1.trans hε₀.2) hJ).1
  have hw' : δ ≤ delta14' M := hw.trans (min_le_left _ _)
  have hM : 4*(1+|Λ|) ≤ M := by dsimp [M,bncFamilyRadius]; nlinarith [sq_nonneg (bncA2 q εa)]
  obtain ⟨_,_,hGT⟩ := GtCt14e.gtCt14 Λ hΛ M hM
  have hδ14 : δ ≤ delta14 M := hw'.trans (min_le_left _ _)
  obtain ⟨S,hSol,_⟩ := hGT 0 δ hδ hδ14
  have hfamily (ε : ℝ) (hε : ε ∈ Icc εa εb) :
      ContDiffOn ℝ 2 (F ε) (Icc 0 (0+δ)) ∧
      4*(1+|Λ|+fC2Norm 0 δ (F ε)^2) ≤ M ∧ X ε ∈ classUJ Λ (F ε) 0 δ := by
    have hεpos := (hJ hε).1
    have hmono := bn01_strictAntiOn.antitoneOn hεpos (hεpos.trans_le hε.2) hε.2
    have hs : uIn ≤ s ε := by
      dsimp [s]
      linarith [hw.trans (min_le_right (delta14' M) (uEps εb-uIn))]
    obtain ⟨hF,hnorm,_⟩ := bnc0901S_datumBounds hq hε hJ huIn hδ hs
      (by dsimp [s]; linarith [uEps_neg hεpos])
    have hmap : MapsTo (fun t : ℝ => s ε+t) (Icc 0 δ) (Icc (s ε) (s ε+δ)) :=
      fun _ ht => ⟨by linarith [ht.1],by linarith [ht.2]⟩
    refine ⟨?_,?_,?_⟩
    · rw [zero_add]
      change ContDiffOn ℝ 2 (bncCentreDatum q ε ∘ (fun t : ℝ => s ε+t)) (Icc 0 δ)
      exact (hF.comp (contDiffOn_const.add contDiffOn_id) hmap).of_le (by norm_num)
    · change 4*(1+|Λ|+fC2Norm 0 δ (fun t => bncCentreDatum q ε (s ε+t))^2) ≤ M
      rw [fC2Norm_shift]
      dsimp [M,bncFamilyRadius]
      linarith [pow_le_pow_left₀ (fC2Norm_nonneg _ _ _) hnorm 2]
    · simpa only [sub_self] using classUJ_shift (s := s ε) hδ
        (bnc0901S_sigma_spec hΛ hδ hw' hF hnorm).1
  have hS (ε : ℝ) (hε : ε ∈ Icc εa εb) :=
    hSol (F ε) (hfamily ε hε).1 (hfamily ε hε).2.1
  let A := fun k => 2 * (2*M+1) * fC2Norm 0 δ (fun t => F (εn k) t-F ε₀ t)
  have hA : Tendsto A atTop (𝓝 0) := by
    simpa only [A,mul_zero] using
      (bnc0906_shifted_centre_norm (q := q) hεa hε₀ hδ hmem hl).const_mul (2 * (2*M+1))
  have hdist (k : ℕ) : TripleDist (deltaJ 0 δ) (X (εn k)) (X ε₀) (A k) := by
    have hk := hmem k
    have hSk := hS _ hk
    have hS₀ := hS _ hε₀
    have h := gtCt14_fixedPoint_lipschitz hδ hδ14 (hfamily _ hk).1 (hfamily _ hε₀).1
      (hfamily _ hk).2.1 (hfamily _ hε₀).2.1 hSk.1 hS₀.1 hSk.2.1 hS₀.2.1
    have ek := hSk.2.2.2.1 _ (hfamily _ hk).2.2
    have e₀ := hS₀.2.2.2.1 _ (hfamily _ hε₀).2.2
    exact ⟨h.1.congr ek.1.symm e₀.1.symm,h.2.1.congr ek.2.1.symm e₀.2.1.symm,
      h.2.2.congr ek.2.2.symm e₀.2.2.symm⟩
  refine ⟨⟨jetLimit_of_dist hA 3 (fun k => (hdist k).1),
    jetLimit_of_dist hA 2 (fun k => (hdist k).2.1),
    jetLimit_of_dist hA 2 (fun k => (hdist k).2.2)⟩,?_⟩
  have hAn (j : ℕ) : Tendsto (fun k => (2:ℝ)^j*A k) atTop (𝓝 0) := by
    simpa only [mul_zero] using hA.const_mul ((2:ℝ)^j)
  have hnonneg (k : ℕ) : 0 ≤ A k :=
    mul_nonneg (by dsimp [M,bncFamilyRadius]; positivity) (fC2Norm_nonneg _ _ _)
  have h0 := (hfamily _ hε₀).2.2
  exact ⟨jetLimit_of_dist (hAn 3) 3 (fun k =>
      null_jetDist hδ (hnonneg k) (hfamily _ (hmem k)).2.2.1 h0.1 (hdist k).1),
    jetLimit_of_dist (hAn 2) 2 (fun k =>
      null_jetDist hδ (hnonneg k) (hfamily _ (hmem k)).2.2.2.1 h0.2.1 (hdist k).2.1),
    jetLimit_of_dist (hAn 2) 2 (fun k =>
      null_jetDist hδ (hnonneg k) (hfamily _ (hmem k)).2.2.2.2.1 h0.2.2.1 (hdist k).2.2)⟩

/-- Transfer uniform jets using equality on their closed carrier. -/
private theorem leftTriangle_jetLimit_congr {D : Set (ℝ × ℝ)} {fn gn : ℕ → ℝ × ℝ → ℝ}
    {f g : ℝ × ℝ → ℝ} (hn : ∀ k, EqOn (fn k) (gn k) D) (h : EqOn f g D)
    (j : ℕ) (hl : UniformJetLimit j D fn f) : UniformJetLimit j D gn g := by
  induction j generalizing fn gn f g with
  | zero => exact (hl.tendsto.congr (Eventually.of_forall hn)).congr_right h
  | succ j ih =>
    refine ⟨(hl.tendsto.congr (Eventually.of_forall hn)).congr_right h,?_,?_⟩
    · exact ih (fun k _ hp => Calc.partialU_congr (hn k) hp)
        (fun _ hp => Calc.partialU_congr h hp) hl.2.1
    · exact ih (fun k _ hp => Calc.partialV_congr (hn k) hp)
        (fun _ hp => Calc.partialV_congr h hp) hl.2.2

/-- Graph node BNC09-06.
On the normalized closed triangle ending at the moving seam, the actual
backward fields converge with the claimed derivative orders. The complete
BN-05 input gives the source BNC09-01B identification at the prescribed
width, and the landed centre comparison gives the limit. -/
theorem bnc0906_actual_shifted_left_triangle_of_bn05
    {q Λ a εa εb ε₂ εStar κ₁ ε₀ : ℝ} {P : ℝ → Prop} {εn : ℕ → ℝ} {X : ℝ → ℝ}
    {Dmax Dv cone initialXi initialV : ℝ → Set (ℝ × ℝ)}
    {Ω r φ Ωv rv φv Ωd rd φd : ℝ → ℝ × ℝ → ℝ}
    (hq : 0 ≤ q) (hΛ : Λ < 0) (ha : a < 0) (ha1 : |a| < 1)
    (hJ : Icc εa εb ⊆ Ioo 0 (bncFamilyCutoff (eps1 a) ε₂ εStar P))
    (hε₀ : ε₀ ∈ Icc εa εb) (hmem : ∀ k, εn k ∈ Icc εa εb)
    (hl : Tendsto εn atTop (𝓝 ε₀))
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
    let δ := bncLeftWidth q Λ a εa εb
    let s := fun ε => uEps ε-δ
    let B := fun ε =>
      (fun p : ℝ × ℝ => r ε (s ε+p.1,s ε+p.2),
       fun p : ℝ × ℝ => Real.log (Ω ε (s ε+p.1,s ε+p.2)),
       fun p : ℝ × ℝ => φ ε (s ε+p.1,s ε+p.2))
    TripleJetLimit (centreTriangle 0 (0+δ)) (fun k => B (εn k)) (B ε₀) := by
  intro δ s B
  have hSub := BnChainC.bnc0901B_source_export hq hΛ (hε₀.1.trans hε₀.2) ha ha1 hJ hX (by
    obtain ⟨c₀,hc₀,h⟩ := hBn05
    exact ⟨c₀,hc₀,fun ε hε => (h ε hε).2⟩)
  have hδ : 0 < δ := hSub.1
  let C := fun ε => bncSigma Λ (bncCentreDatum q ε) (s ε) δ
  let Y := fun ε : ℝ => (toNullField (shiftField (s ε) (C ε).1),
    toNullField (shiftField (s ε) (C ε).2.1),toNullField (shiftField (s ε) (C ε).2.2))
  let T := centreTriangle 0 (0+δ)
  have hεa := (bnc0901S_compact_upper (hε₀.1.trans hε₀.2) hJ).1
  have he (ε : ℝ) (hε : ε ∈ Icc εa εb) :
      EqOn (Y ε).1 (B ε).1 T ∧ EqOn (Y ε).2.1 (B ε).2.1 T ∧ EqOn (Y ε).2.2 (B ε).2.2 T := by
    have hεpos := hεa.trans_le hε.1
    have hmono := bn01_strictAntiOn.antitoneOn hεpos (hεpos.trans_le hε.2) hε.2
    have hs : a ≤ s ε := by
      have hwidth : δ ≤ uEps εb-a := min_le_right _ _
      dsimp only [s]
      linarith
    have htop : s ε + δ = uEps ε := by dsimp [s]; ring
    obtain ⟨hΩ,hr,hφ,_,_,_⟩ := (hSub.2 ε hε).1 (s ε) hs htop.le
    have hMap (p : ℝ × ℝ) (hp : p ∈ T) :
        (s ε+p.1,s ε+p.2) ∈ centreTriangle (s ε) (s ε+δ) := by
      rcases hp with ⟨h1,h2,h3⟩
      have h3' : p.2 ≤ δ := by simpa only [zero_add] using h3
      exact ⟨by linarith,by linarith,by linarith⟩
    have hcoord (p : ℝ × ℝ) :
        rhoTMap (s ε+p.1,s ε+p.2) = timeShift (s ε) (rhoTMap p) := by
      simp only [rhoTMap,timeShift,Prod.mk.injEq]
      constructor <;> ring
    refine ⟨?_,?_,?_⟩
    · intro p hp
      have H := hr (hMap p hp)
      simpa only [B,Y,C,toNullField,Function.comp_apply,shiftField,hcoord] using H.symm
    · intro p hp
      have H := congrArg Real.log (hΩ (hMap p hp))
      simpa only [B,Y,C,Real.log_exp,toNullField,Function.comp_apply,shiftField,hcoord] using H.symm
    · intro p hp
      have H := hφ (hMap p hp)
      simpa only [B,Y,C,toNullField,Function.comp_apply,shiftField,hcoord] using H.symm
  have hCanon : TripleJetLimit T (fun k => Y (εn k)) (Y ε₀) :=
    (bnc0906_shifted_sigma_convergence hq hΛ ha1 hJ hε₀ hmem hl hδ le_rfl).2
  exact ⟨leftTriangle_jetLimit_congr (fun k => (he _ (hmem k)).1) (he _ hε₀).1 3 hCanon.1,
    leftTriangle_jetLimit_congr (fun k => (he _ (hmem k)).2.1) (he _ hε₀).2.1 2 hCanon.2.1,
    leftTriangle_jetLimit_congr (fun k => (he _ (hmem k)).2.2) (he _ hε₀).2.2 2 hCanon.2.2⟩

end CriticalCollapse.BnChainD
