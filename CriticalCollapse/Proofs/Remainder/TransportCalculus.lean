module

public import CriticalCollapse.Proofs.Remainder.Mix3
public import CriticalCollapse.Proofs.Trans.H4Commuted
public import CriticalCollapse.Proofs.Ria279.OpenRestrictionSix
public import CriticalCollapse.Proofs.R1fo298.Strip4
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section
namespace CriticalCollapse.Remainder
open Set DoubleNull Phia285 MeasureTheory

/-- R1F-TRANS4 / R1F-INIT (REGION-I-FOURTH L282–306): pointwise
weighted Leibniz estimates through order three. The two scale exponents
are arbitrary; this helper does not assume estimates for a solution. -/
theorem weighted_leibniz {D : Set (ℝ × ℝ)} (hD : UniqueDiffOn ℝ D)
    {f g : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 3 f D) (hg : ContDiffOn ℝ 3 g D)
    {p : ℝ × ℝ} (hp : p ∈ D) {U V A B a b c d : ℝ}
    (hU : 0 < U) (hV : 0 < V) (hVU : V ≤ U) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hF : ∀ i ≤ 3, |((partialV D)^[i] f) p| ≤ A*(U^a*V^(b-(i:ℝ))))
    (hG : ∀ i ≤ 3, |((partialV D)^[i] g) p| ≤ B*(U^c*V^(d-(i:ℝ)))) :
    ∀ i ≤ 3, |((partialV D)^[i] (fun q => f q*g q)) p| ≤
      8*A*B*(U^(a+c)*V^(b+d-(i:ℝ))) := by
  have ht (i j : ℕ) (hi : i ≤ 3) (hj : j ≤ 3) :
      |((partialV D)^[i] f) p*((partialV D)^[j] g) p| ≤
        A*B*(U^(a+c)*V^(b+d-((i+j:ℕ):ℝ))) := by
    apply scale_product hU hV hVU hA hB (hF i hi) (hG j hj)
    · norm_num
    · push_cast; ring_nf
  intro i hi
  interval_cases i
  · have H := ht 0 0 (by omega) (by omega)
    norm_num only [Function.iterate_zero_apply, Nat.cast_zero, Nat.zero_add, sub_zero] at H ⊢
    nlinarith [show 0 ≤ A*B*(U^(a+c)*V^(b+d)) by positivity]
  · have H0 := ht 1 0 (by omega) (by omega)
    have H1 := ht 0 1 (by omega) (by omega)
    simp only [Function.iterate_one, Function.iterate_zero_apply] at H0 H1 ⊢
    rw [Trans.h4c_leib1 hD (by norm_num : 1 ≤ 3) hf hg hp]
    have H := abs_add_le (partialV D f p*g p) (f p*partialV D g p)
    norm_num only [Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero] at H0 H1 ⊢
    nlinarith [show 0 ≤ A*B*(U^(a+c)*V^(b+d-1)) by positivity]
  · have H0 := ht 2 0 (by omega) (by omega)
    have H1 := ht 1 1 (by omega) (by omega)
    have H2 := ht 0 2 (by omega) (by omega)
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply] at H0 H1 H2 ⊢
    rw [Trans.h4c_leib2 hD (by norm_num : 2 ≤ 3) hf hg hp]
    have H : |partialV D (partialV D f) p*g p+
        2*(partialV D f p*partialV D g p)+f p*partialV D (partialV D g) p| ≤
        |partialV D (partialV D f) p*g p|+2*|partialV D f p*partialV D g p|+
          |f p*partialV D (partialV D g) p| := by
      have h0 := abs_add_le (partialV D (partialV D f) p*g p)
        (2*(partialV D f p*partialV D g p))
      have h1 := abs_add_le (partialV D (partialV D f) p*g p+
        2*(partialV D f p*partialV D g p)) (f p*partialV D (partialV D g) p)
      simp only [abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2)] at h0 h1 ⊢
      linarith only [h0,h1]
    norm_num only [Nat.cast_ofNat, Nat.add_zero, Nat.zero_add, Nat.reduceAdd] at H0 H1 H2 ⊢
    nlinarith [show 0 ≤ A*B*(U^(a+c)*V^(b+d-2)) by positivity]
  · have H0 := ht 3 0 (by omega) (by omega)
    have H1 := ht 2 1 (by omega) (by omega)
    have H2 := ht 1 2 (by omega) (by omega)
    have H3 := ht 0 3 (by omega) (by omega)
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply] at H0 H1 H2 H3 ⊢
    rw [Trans.h4c_leib3 hD le_rfl hf hg hp]
    have H : |partialV D (partialV D (partialV D f)) p*g p+
        3*(partialV D (partialV D f) p*partialV D g p)+
        3*(partialV D f p*partialV D (partialV D g) p)+
        f p*partialV D (partialV D (partialV D g)) p| ≤
        |partialV D (partialV D (partialV D f)) p*g p|+
        3*|partialV D (partialV D f) p*partialV D g p|+
        3*|partialV D f p*partialV D (partialV D g) p|+
        |f p*partialV D (partialV D (partialV D g)) p| := by
      have h0 := abs_add_le (partialV D (partialV D (partialV D f)) p*g p)
        (3*(partialV D (partialV D f) p*partialV D g p))
      have h1 := abs_add_le (partialV D (partialV D (partialV D f)) p*g p+
        3*(partialV D (partialV D f) p*partialV D g p))
        (3*(partialV D f p*partialV D (partialV D g) p))
      have h2 := abs_add_le (partialV D (partialV D (partialV D f)) p*g p+
        3*(partialV D (partialV D f) p*partialV D g p)+
        3*(partialV D f p*partialV D (partialV D g) p))
        (f p*partialV D (partialV D (partialV D g)) p)
      simp only [abs_mul, abs_of_pos (by norm_num : (0:ℝ)<3)] at h0 h1 h2 ⊢
      linarith only [h0,h1,h2]
    norm_num only [Nat.cast_ofNat, Nat.add_zero, Nat.zero_add, Nat.reduceAdd] at H0 H1 H2 H3 ⊢
    nlinarith

/-- R1F-TRANS4 localization helper: equality on the domain preserves
all iterated within-domain outgoing derivatives. -/
theorem iterateV_congr {D : Set (ℝ × ℝ)} {f g : ℝ × ℝ → ℝ}
    (he : EqOn f g D) (j : ℕ) : EqOn ((partialV D)^[j] f) ((partialV D)^[j] g) D := by
  induction j with
  | zero => exact he
  | succ j ih =>
    intro p hp
    simp only [Function.iterate_succ_apply']
    exact partialV_congr ih hp

/-- R1F-TRANS4 (REGION-I-FOURTH L283–287): transport on an
off-centre portion of an arbitrary smooth solution domain. -/
theorem transport_offcentre {D : Set (ℝ × ℝ)} {Λ u a v : ℝ}
    {Ω r φ : ℝ × ℝ → ℝ} (hs : IsDoubleNullSolution 5 Λ D Ω r φ)
    (hcl : D ⊆ closure (interior D)) (hr : ∀ p ∈ D, p.1 < p.2 → 0 < r p)
    (hua : u ≤ a) (hav : a < v) (hmap : ∀ x ∈ Icc u a, (x,v) ∈ D) :
    ((partialV D)^[3] (fun p => Real.sqrt (r p)*partialV D φ p)) (u,v) =
      ((partialV D)^[3] (fun p => Real.sqrt (r p)*partialV D φ p)) (a,v)+
        ∫ x in u..a, ((partialV D)^[3]
          (fun p => partialV D r p*partialU D φ p/(2*Real.sqrt (r p)))) (x,v) := by
  let O := {p : ℝ × ℝ | p.1 < p.2}
  let E := D ∩ O
  have hO : IsOpen O := isOpen_lt continuous_fst continuous_snd
  have hE : UniqueDiffOn ℝ E := hs.2.1.inter hO
  have hse := Model2.isDoubleNullSolution_mono hs (show E ⊆ D from inter_subset_left) hE
  have hpos : ∀ p ∈ E, 0 < r p := fun p hp => hr p hp.1 hp.2
  have hCE := Ria279.closureInterior_inter_open6 hO hcl
  let F := fun p => Real.sqrt (r p)*partialV E φ p
  let S := fun p => partialV E r p*partialU E φ p/(2*Real.sqrt (r p))
  have hR : ContDiffOn ℝ 4 r E := hse.2.2.2.1.of_le (by norm_num)
  have hφ : ContDiffOn ℝ 5 φ E := hse.2.2.2.2.1
  have hroot := hR.sqrt (fun p hp => (hpos p hp).ne')
  have hF : ContDiffOn ℝ 4 F E := hroot.mul (Calc.contDiffOn_partialV hE hφ)
  have hS : ContDiffOn ℝ 3 S E :=
    ((Calc.contDiffOn_partialV hE hR).mul
      (Calc.contDiffOn_partialU hE (hφ.of_le (by norm_num)))).div
      (contDiffOn_const.mul (hroot.of_le (by norm_num)))
      (fun p hp => mul_ne_zero two_ne_zero (Real.sqrt_pos.mpr (hpos p hp)).ne')
  have hF1 := Calc.contDiffOn_iterate_partialV hE 3 1 hF
  have hS0 := Calc.contDiffOn_iterate_partialV hE 3 0 hS
  have hmapE : ∀ x ∈ Icc u a, (x,v) ∈ E :=
    fun x hx => ⟨hmap x hx, hx.2.trans_lt hav⟩
  have hFc := hF1.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn hmapE
  have hSc := hS0.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn hmapE
  have hd : ∀ x ∈ Ioo u a,
      HasDerivAt (fun x => ((partialV E)^[3] F) (x,v)) (-((partialV E)^[3] S) (x,v)) x := by
    intro x hx
    have hline : HasDerivWithinAt (fun t : ℝ => (t,v)) (1,0) (Icc u a) x :=
      (hasDerivWithinAt_id x _).prodMk (hasDerivWithinAt_const x _ v)
    have hh := (hF1.differentiableOn one_ne_zero (x,v)
      (hmapE x ⟨hx.1.le,hx.2.le⟩)).hasFDerivWithinAt.comp_hasDerivWithinAt x hline hmapE
    change HasDerivWithinAt _ (partialU E ((partialV E)^[3] F) (x,v)) _ _ at hh
    rw [Trans.h4Trans_commuted hse le_rfl hpos hCE (hmapE x ⟨hx.1.le,hx.2.le⟩)] at hh
    exact hh.hasDerivAt (Icc_mem_nhds hx.1 hx.2)
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hua hFc hd
    (hSc.neg.intervalIntegrable_of_Icc hua)
  rw [intervalIntegral.integral_neg] at hi
  have eF : EqOn F (fun p => Real.sqrt (r p)*partialV D φ p) E := by
    intro p hp
    dsimp [F]
    rw [(Ria279.partials_inter_open6 hO hp.2 φ).2]
  have eS : EqOn S (fun p => partialV D r p*partialU D φ p/(2*Real.sqrt (r p))) E := by
    intro p hp
    dsimp [S]
    rw [(Ria279.partials_inter_open6 hO hp.2 r).2,
      (Ria279.partials_inter_open6 hO hp.2 φ).1]
  have eF3 (x) (hx : x ∈ Icc u a) : ((partialV E)^[3] F) (x,v) =
      ((partialV D)^[3] (fun p => Real.sqrt (r p)*partialV D φ p)) (x,v) := by
    rw [iterateV_congr eF 3 (hmapE x hx)]
    exact Ria279.iteratedV_inter_open6 hO _ 3 (hmapE x hx)
  have eS3 (x) (hx : x ∈ Icc u a) : ((partialV E)^[3] S) (x,v) =
      ((partialV D)^[3] (fun p => partialV D r p*partialU D φ p/(2*Real.sqrt (r p)))) (x,v) := by
    rw [iterateV_congr eS 3 (hmapE x hx)]
    exact Ria279.iteratedV_inter_open6 hO _ 3 (hmapE x hx)
  simp only [Function.comp_apply, id_eq] at hi
  rw [eF3 u ⟨le_rfl,hua⟩, eF3 a ⟨hua,le_rfl⟩] at hi
  have ei : (∫ x in u..a, ((partialV E)^[3] S) (x,v)) =
      ∫ x in u..a, ((partialV D)^[3]
        (fun p => partialV D r p*partialU D φ p/(2*Real.sqrt (r p)))) (x,v) := by
    apply intervalIntegral.integral_congr
    intro x hx
    have hx1 : x ∈ Icc u a := by simpa only [uIcc_of_le hua] using hx
    exact eS3 x hx1
  rw [ei] at hi
  linarith only [hi]

end CriticalCollapse.Remainder
