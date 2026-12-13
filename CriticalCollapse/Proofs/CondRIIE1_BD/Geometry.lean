module

public import CriticalCollapse.Proofs.MiscBGB.FirstStripPhysicalDomain
public import CriticalCollapse.Proofs.EpsChainB.FirstStripWeights
public import CriticalCollapse.Proofs.EpsChainB.NegativePowerChart
public import CriticalCollapse.Proofs.RiiEps.FirstStripSourceWidth
public import CriticalCollapse.Proofs.RiiEps.FirstStripPerturbedScalarSize
public import CriticalCollapse.Proofs.RiiOwnerB.ChartSourceBounds
public import CriticalCollapse.Proofs.B0ChainB.PaperChart
public import CriticalCollapse.Proofs.O2Chain.ChartConversion

@[expose] public section

namespace CriticalCollapse.Cond

open Set B0 Elem NCData O2Chain Rrx294

set_option autoImplicit false

namespace BondiDifference

theorem strip_geometry (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0) :
    ∃ K ≥ 1, ∃ H ≥ 0, ∃ U > 0, U ≤ 1 / 2 ∧
    ∀ uIn ∈ Ico (-U) 0, ∀ ε ∈ Ioo 0 (min (1 / 16) (eps1 uIn)),
    let c := b0c n
    let S := RrChainC.firstStrip c Λ uIn ε
    let T := EpsChainB.firstStripV n c Λ uIn ε
    let inv := fun z : ℝ × ℝ => (z.1, b0vOfV n z.2)
    S ⊆ b0D uIn ∧ UniqueDiffOn ℝ S ∧ S ⊆ closure (interior S) ∧
    UniqueDiffOn ℝ T ∧ MapsTo inv T S ∧ (∀ z ∈ T, z.2 < 0) ∧
    ∀ p ∈ S, p.2 < 0 ∧ toUV n p ∈ T ∧ inv (toUV n p) = p ∧
      0 < |p.1| ∧ |p.1| ≤ 1 ∧ 0 < |b0Vchart n p.2| ∧ |b0Vchart n p.2| ≤ 1 ∧
      |b0Vchart n p.2| ≤ K * |p.1|^((c^2+2)/(2*(n:ℝ))) ∧
      ε * (1 + Real.log (1 / |b0Vchart n p.2|)) ≤ H := by
  have hn1 : 1 ≤ n := by omega
  let c := b0c n
  have hc : c^2 = 1-1/(2*(n:ℝ)) := b0Par_c_sq n hn
  obtain ⟨K,hK,U₁,hU₁,_,hwidth⟩ := RiiEps.first_strip_source_width n hn hΛ
  obtain ⟨U₂,hU₂,hphys⟩ := o2C2w_stripGeometry n hn c Λ hΛ hc
  let U := min (1/2) (min U₁ U₂)
  let H := 1 + (3*Real.log 4+2*|Real.log (|Λ|)|+3*Real.log 2)
  have hH : 0 ≤ H := by dsimp [H]; positivity
  refine ⟨K,hK,H,hH,U,lt_min (by norm_num) (lt_min hU₁ hU₂),min_le_left _ _,?_⟩
  intro uIn huIn ε hε c' S T inv
  have hu₁ : uIn ∈ Ico (-U₁) 0 :=
    ⟨(neg_le_neg ((min_le_right _ _).trans (min_le_left _ _))).trans huIn.1, huIn.2⟩
  have hu₂ : uIn ∈ Ico (-U₂) 0 :=
    ⟨(neg_le_neg ((min_le_right _ _).trans (min_le_right _ _))).trans huIn.1, huIn.2⟩
  have huSmall : -1 < uIn := by linarith [huIn.1, min_le_left (1/2 : ℝ) (min U₁ U₂)]
  have hε16 := hε.2.trans_le (min_le_left _ _)
  have hε1 : ε < 1 := hε16.trans (by norm_num)
  have hcut := ((bn01_between_iff huIn.2 huSmall hε.1).2
    (hε.2.trans_le (min_le_right _ _))).1
  have hce : cEps c ε ≠ 0 := (mul_pos (sub_pos.mpr hε1) (b0Par_c_pos n hn)).ne'
  obtain ⟨hS,hcl,_⟩ := MiscBGB.firstStrip_physical_integral_domain hΛ hε.1 hce hcut
  have hT : T = toUV n '' S := rfl
  have hSource : RiiEps.firstStripSourceDomain n Λ uIn ε = T :=
    RiiEps.first_strip_source_eq_image hn1 hΛ
  have hphysical : ∀ p ∈ S, p.2 < 0 ∧ |p.2| ≤ |p.1| := by
    intro p hp
    have hp' : p ∈ O2Chain.firstStrip c Λ uIn ε :=
      ⟨hp.1.1,hp.1.2.1.trans_lt (uEps_neg hε.1),
        by simpa only [Eps290.vCurveEps_eq_vCurve, cEps] using hp.1.2.2.1,
        by simpa only [epsilonSeam, Eps290.vCurveEps_eq_vCurve, cEps] using hp.2⟩
    have hg := hphys uIn hu₂ ε ⟨hε.1,hε16.le.trans (by norm_num)⟩ p hp'
    exact ⟨hg.2.1,hg.2.2.1⟩
  have hneg : ∀ p ∈ S, p.2 < 0 := fun p hp => (hphysical p hp).1
  have hinv (p : ℝ × ℝ) (hp : p ∈ S) : inv (toUV n p) = p := by
    refine Prod.ext (rfl : (inv (toUV n p)).1 = p.1) ?_
    change b0vOfV n (b0Vchart n p.2) = p.2
    unfold b0vOfV b0Vchart
    rw [abs_neg,abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),← Real.rpow_mul (abs_nonneg _)]
    rw [one_div_mul_cancel (by positivity : (2*(n:ℝ)) ≠ 0),Real.rpow_one,abs_of_neg (hneg p hp),neg_neg]
  have hTdiff : UniqueDiffOn ℝ T := by
    rw [hT]
    have heq : toUV n '' S = (fun q : ℝ × ℝ =>
        (q.1, EpsChainB.negativePowerChart (1/(2*(n:ℝ))) q.2)) '' S := by
      apply image_congr
      intro q hq
      simp only [toUV,b0Vchart,EpsChainB.negativePowerChart,abs_of_neg (hneg q hq)]
    rw [heq]
    exact (EpsChainB.negativePowerChart_nullReparam (by positivity : 0 < 1/(2*(n:ℝ)))
      hneg 2).uniqueDiffOn_image (by norm_num) hS
  refine ⟨?_,hS,hcl,hTdiff,?_,?_,?_⟩
  · intro p hp
    obtain ⟨hv,hvu⟩ := hphysical p hp
    exact ⟨hp.1.1, by rwa [abs_of_neg hv,abs_of_neg (hp.1.2.1.trans_lt (uEps_neg hε.1)),
      neg_le_neg_iff] at hvu, hv⟩
  · rintro _ ⟨p,hp,rfl⟩
    change p ∈ S at hp
    rwa [hinv p hp]
  · rintro _ ⟨p,hp,rfl⟩
    exact b0Vchart_neg (hneg p hp)
  · intro p hp
    let z := toUV n p
    have hz : z ∈ T := ⟨p,hp,rfl⟩
    have hz' : z ∈ RiiEps.firstStripSourceDomain n Λ uIn ε := hSource.symm ▸ hz
    obtain ⟨huzu,hzv,hx,hy,hw⟩ := hwidth ε uIn hε.1 hε16.le hu₁ z hz'
    have hlog := RiiEps.first_strip_source_log_width n hn hΛ hε.1 hε16.le z hz'
    refine ⟨hneg p hp,hz,hinv p hp,abs_pos.mpr huzu.ne,hx,abs_pos.mpr hzv.ne,hy,?_,?_⟩
    · change |z.2| ≤ K*|z.1|^((c^2+2)/(2*(n:ℝ)))
      rwa [hc]
    · change ε * (1 + Real.log (1 / |z.2|)) ≤ H
      rw [one_div,Real.log_inv]
      dsimp only [H]
      linarith

theorem chartJacobian {n : ℕ} (hn : 4 ≤ n) (v : ℝ) :
    |b0Vchart n v|^(2*(n:ℝ)-1) = |v|^(b0c n^2) := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  rw [b0Vchart, abs_neg, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
    ← Real.rpow_mul (abs_nonneg _), b0Par_c_sq n hn]
  congr 1
  field_simp

private theorem chartMultiplier {n : ℕ} (hn : 4 ≤ n) {ε v : ℝ} (hv : v < 0) :
    vEpsFactor n ε (b0Vchart n v) * (2*(n:ℝ)*|v|^(b0c n^2)) =
      2*RrChainC.firstStripIndex (b0c n) ε*|v|^((cEps (b0c n) ε)^2) := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hv0 := abs_pos.mpr hv.ne
  have hvInv : b0vOfV n (b0Vchart n v) = v := by
    unfold b0vOfV b0Vchart
    rw [abs_neg,abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),← Real.rpow_mul hv0.le,
      one_div_mul_cancel (by positivity : (2*(n:ℝ)) ≠ 0),Real.rpow_one,abs_of_neg hv,neg_neg]
  have hi : nEps n ε = RrChainC.firstStripIndex (b0c n) ε := by
    unfold nEps RrChainC.firstStripIndex cEps
    rw [mul_pow,b0Par_c_sq n hn]
  have he : (cEps (b0c n) ε)^2 =
      (1-1/(2*(n:ℝ)))*ε*(ε-2) + (b0c n)^2 := by
    rw [cEps,mul_pow,b0Par_c_sq n hn]
    ring
  unfold vEpsFactor
  rw [hvInv,hi,he,Real.rpow_add hv0]
  field_simp [hn0]
  <;> simp only [Real.rpow_eq_pow]

/-- The two partials in the difference operators, computed at the same physical point. -/
theorem pairedPartials {n : ℕ} (hn : 4 ≤ n) {ε : ℝ}
    {T D₁ D₂ : Set (ℝ × ℝ)} {f g : ℝ × ℝ → ℝ}
    (hT : UniqueDiffOn ℝ T) (hneg : ∀ z ∈ T, z.2 < 0)
    (hf : DifferentiableOn ℝ f D₁) (hg : DifferentiableOn ℝ g D₂)
    (hmap₁ : MapsTo (Eiib299.chartW n) T D₁) (hmap₂ : MapsTo (Eiib299.chartW n) T D₂)
    {p : ℝ × ℝ} (hp : toUV n p ∈ T) (hv : p.2 < 0)
    (hinv : Eiib299.chartW n (toUV n p) = p) :
    let z := toUV n p
    let inv := Eiib299.chartW n
    differenceU T (g ∘ inv) (f ∘ inv) z = partialU D₂ g p - partialU D₁ f p ∧
    differenceV T n ε (g ∘ inv) (f ∘ inv) z =
      chartVPartial (RrChainC.firstStripIndex (b0c n) ε) ((cEps (b0c n) ε)^2) D₂ g p -
        chartVPartial n ((b0c n)^2) D₁ f p := by
  intro z inv
  have hF := RiiOwnerB.chart_partials hT hneg hmap₁ hf hp
  have hG := RiiOwnerB.chart_partials hT hneg hmap₂ hg hp
  rw [hinv] at hF hG
  refine ⟨by simpa only [differenceU,Function.comp_def] using congrArg₂ (· - ·) hG.1 hF.1,?_⟩
  change vEpsFactor n ε z.2 * partialV T (fun q => g (inv q)) z -
    partialV T (fun q => f (inv q)) z = _
  have hpow : |b0Vchart n p.2|^(2*n-1) = |p.2|^(b0c n^2) := by
    rw [← Real.rpow_natCast, Nat.cast_sub (by omega : 1 ≤ 2*n)]
    push_cast
    exact chartJacobian hn _
  rw [hG.2,hF.2,show z.2 = b0Vchart n p.2 from rfl,hpow,
    ← mul_assoc,chartMultiplier hn hv]
  rfl

theorem chartW_eq (n : ℕ) : Eiib299.chartW n =
    (fun z : ℝ × ℝ => (z.1,b0vOfV n z.2)) := by
  funext z
  unfold Eiib299.chartW b0vOfV
  rw [← Real.rpow_natCast]
  push_cast
  rfl

theorem chart_power {n : ℕ} (hn : 4 ≤ n) (v : ℝ) :
    |b0Vchart n v|^(2*(n:ℝ)) = |v| := by
  rw [b0Vchart, abs_neg, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
    ← Real.rpow_mul (abs_nonneg _),one_div_mul_cancel (by positivity : (2*(n:ℝ)) ≠ 0),Real.rpow_one]

/-- Each observation point has a horizontal ray to the matching curve. -/
theorem matchingRay {c Λ uIn ε : ℝ} (hΛ : Λ < 0) (he : 0 < ε)
    (hc : cEps c ε ≠ 0) {p : ℝ × ℝ}
    (hp : p ∈ RrChainC.firstStrip c Λ uIn ε) (hv : p.2 < 0) :
    let d := cEps c ε
    let b := uCurve d Λ p.2
    p.1 ≤ b ∧ b < 0 ∧ (b,p.2) ∈ RrChainC.firstStrip c Λ uIn ε ∧
      vCurve d Λ b = p.2 ∧
      ∀ t ∈ Icc p.1 b, (t,p.2) ∈ RrChainC.firstStrip c Λ uIn ε := by
  intro d b
  have hd : 0 < d^2 := sq_pos_of_ne_zero hc
  have hu := hp.1.2.1.trans_lt (uEps_neg he)
  have hb : b < 0 := Riixi300.xi_uCurve_neg_of_neg hc hΛ hv
  have hEq (u : ℝ) : vCurveEps c Λ ε u = vCurve d Λ u := by
    rw [Eps290.vCurveEps_eq_vCurve]
  have hbcurve : vCurve d Λ b = p.2 := Riid288.vCurve_uCurve hd hΛ hv
  have hub := (o2Mj_curveOrder hd hΛ hu hv).mp (by rw [← hEq]; exact hp.1.2.2.1)
  have hbE : b ≤ uEps ε := by
    apply (o2Mj_curveMonotone hd hΛ).le_iff_le hb.le (uEps_neg he).le |>.mp
    rw [hbcurve,← hEq]
    exact hp.2
  have hseg (t : ℝ) (ht : t ∈ Icc p.1 b) :
      (t,p.2) ∈ RrChainC.firstStrip c Λ uIn ε := by
    refine ⟨⟨hp.1.1.trans ht.1,ht.2.trans hbE,?_,hv.le⟩,hp.2⟩
    rw [hEq,← hbcurve]
    exact (o2Mj_curveMonotone hd hΛ).monotoneOn (ht.2.trans hb.le) hb.le ht.2
  exact ⟨hub,hb,hseg b ⟨hub,le_rfl⟩,hbcurve,hseg⟩

end BondiDifference
end CriticalCollapse.Cond
