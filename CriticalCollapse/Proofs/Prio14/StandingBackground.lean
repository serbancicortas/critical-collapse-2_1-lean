module

public import CriticalCollapse.Proofs.MiscBGB.CommonBackgroundChart
public import CriticalCollapse.Proofs.MiscBGB.Families
public import CriticalCollapse.Proofs.Gcc258.Agreement

@[expose] public section
namespace CriticalCollapse.Prio14
open Set B0 Elem CentreExt MiscBGB Gt36

/-- S2-K20 (BDFAM-CLOSE §2.6), standing-background identification.
On the negative physical triangle, the selected background agrees with
every solution having the prescribed positive logarithmic centre datum.
The three identities are expressed in the manuscript power chart. -/
theorem s2_background_chart_agrees_with_centre_data {n : ℕ} (hn : 4 ≤ n)
    {Λ c uIn : ℝ} (hΛ : Λ < 0) (hc : 0 < c)
    (hcn : c ^ 2 = 1 - 1 / (2 * (n : ℝ)))
    (hu : uIn ∈ Ico (-bgSourceCutoff hn hΛ) 0)
    {Ω r φ : ℝ × ℝ → ℝ}
    (hs : IsDoubleNullSolution 2 Λ (B0.b0D uIn) Ω r φ)
    (hd : HasCenterData (B0.b0D uIn) (phiCenterLog c) Ω r φ) :
    ∀ p ∈ B0.b0D uIn,
      bgCommonLapse hn hΛ uIn (B0.toUV n p) =
        (2 * (n : ℝ) * |B0.b0Vchart n p.2| ^ (2 * (n : ℝ) - 1)) * Ω p ∧
      bgCommonRadius hn hΛ uIn (B0.toUV n p) = r p ∧
      bgCommonScalar hn hΛ uIn (B0.toUV n p) = φ p := by
  have hcEq : c = b0c n := by
    have hb := b0Par_c_pos n hn
    have hsquares : c ^ 2 = b0c n ^ 2 := hcn.trans (b0Par_c_sq n hn).symm
    have hprod : (c - b0c n) * (c + b0c n) = 0 := by nlinarith only [hsquares]
    exact sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_right (ne_of_gt (add_pos hc hb)))
  obtain ⟨hsB, hdB, _, _, _⟩ := bgSource_solution hn hΛ uIn hu
  have radiusPos {O R P : ℝ × ℝ → ℝ}
      (h : HasCenterData (B0.b0D uIn) (phiCenterLog c) O R P) :
      ∀ p ∈ B0.b0D uIn, p.1 < p.2 → 0 < R p := by
    intro p hp hlt
    exact lt_of_le_of_ne (h.1 p hp).1 (fun hz => hlt.ne ((h.1 p hp).2.mp hz.symm))
  have centre {O R P : ℝ × ℝ → ℝ}
      (h : HasCenterData (B0.b0D uIn) (phiCenterLog c) O R P)
      {p : ℝ × ℝ} (hp : p ∈ B0.b0D uIn) :
      ∀ t ∈ Icc p.1 p.2, R (t,t) = 0 ∧ partialV (B0.b0D uIn) R (t,t) = 1/2 ∧
        O (t,t) = 1 ∧ P (t,t) = phiCenterLog c t := by
    intro t ht
    have htD : (t,t) ∈ B0.b0D uIn := ⟨hp.1.trans ht.1,le_rfl,ht.2.trans_lt hp.2.2⟩
    have H := h.2 (t,t) htD rfl
    exact ⟨(h.1 (t,t) htD).2.mpr rfl,H.1,H.2.2.2.2.1,H.2.1⟩
  have hdB' : HasCenterData (B0.b0D uIn) (phiCenterLog c)
      (bgSourceLapse hn hΛ uIn) (bgSourceRadius hn hΛ uIn) (bgSourceScalar hn hΛ uIn) := by
    simpa only [hcEq] using hdB
  intro p hp
  have hTri : centreTriangle p.1 p.2 ⊆ B0.b0D uIn :=
    fun q hq => ⟨hp.1.trans hq.1, hq.2.1, hq.2.2.trans_lt hp.2.2⟩
  have hEq := Gcc258.gtContC_compareAt hΛ (hsB 2 le_rfl) hs hp.2.1 hTri hTri
    (radiusPos hdB') (radiusPos hd) (centre hdB' hp) (centre hd hp)
  have hinv := (background_power_chart 3 hn).leftInvOn hp.2.2
  refine ⟨?_, ?_, ?_⟩
  · rw [bgCommon_lapse_eq hn hΛ uIn _ (B0.b0Vchart_neg hp.2.2)]
    change _ * bgSourceLapse hn hΛ uIn (p.1, b0vOfV n (b0Vchart n p.2)) = _
    rw [hinv, Prod.mk.eta, hEq.1]
    rfl
  · change bgSourceRadius hn hΛ uIn (p.1, b0vOfV n (b0Vchart n p.2)) = r p
    simpa only [hinv, Prod.mk.eta] using hEq.2.1
  · change bgSourceScalar hn hΛ uIn (p.1, b0vOfV n (b0Vchart n p.2)) = φ p
    simpa only [hinv, Prod.mk.eta] using hEq.2.2

/-- S2-K20 (BDFAM-CLOSE §2.6), slope agreement for standing closed
backgrounds. The negative chart is dense up to the zero edge, so
continuous extensions from the same fields have identical within-domain
Bondi slopes, including the radial-null slope. -/
theorem s2_closed_background_slopes_agree {n : ℕ} (hn : 1 ≤ n) {uIn : ℝ}
    {Ω r φ Ω' r' φ' : ℝ × ℝ → ℝ} :
    let D := B0.toUV n '' B0.b0D uIn
    let Dc := {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 < 0 ∧ B0.b0VGamma n p.1 ≤ p.2 ∧ p.2 ≤ 0}
    ContinuousOn Ω Dc → ContinuousOn r Dc → ContinuousOn φ Dc →
    ContinuousOn Ω' Dc → ContinuousOn r' Dc → ContinuousOn φ' Dc →
    EqOn Ω Ω' D → EqOn r r' D → EqOn φ φ' D →
    ∀ q : KFamily, EqOn (partialV Dc (q.value Dc Ω r φ))
      (partialV Dc (q.value Dc Ω' r' φ')) Dc := by
  intro D Dc hO hr hP hO' hr' hP' eO er eP
  have hD : D = {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 < 0 ∧
      B0.b0VGamma n p.1 ≤ p.2 ∧ p.2 < 0} := B0.toUV_image_b0D hn uIn
  have hsub : D ⊆ Dc := by
    rw [hD]
    exact fun _ hp => ⟨hp.1,hp.2.1,hp.2.2.1,hp.2.2.2.le⟩
  have hclosure : Dc ⊆ closure D := by
    intro p hp
    rcases hp.2.2.2.lt_or_eq with hv | hv
    · exact subset_closure (hD.symm ▸ ⟨hp.1,hp.2.1,hp.2.2.1,hv⟩)
    · have ha : B0.b0VGamma n p.1 < 0 := B0.b0Vchart_neg hp.2.1
      have hf : (fun t : ℝ => (p.1,t)) '' Ico (B0.b0VGamma n p.1) 0 ⊆ D := by
        rintro x ⟨t,ht,rfl⟩
        rw [hD]
        exact ⟨hp.1,hp.2.1,ht.1,ht.2⟩
      have hz : (0 : ℝ) ∈ closure (Ico (B0.b0VGamma n p.1) 0) := by
        rw [closure_Ico ha.ne]
        exact ⟨ha.le,le_rfl⟩
      have H := closure_mono hf
        (mem_closure_image (by fun_prop : ContinuousAt (fun t : ℝ => (p.1,t)) 0) hz)
      exact (Prod.ext rfl hv.symm : (p.1,(0 : ℝ)) = p) ▸ H
  have eOc := eO.of_subset_closure hO hO' hsub hclosure
  have erc := er.of_subset_closure hr hr' hsub hclosure
  have ePc := eP.of_subset_closure hP hP' hsub hclosure
  have radial {f g : ℝ × ℝ → ℝ} (h : EqOn f g Dc) :
      EqOn (BdBondi.radial Dc r f) (BdBondi.radial Dc r' g) Dc := by
    intro p hp
    simp only [BdBondi.radial, Calc.partialV_congr h hp, Calc.partialV_congr erc hp]
  have iter (m : ℕ) {f g : ℝ × ℝ → ℝ} (h : EqOn f g Dc) :
      EqOn ((BdBondi.radial Dc r)^[m] f) ((BdBondi.radial Dc r')^[m] g) Dc := by
    induction m with
    | zero => exact h
    | succ m ih =>
      simpa only [Function.iterate_succ_apply'] using radial ih
  intro q p hp
  apply Calc.partialV_congr _ hp
  cases q with
  | gamma i =>
    apply iter
    intro z hz
    simp only [bondiGamma, eOc hz, Calc.partialV_congr erc hz]
  | gammabar i =>
    apply iter
    intro z hz
    simp only [bondiGammabar, Calc.partialU_congr erc hz]
  | scalar i => exact iter (i.val + 1) ePc
  | radialNull => exact radial (fun z hz => Calc.partialU_congr ePc hz)

end CriticalCollapse.Prio14
