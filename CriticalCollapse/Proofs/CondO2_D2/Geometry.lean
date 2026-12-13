module

public import CriticalCollapse.Proofs.Skel.O2_D2
public import CriticalCollapse.Proofs.O2Chain.D2BackgroundSegment
public import CriticalCollapse.Proofs.O2Chain.D2MatchingSegment
public import CriticalCollapse.Proofs.B0ChainB.PaperChart

@[expose] public section

namespace CriticalCollapse.Cond.O2D2

open Set B0 Elem Geom NCData O2Chain

set_option autoImplicit false

/-- The source first strip agrees with the fixed-characteristic description
for positive epsilon and a negative seam. -/
theorem firstStrip_eq {c Λ uIn ε : ℝ} (hε : 0 < ε) (hΛ : Λ < 0)
    (hd : 0 < (cEps c ε)^2) (hv : vCurve (cEps c ε) Λ (uEps ε) < 0) :
    RrChainC.firstStrip c Λ uIn ε = O2Chain.firstStrip c Λ uIn ε := by
  ext p
  constructor
  · intro hp
    exact ⟨hp.1.1, hp.1.2.1.trans_lt (uEps_neg hε),
      by simpa only [Eps290.vCurveEps_eq_vCurve, cEps] using hp.1.2.2.1,
      by simpa only [Rrx294.epsilonSeam, Eps290.vCurveEps_eq_vCurve, cEps] using hp.2⟩
  · intro hp
    have hv' : p.2 ≤ 0 := hp.2.2.2.trans hv.le
    have hc := hp.2.2.1
    have hhi := hp.2.2.2
    refine ⟨⟨hp.1, ?_, ?_, hv'⟩, ?_⟩
    · exact ((o2Mj_curveMonotone hd hΛ).le_iff_le hp.2.1.le (uEps_neg hε).le).mp (hc.trans hhi)
    · simpa only [Eps290.vCurveEps_eq_vCurve, cEps] using hc
    · simpa only [Rrx294.epsilonSeam, Eps290.vCurveEps_eq_vCurve, cEps] using hhi

/-- The backward-past condition gives the entire fixed-outgoing segment
starting at a point of the bootstrap set. -/
theorem characteristicGeometry
    (n : ℕ) (hn : 4 ≤ n) (c Λ : ℝ) (hΛ : Λ < 0)
    (hc : c^2 = 1 - 1 / (2 * (n : ℝ))) :
    ∃ U > 0, ∃ k > 0,
      ∀ uIn ∈ Ico (-U) 0, ∀ ε ∈ Ioc 0 (1 / 2 : ℝ),
      ∀ S' : Set (ℝ × ℝ), IsBPast (RrChainC.firstStrip c Λ uIn ε) S' →
      ∀ p ∈ S',
        let b := uCurve (cEps c ε) Λ p.2
        let y := |b0Vchart n p.2|
        p.1 < 0 ∧ |p.1| ≤ 1 ∧ p.2 < 0 ∧
        b ∈ Icc p.1 (uEps ε) ∧ b < 0 ∧
        (∀ t ∈ Icc p.1 b, (t, p.2) ∈ S') ∧
        0 < y ∧ y ≤ 1 ∧ k * y ^ (2 * (n : ℝ) / (c^2 + 2)) ≤ |b| := by
  obtain ⟨U₁, hU₁, H₁⟩ := o2C2w_stripGeometry n hn c Λ hΛ hc
  obtain ⟨U₂, hU₂, k, hk, H₂⟩ := o2D2_matchingSegment n hn c Λ hΛ hc
  refine ⟨min U₁ U₂, lt_min hU₁ hU₂, k, hk, ?_⟩
  intro uIn huIn ε hε S' hpast p hp b y
  have hc0 : 0 < c^2 := (by norm_num : (0 : ℝ) < 7 / 8).trans_le
    (o2J2_positiveGap n hn c hc).1
  have hd : 0 < (cEps c ε)^2 := by
    rw [cEps, mul_pow]
    exact mul_pos (sq_pos_of_pos (by linarith only [hε.2])) hc0
  have hSeam : vCurve (cEps c ε) Λ (uEps ε) < 0 := by
    rw [Riid288.vCurve_eq hd]
    exact neg_neg_of_pos (mul_pos (Riid288.curveK_pos _ hΛ)
      (Real.rpow_pos_of_pos (abs_pos.mpr (uEps_neg hε.1).ne) _))
  have hEq := firstStrip_eq (uIn := uIn) hε.1 hΛ hd hSeam
  have hpS := hEq ▸ hpast.1 hp
  obtain ⟨_, hv, _, hx⟩ := H₁ uIn
    ⟨(neg_le_neg (min_le_left _ _)).trans huIn.1, huIn.2⟩ ε hε p hpS
  obtain ⟨hb, hb0, _, hseg, hy, hy1, hmatch⟩ := H₂ uIn
    ⟨(neg_le_neg (min_le_right _ _)).trans huIn.1, huIn.2⟩ ε hε p hpS
  refine ⟨hpS.2.1, hx, hv, hb, hb0, ?_, hy, hy1, hmatch⟩
  intro t ht
  exact hpast.2 p hp (t, p.2) (hEq.symm ▸ hseg t ht) ⟨ht.1, le_rfl⟩

/-- On the strip the two original solution domains both have interior
accumulation. The background radius and outgoing derivative are positive. -/
theorem characteristicDomains
    (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0) :
    ∃ U > 0, ∀ uIn ∈ Ico (-U) 0, ∀ V₀ > 0, ∀ Ωb rb φb : ℝ × ℝ → ℝ,
      let DB := b0D uIn
      let c := b0c n
      let Ω := B0x287.paperLapse n Ωb
      let r := rb ∘ toUV n
      let φ := φb ∘ toUV n
      IsDoubleNullSolution 3 Λ (b0P n uIn V₀) Ωb rb φb →
      HasCenterData DB (phiCenterLog c) Ω r φ →
      IsDoubleNullSolution 3 Λ DB Ω r φ ∧
      ∀ ε ∈ Ioo 0 (min (1 / 2 : ℝ) (eps1 uIn)),
      ∀ D : Set (ℝ × ℝ), RrChainC.firstStrip c Λ uIn ε ⊆ D →
      ∀ p ∈ RrChainC.firstStrip c Λ uIn ε,
        p ∈ DB ∩ closure (interior DB) ∧
        p ∈ D ∩ closure (interior D) ∧
        0 < r p ∧ 0 < partialV DB r p := by
  let c := b0c n
  have hc : c^2 = 1 - 1 / (2 * (n : ℝ)) := Elem.b0Par_c_sq n hn
  obtain ⟨U₁, hU₁, H₁⟩ := o2D2_backgroundSegment n hn c Λ hΛ hc
  obtain ⟨U₂, hU₂, _, H₂⟩ := o2D2_firstStripClosure n hn c Λ hΛ hc
  refine ⟨min U₁ U₂, lt_min hU₁ hU₂, ?_⟩
  intro uIn huIn V₀ hV₀ Ωb rb φb DB c' Ω r φ hBg hCenter
  have hSol : IsDoubleNullSolution 3 Λ DB Ω r φ :=
    (B0ChainB.paperChart_solutionAndPartialV hn huIn.2 hV₀ hBg).1
  refine ⟨hSol, ?_⟩
  intro ε hε D hD p hp
  have hhalf : ε ∈ Ioc 0 (1 / 2 : ℝ) :=
    ⟨hε.1, hε.2.le.trans (min_le_left _ _)⟩
  have hd : 0 < (cEps c ε)^2 := by
    rw [cEps, mul_pow]
    exact mul_pos (sq_pos_of_pos (by linarith only [hhalf.2]))
      ((by norm_num : (0 : ℝ) < 7/8).trans_le (o2J2_positiveGap n hn c hc).1)
  have hSeam : vCurve (cEps c ε) Λ (uEps ε) < 0 := by
    rw [Riid288.vCurve_eq hd]
    exact neg_neg_of_pos (mul_pos (Riid288.curveK_pos _ hΛ)
      (Real.rpow_pos_of_pos (abs_pos.mpr (uEps_neg hε.1).ne) _))
  have hEq := firstStrip_eq (uIn := uIn) hε.1 hΛ hd hSeam
  have hpS := hEq ▸ hp
  obtain ⟨hpB, hr, hv⟩ := H₁ uIn
    ⟨(neg_le_neg (min_le_left _ _)).trans huIn.1, huIn.2⟩ Ω r φ hSol hCenter ε hhalf p hpS
  have hcl := H₂ uIn ⟨(neg_le_neg (min_le_right _ _)).trans huIn.1, huIn.2⟩ ε hε hpS
  have hsub : O2Chain.firstStrip c Λ uIn ε ⊆ D := hEq ▸ hD
  have hpneg : p.1 < 0 := hpS.2.1
  exact ⟨hpB, ⟨hD hp, closure_mono (interior_mono hsub) hcl⟩,
    (div_pos (abs_pos.mpr hpneg.ne) (by norm_num)).trans_le hr,
    (by norm_num : (0 : ℝ) < 1 / 2).trans_le hv⟩

/-- At positive radius strictly after the initial ray, the background
domain is a neighborhood in every ambient perturbed domain. -/
theorem background_mem_nhdsWithin {uIn c : ℝ} {Ω r φ : ℝ × ℝ → ℝ}
    (hCenter : HasCenterData (b0D uIn) (phiCenterLog c) Ω r φ)
    {p : ℝ × ℝ} (hp : p ∈ b0D uIn) (hstart : uIn < p.1) (hr : 0 < r p)
    (D : Set (ℝ × ℝ)) : b0D uIn ∈ nhdsWithin p D := by
  have hpv : p.1 < p.2 := lt_of_le_of_ne hp.2.1 (fun he =>
    hr.ne' ((hCenter.1 p hp).2.mpr he))
  let O : Set (ℝ × ℝ) := {q | uIn < q.1 ∧ q.1 < q.2 ∧ q.2 < 0}
  have hO : IsOpen O := (isOpen_lt continuous_const continuous_fst).inter
    ((isOpen_lt continuous_fst continuous_snd).inter (isOpen_lt continuous_snd continuous_const))
  have hsub : O ⊆ b0D uIn := fun _ hq => ⟨hq.1.le, hq.2.1.le, hq.2.2⟩
  exact nhdsWithin_le_nhds (Filter.mem_of_superset (hO.mem_nhds ⟨hstart, hpv, hp.2.2⟩) hsub)

end CriticalCollapse.Cond.O2D2
