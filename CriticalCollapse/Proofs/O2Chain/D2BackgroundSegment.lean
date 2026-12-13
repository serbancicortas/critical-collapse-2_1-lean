module

public import CriticalCollapse.Proofs.O2Chain.BoundaryCurve
public import CriticalCollapse.Proofs.O2Chain.CharacteristicExchange
public import CriticalCollapse.Proofs.GT03.Triangle
public import CriticalCollapse.Proofs.Mono.Monotone
public import CriticalCollapse.Section2.HasCenterData

@[expose] public section

namespace CriticalCollapse.O2Chain

open Set B0

/-- Graph node O2-D2 (RR-O2 §8.2): the whole first strip is in the
interior closure of the background negative domain, including its
initial outgoing edge. The radius and its outgoing derivative satisfy
positive lower bounds there by the landed B0 monotonicity theorem.
The estimate is for each solution with the prescribed centre data. -/
theorem o2D2_backgroundSegment
    (n : ℕ) (hn : 4 ≤ n) (c Λ : ℝ) (hΛ : Λ < 0)
    (hc : c ^ 2 = 1 - 1 / (2 * (n : ℝ))) :
    ∃ U > 0, ∀ uIn ∈ Ico (-U) 0,
      ∀ (Ω2 r φ : ℝ × ℝ → ℝ),
        IsDoubleNullSolution 3 Λ (b0D uIn) Ω2 r φ →
        HasCenterData (b0D uIn) (phiCenterLog c) Ω2 r φ →
        ∀ ε ∈ Ioc 0 (1 / 2 : ℝ), ∀ p ∈ firstStrip c Λ uIn ε,
          p ∈ b0D uIn ∩ closure (interior (b0D uIn)) ∧
          |p.1| / 4 ≤ r p ∧ 1 / 2 ≤ partialV (b0D uIn) r p := by
  obtain ⟨U0,hU0,hgeom⟩ := o2C2w_stripGeometry n hn c Λ hΛ hc
  obtain ⟨_,_,K,hK,hcurve⟩ := o2RiL1_matchingComparability n hn c Λ hΛ hc
  let U := min U0 (1 / (2 * K))
  refine ⟨U, lt_min hU0 (by positivity), ?_⟩
  intro uIn huIn Ω2 r φ hs hcentre ε hε p hp
  have hcone : uIn ∈ Ico (-U0) 0 :=
    ⟨(neg_le_neg (min_le_left _ _)).trans huIn.1, huIn.2⟩
  obtain ⟨hu,hv,_,hu1⟩ := hgeom uIn hcone ε hε p hp
  have hu0 : p.1 < 0 := hu.2.trans_lt (Elem.uEps_neg hε.1)
  have hpu : 0 < |p.1| := abs_pos.mpr hu0.ne
  have hcap : |p.1| ≤ 1 / (2 * K) := by
    have hpU : |p.1| ≤ U := by rw [abs_of_neg hu0]; linarith only [hu.1, huIn.1]
    exact hpU.trans (min_le_right _ _)
  have hmul : K * |p.1| ≤ 1 / 2 := by
    have h := mul_le_mul_of_nonneg_left hcap hK.le
    have hk : K * (1 / (2 * K)) = 1 / 2 := by field_simp
    rwa [hk] at h
  have hwidth : |p.2| ≤ |p.1| / 2 := by
    have hcv : vCurve ((1 - ε) * c) Λ p.1 < 0 := hp.2.2.1.trans_lt hv
    have hpow := Real.rpow_le_rpow_of_exponent_ge hpu hu1
      (show (2 : ℝ) ≤ c ^ 2 + 2 from le_add_of_nonneg_left (sq_nonneg c))
    rw [Real.rpow_two] at hpow
    calc
      _ ≤ |vCurve ((1 - ε) * c) Λ p.1| := by
        rw [abs_of_neg hv, abs_of_neg hcv]
        exact neg_le_neg hp.2.2.1
      _ ≤ K * |p.1| ^ (c ^ 2 + 2) := (hcurve ε hε p.1 hu0 hu.2 hu1).2
      _ ≤ K * |p.1| ^ (2 : ℕ) := mul_le_mul_of_nonneg_left hpow hK.le
      _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_right hmul hpu.le]
  have hgap : |p.1| / 2 ≤ p.2 - p.1 := by
    rw [abs_of_neg hv, abs_of_neg hu0] at hwidth
    rw [abs_of_neg hu0]
    linarith only [hwidth]
  have hpD : p ∈ b0D uIn := ⟨hu.1, by linarith only [hgap, hpu], hv⟩
  have hint : (interior (b0D uIn)).Nonempty := by
    have hO : IsOpen {q : ℝ × ℝ | uIn < q.1 ∧ q.1 < q.2 ∧ q.2 < 0} :=
      (isOpen_lt continuous_const continuous_fst).inter
        ((isOpen_lt continuous_fst continuous_snd).inter (isOpen_lt continuous_snd continuous_const))
    have hsub : {q : ℝ × ℝ | uIn < q.1 ∧ q.1 < q.2 ∧ q.2 < 0} ⊆ b0D uIn :=
      fun _ hq => ⟨hq.1.le, hq.2.1.le, hq.2.2⟩
    refine ⟨(uIn / 2, uIn / 4), interior_maximal hsub hO ?_⟩
    change uIn < uIn / 2 ∧ uIn / 2 < uIn / 4 ∧ uIn / 4 < 0
    exact ⟨by linarith only [huIn.2], by linarith only [huIn.2], by linarith only [huIn.2]⟩
  have hmono := b0Mono hΛ (hs.2.2.2.1.of_le (by norm_num)) hs.2.2.2.2.2.1
    (fun q hq => (hs.2.2.2.2.2.2 q hq).2.1)
    (fun u hu => (hcentre.1 (u, u) ⟨hu.1, le_rfl, hu.2⟩).2.mpr rfl)
    (fun u hu => (hcentre.2 (u, u) ⟨hu.1, le_rfl, hu.2⟩ rfl).1) p hpD
  exact ⟨⟨hpD, GT03.mem_closure_interior_of_convex (convex_b0D uIn) hint hpD⟩,
    by linarith only [hmono.2.2, hgap], hmono.2.1⟩

/-- Graph node O2-D2 (RR-O2 §8.2): the actual first strip is
contained in the closure of its interior, including the matching corner.
Hence a solution domain that covers the strip provides all the interior
accumulation points required for the within-domain transport identities. -/
theorem o2D2_firstStripClosure
    (n : ℕ) (hn : 4 ≤ n) (c Λ : ℝ) (hΛ : Λ < 0)
    (hc : c ^ 2 = 1 - 1 / (2 * (n : ℝ))) :
    ∃ U > 0, U ≤ 1 / 2 ∧
      ∀ uIn ∈ Ico (-U) 0, ∀ ε ∈ Ioo 0 (min (1 / 2 : ℝ) (Elem.eps1 uIn)),
        firstStrip c Λ uIn ε ⊆ closure (interior (firstStrip c Λ uIn ε)) := by
  obtain ⟨U0,hU0,hgeom⟩ := o2C2w_stripGeometry n hn c Λ hΛ hc
  refine ⟨min U0 (1 / 2), lt_min hU0 (by norm_num), min_le_right _ _, ?_⟩
  intro uIn huIn ε hε p hp
  have hu0 : -1 < uIn := by
    have hcap : min U0 (1 / 2) ≤ (1 / 2 : ℝ) := min_le_right _ _
    linarith only [huIn.1, hcap]
  have hcone : uIn ∈ Ico (-U0) 0 :=
    ⟨(neg_le_neg (min_le_left _ _)).trans huIn.1, huIn.2⟩
  have hεhalf := hε.2.trans_le (min_le_left _ _)
  have heps : ε ∈ Ioc 0 (1 / 2 : ℝ) := ⟨hε.1, hεhalf.le⟩
  have hq := o2J2_positiveGap n hn c hc
  have hce : 0 < ((1 - ε) * c) ^ 2 := by
    rw [mul_pow]
    exact mul_pos (sq_pos_of_pos (by linarith only [hεhalf])) (by linarith only [hq.1])
  let uE := Elem.uEps ε
  let g := vCurve ((1 - ε) * c) Λ
  let F : ℝ × ℝ → ℝ × ℝ := fun q => (q.1, g q.1 + q.2 * (g uE - g q.1))
  have hE : uE < 0 := Elem.uEps_neg hε.1
  have huE : uIn < uE :=
    ((Elem.bn01_between_iff huIn.2 hu0 hε.1).mpr (hε.2.trans_le (min_le_right _ _))).1
  have hgc : Continuous g := by
    change Continuous (vCurve ((1 - ε) * c) Λ)
    rw [show vCurve ((1 - ε) * c) Λ = fun u =>
      -(Riid288.curveK ((1 - ε) * c) Λ * |u| ^ (((1 - ε) * c) ^ 2 + 2)) from
      funext (Riid288.vCurve_eq hce)]
    exact (continuous_const.mul (continuous_abs.rpow_const (fun _ => Or.inr (by positivity)))).neg
  have hF : Continuous F :=
    continuous_fst.prodMk ((hgc.comp continuous_fst).add
      (continuous_snd.mul (continuous_const.sub (hgc.comp continuous_fst))))
  have hmaps : MapsTo F (Ioo uIn uE ×ˢ Ioo 0 1) (interior (firstStrip c Λ uIn ε)) := by
    intro q hq
    let O : Set (ℝ × ℝ) := {z | uIn < z.1 ∧ z.1 < 0 ∧ g z.1 < z.2 ∧ z.2 < g uE}
    have hO : IsOpen O :=
      (isOpen_lt continuous_const continuous_fst).inter
        ((isOpen_lt continuous_fst continuous_const).inter
          ((isOpen_lt (hgc.comp continuous_fst) continuous_snd).inter
            (isOpen_lt continuous_snd continuous_const)))
    have hsub : O ⊆ firstStrip c Λ uIn ε :=
      fun _ hz => ⟨hz.1.le, hz.2.1, hz.2.2.1.le, hz.2.2.2.le⟩
    have hq0 : q.1 < 0 := hq.1.2.trans hE
    have hglt := o2Mj_curveMonotone hce hΛ hq0.le hE.le hq.1.2
    change g q.1 < g uE at hglt
    apply interior_maximal hsub hO
    change uIn < q.1 ∧ q.1 < 0 ∧ g q.1 < g q.1 + q.2 * (g uE - g q.1) ∧
      g q.1 + q.2 * (g uE - g q.1) < g uE
    have hg : 0 < g uE - g q.1 := sub_pos.mpr hglt
    exact ⟨hq.1.1, hq0, lt_add_of_pos_right _ (mul_pos hq.2.1 hg),
      by linarith only [mul_lt_mul_of_pos_right hq.2.2 hg]⟩
  have hpU : p.1 ∈ Icc uIn uE := (hgeom uIn hcone ε heps p hp).1
  have hbot : g p.1 ≤ p.2 := hp.2.2.1
  have htop : p.2 ≤ g uE := hp.2.2.2
  have hrepr : ∃ s ∈ Icc (0 : ℝ) 1, F (p.1,s) = p := by
    by_cases hwidth : g p.1 = g uE
    · refine ⟨0, ⟨le_rfl, zero_le_one⟩, Prod.ext rfl ?_⟩
      change g p.1 + 0 * (g uE - g p.1) = p.2
      rw [zero_mul, add_zero]
      exact le_antisymm hbot (htop.trans_eq hwidth.symm)
    · have hd : 0 < g uE - g p.1 := sub_pos.mpr (lt_of_le_of_ne (hbot.trans htop) hwidth)
      refine ⟨(p.2 - g p.1) / (g uE - g p.1), ⟨div_nonneg (sub_nonneg.mpr hbot) hd.le, ?_⟩,
        Prod.ext rfl ?_⟩
      · exact (div_le_one hd).mpr (sub_le_sub_right htop _)
      · change g p.1 + (p.2 - g p.1) / (g uE - g p.1) * (g uE - g p.1) = p.2
        rw [div_mul_cancel₀ _ hd.ne']
        ring
  obtain ⟨s, hs, hFs⟩ := hrepr
  have hpoint : (p.1,s) ∈ closure (Ioo uIn uE ×ˢ Ioo 0 1) := by
    rw [closure_prod_eq, closure_Ioo huE.ne, closure_Ioo (zero_ne_one : (0 : ℝ) ≠ 1)]
    exact ⟨hpU, hs⟩
  exact hFs ▸ hF.continuousAt.continuousWithinAt.mem_closure hpoint hmaps

end CriticalCollapse.O2Chain
