module

public import CriticalCollapse.Proofs.Skel.O2_MJ
public import CriticalCollapse.Proofs.EpsChainB.PowerChartSolution
public import CriticalCollapse.Proofs.Model2.Restrict
public import CriticalCollapse.Proofs.GT03.ConstraintPropagation
public import CriticalCollapse.Proofs.O2Chain.CharacteristicDual

@[expose] public section

namespace CriticalCollapse.Cond.O2MJ

open Set MeasureTheory B0 B0x287 EpsChainB DoubleNull NCData O2Chain

theorem chartJacobian {n : ℕ} (hn : 4 ≤ n) {c t : ℝ}
    (hc : c ^ 2 = 1 - 1 / (2 * (n : ℝ))) (ht : t < 0) :
    (1 / (2 * (n : ℝ)) * (-t) ^ (1 / (2 * (n : ℝ)) - 1))⁻¹ =
      2 * (n : ℝ) * |t| ^ (c ^ 2) := by
  have hn₀ : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  rw [mul_inv, inv_div, div_one, ← Real.rpow_neg (neg_pos.mpr ht).le, abs_of_neg ht, hc]
  ring_nf

/-- The two energy operators expressed in the physical chart. -/
theorem chartDifference {n : ℕ} (hn : 4 ≤ n) {c Λ uIn ε : ℝ}
    (hc : c ^ 2 = 1 - 1 / (2 * (n : ℝ)))
    {D De : Set (ℝ × ℝ)} {φ φe φb : ℝ × ℝ → ℝ}
    (hφ : φ = φb ∘ toUV n)
    (letS : UniqueDiffOn ℝ (RrChainC.firstStrip c Λ uIn ε))
    (hneg : ∀ p ∈ RrChainC.firstStrip c Λ uIn ε, p.2 < 0)
    (hD : RrChainC.firstStrip c Λ uIn ε ⊆ D)
    (hDe : RrChainC.firstStrip c Λ uIn ε ⊆ De)
    (hf : DifferentiableOn ℝ φ D) (hfe : DifferentiableOn ℝ φe De) :
    let S := RrChainC.firstStrip c Λ uIn ε
    let E := firstStripV n c Λ uIn ε
    let d := cEps c ε
    let m := RrChainC.firstStripIndex c ε
    let Φ := fun p : ℝ × ℝ => φe (p.1, b0vOfV n p.2)
    let Φb := fun p : ℝ × ℝ => (1 - ε) * φb p
    ∀ p ∈ S,
      differenceU E Φ Φb (toUV n p) =
        partialU De φe p - (1 - ε) * partialU D φ p ∧
      differenceV E n ε Φ Φb (toUV n p) =
        chartVPartial m (d ^ 2) De φe p - (1 - ε) * chartVPartial n (c ^ 2) D φ p := by
  intro S E d m Φ Φb p hp
  let k : ℝ := 1 / (2 * (n : ℝ))
  have hk : 0 < k := by
    have hn₀ : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    dsimp [k]
    positivity
  let w := fun z : ℝ × ℝ => (z.1, negativePowerChart k⁻¹ z.2)
  let E' := (fun z : ℝ × ℝ => (z.1, negativePowerChart k z.2)) '' S
  have hto (z : ℝ × ℝ) (hz : z ∈ S) : (z.1, negativePowerChart k z.2) = toUV n z := by
    simp [negativePowerChart, toUV, b0Vchart, k, abs_of_neg (hneg z hz)]
  have hE : E' = E := by
    change E' = toUV n '' S
    refine image_congr ?_
    exact hto
  have hw : EqOn (φe ∘ w) Φ E' := by
    rintro _ ⟨z,hz,rfl⟩
    change φe (z.1, negativePowerChart k⁻¹ (negativePowerChart k z.2)) =
      φe (z.1, b0vOfV n (negativePowerChart k z.2))
    rw [negativePowerChart_inverse hk.ne' (hneg z hz),
      show negativePowerChart k z.2 = b0Vchart n z.2 from congrArg Prod.snd (hto z hz),
      b0vOfV_b0Vchart hn (hneg z hz)]
  let scaled := fun z => (1 - ε) * φ z
  have hwb : EqOn (scaled ∘ w) Φb E' := by
    rintro _ ⟨z,hz,rfl⟩
    change (1 - ε) * φ (z.1, negativePowerChart k⁻¹ (negativePowerChart k z.2)) =
      (1 - ε) * φb (z.1, negativePowerChart k z.2)
    rw [negativePowerChart_inverse hk.ne' (hneg z hz), hto z hz, hφ]
    rfl
  have hp' : (p.1, negativePowerChart k p.2) ∈ E' := mem_image_of_mem _ hp
  have hscaled : DifferentiableOn ℝ scaled D := hf.const_mul _
  obtain ⟨heu,hev⟩ := negativePowerChart_partials hk hneg letS hp ((hfe p (hDe hp)).mono hDe)
  obtain ⟨hbu,hbv⟩ := negativePowerChart_partials hk hneg letS hp ((hscaled p (hD hp)).mono hD)
  rw [partialU_congr hw hp', hE, hto p hp,
    Model2.partialU_subset hDe letS hp (hfe p (hDe hp))] at heu
  rw [partialV_congr hw hp', hE, hto p hp,
    Model2.partialV_subset hDe letS hp (hfe p (hDe hp)),
    chartJacobian hn hc (hneg p hp)] at hev
  rw [partialU_congr hwb hp', hE, hto p hp,
    GT03.partialU_const_mul _ (letS p hp) ((hf p (hD hp)).mono hD),
    Model2.partialU_subset hD letS hp (hf p (hD hp))] at hbu
  rw [partialV_congr hwb hp', hE, hto p hp,
    GT03.partialV_const_mul _ (letS p hp) ((hf p (hD hp)).mono hD),
    Model2.partialV_subset hD letS hp (hf p (hD hp)),
    chartJacobian hn hc (hneg p hp)] at hbv
  constructor
  · unfold differenceU
    rw [heu, hbu]
  · unfold differenceV
    rw [hev, hbv]
    have hv := hneg p hp
    have hpow : (1 - 1 / (2 * (n : ℝ))) * ε * (ε - 2) + c ^ 2 = d ^ 2 := by
      change _ = ((1 - ε) * c) ^ 2
      rw [mul_pow, hc]
      ring
    have hm : nEps n ε = m := by
      change _ = 1 / (2 * (1 - ((1 - ε) * c) ^ 2))
      rw [mul_pow, hc]
      rfl
    change (nEps n ε / (n : ℝ) *
      |b0vOfV n (b0Vchart n p.2)| ^ ((1 - 1 / (2 * (n : ℝ))) * ε * (ε - 2))) *
        (2 * (n : ℝ) * |p.2| ^ (c ^ 2) * partialV De φe p) -
      2 * (n : ℝ) * |p.2| ^ (c ^ 2) * ((1 - ε) * partialV D φ p) = _
    rw [b0vOfV_b0Vchart hn hv, hm, chartVPartial, chartVPartial, ← hpow,
      Real.rpow_add (abs_pos.mpr hv.ne)]
    have hn₀ : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    field_simp

/-- Change variables on a negative outgoing ray in the background chart. -/
theorem outgoingSubstitution {n : ℕ} (hn : 4 ≤ n) {a b : ℝ} {f g : ℝ → ℝ}
    (hab : a ≤ b) (hb : b < 0)
    (hf : ContinuousOn f (Icc a b))
    (hfg : ∀ t ∈ Icc a b, g (b0Vchart n t) = f t) :
    (∫ t in Icc a b, (1 / (2 * (n : ℝ))) * |t| ^ (1 / (2 * (n : ℝ)) - 1) * f t) =
      ∫ t in b0Vchart n a..b0Vchart n b, g t := by
  let k : ℝ := 1 / (2 * (n : ℝ))
  have hk : 0 < k := by
    have hn₀ : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    dsimp [k]
    positivity
  have hchart : EqOn (negativePowerChart k) (b0Vchart n) (Icc a b) := by
    intro t ht
    simp [negativePowerChart, b0Vchart, k, abs_of_neg (ht.2.trans_lt hb)]
  have hD (t : ℝ) (ht : t ∈ uIcc a b) :
      HasDerivAt (negativePowerChart k) (k * |t| ^ (k - 1)) t := by
    rw [uIcc_of_le hab] at ht
    rw [abs_of_neg (ht.2.trans_lt hb)]
    exact negativePowerChart_hasDerivAt (ht.2.trans_lt hb)
  have hg : ContinuousOn g (negativePowerChart k '' uIcc a b) := by
    rw [uIcc_of_le hab]
    have hw : MapsTo (negativePowerChart k⁻¹) (negativePowerChart k '' Icc a b) (Icc a b) := by
      rintro _ ⟨t,ht,rfl⟩
      rwa [negativePowerChart_inverse hk.ne' (ht.2.trans_lt hb)]
    have hneg : negativePowerChart k '' Icc a b ⊆ Iio 0 := by
      rintro _ ⟨t,ht,rfl⟩
      exact neg_neg_of_pos (Real.rpow_pos_of_pos (neg_pos.mpr (ht.2.trans_lt hb)) _)
    refine (hf.comp ((negativePowerChart_contDiffOn k⁻¹ 1).continuousOn.mono hneg) hw).congr ?_
    rintro _ ⟨t,ht,rfl⟩
    change g (negativePowerChart k t) = f (negativePowerChart k⁻¹ (negativePowerChart k t))
    rw [negativePowerChart_inverse hk.ne' (ht.2.trans_lt hb), hchart ht, hfg t ht]
  have hd : ContinuousOn (fun t => k * |t| ^ (k - 1)) (uIcc a b) := by
    rw [uIcc_of_le hab]
    exact (continuousOn_id.abs.rpow_const
      (fun t ht => Or.inl (abs_ne_zero.mpr (ht.2.trans_lt hb).ne))).const_mul _
  have H := intervalIntegral.integral_comp_mul_deriv' hD hd hg
  rw [hchart (left_mem_Icc.mpr hab), hchart (right_mem_Icc.mpr hab)] at H
  rw [← H, intervalIntegral.integral_of_le hab, integral_Icc_eq_integral_Ioc]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro t ht
  change _ = g (negativePowerChart k t) * (k * |t| ^ (k - 1))
  rw [hchart (Ioc_subset_Icc_self ht), hfg _ (Ioc_subset_Icc_self ht)]
  exact mul_comm _ _

/-- The frozen bootstrap energies in the physical chart, including the
Jacobian in the outgoing flux and in the outgoing bulk integration. -/
theorem energy_eq {n : ℕ} (hn : 4 ≤ n) {c Λ uIn ε a v : ℝ}
    {Φ φb δu δV : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (hd : 0 < (cEps c ε) ^ 2) (ha : a < 0) (hv : v < 0)
    (hstart : vCurve (cEps c ε) Λ a ≤ v)
    (hS : characteristicRegion (cEps c ε) Λ a v ⊆ RrChainC.firstStrip c Λ uIn ε)
    (hV : ContinuousOn δV (characteristicRegion (cEps c ε) Λ a v))
    (hjet : ∀ p ∈ RrChainC.firstStrip c Λ uIn ε,
      differenceU (firstStripV n c Λ uIn ε) Φ (fun q => (1 - ε) * φb q) (toUV n p) = δu p ∧
      differenceV (firstStripV n c Λ uIn ε) n ε Φ (fun q => (1 - ε) * φb q)
        (toUV n p) = δV p) :
    let p : ℝ × ℝ := (a, v)
    let b := uCurve (cEps c ε) Λ v
    let vc := vCurve (cEps c ε) Λ
    let j := fun t : ℝ => (1 / (2 * (n : ℝ))) * |t| ^ (1 / (2 * (n : ℝ)) - 1)
    (differenceEnergyV n c Λ uIn ε Φ φb (toUV n p) =
      (∫ t in Icc (vc a) v, j t * δV (a, t) ^ 2) +
        (∫ s in Icc a b, ∫ t in Icc (vc s) v, j t * δV (s, t) ^ 2 / |s|)) ∧
    (differenceEnergyU n c Λ uIn ε Φ φb (toUV n p) =
      ∫ s in Icc a b, |s| ^ (c ^ 2) * δu (s, v) ^ 2) := by
  intro p b vc j
  let E := firstStripV n c Λ uIn ε
  let Φb := fun q => (1 - ε) * φb q
  have hb : b < 0 := o2Mj_characteristicEndpoint hd hΛ hv
  have hab : a ≤ b := (o2Mj_curveOrder hd hΛ ha hv).mp hstart
  have hseg (s : ℝ) (hs : s ∈ Icc a b) : vc s ≤ v :=
    (o2Mj_curveOrder hd hΛ (hs.2.trans_lt hb) hv).mpr hs.2
  have hmap (s : ℝ) (hs : s ∈ Icc a b) :
      MapsTo (fun t => (s, t)) (Icc (vc s) v) (characteristicRegion (cEps c ε) Λ a v) :=
    fun t ht => ⟨hs.1, hs.2, ht.1, ht.2⟩
  have hjetV (s : ℝ) (hs : s ∈ Icc a b) (t : ℝ) (ht : t ∈ Icc (vc s) v) :
      |differenceV E n ε Φ Φb (s, b0Vchart n t)| ^ 2 = δV (s, t) ^ 2 := by
    rw [show differenceV E n ε Φ Φb (s, b0Vchart n t) = δV (s, t) from
      (hjet _ (hS (hmap s hs ht))).2, sq_abs]
  have hflux (s : ℝ) (hs : s ∈ Icc a b) :
      (∫ t in coordV n (vCurveEps c Λ ε s)..b0Vchart n v,
        |differenceV E n ε Φ Φb (s, t)| ^ 2) =
      ∫ t in Icc (vc s) v, j t * δV (s, t) ^ 2 := by
    have hcont := ((hV.comp (continuous_const.prodMk continuous_id).continuousOn
      (hmap s hs)).pow 2)
    rw [Eps290.vCurveEps_eq_vCurve]
    exact (outgoingSubstitution hn (hseg s hs) hv hcont (hjetV s hs)).symm
  constructor
  · unfold differenceEnergyV
    dsimp only [toUV, Prod.fst, Prod.snd]
    rw [b0vOfV_b0Vchart hn hv]
    congr 1
    · exact hflux a ⟨le_rfl, hab⟩
    · rw [intervalIntegral.integral_of_le hab]
      rw [← integral_Icc_eq_integral_Ioc]
      apply setIntegral_congr_fun measurableSet_Icc
      intro s hs
      dsimp only [p]
      rw [intervalIntegral.integral_const_mul, hflux s hs, ← integral_const_mul]
      apply setIntegral_congr_fun measurableSet_Icc
      intro t ht
      ring
  · unfold differenceEnergyU
    dsimp only [toUV, Prod.fst, Prod.snd]
    rw [b0vOfV_b0Vchart hn hv, intervalIntegral.integral_of_le hab,
      ← integral_Icc_eq_integral_Ioc]
    apply setIntegral_congr_fun measurableSet_Icc
    intro s hs
    dsimp only [p]
    rw [show differenceU E Φ Φb (s, b0Vchart n v) = δu (s, v) from
      (hjet _ (hS (hmap s hs ⟨hseg s hs, le_rfl⟩))).1, sq_abs]

end CriticalCollapse.Cond.O2MJ
