module

public import CriticalCollapse.Proofs.RrChainB.FromFullC
public import CriticalCollapse.Proofs.Ri211.PowerKernels

@[expose] public section
namespace CriticalCollapse.RrChainB
open Set MeasureTheory DoubleNull

/-- Graph node RR-63-C (P63-65-RERUNS §3.3, Step C1):
the outgoing power integral preserves one factor of the incoming coordinate.
The coefficient is the reciprocal of the subcritical margin. -/
theorem rr63C_outgoingPowerIntegral {u v a : ℝ}
    (huv : u ≤ v) (hv : v < 0) (ha : a < 1) :
    (∫ t in u..v, |u/t|^a) ≤ |u|/(1-a) := by
  have hu := huv.trans_lt hv
  have hU := abs_pos.mpr hu.ne
  have hEq : (∫ t in u..v, |u/t|^a) =
      |u|^a * ∫ t in u..v, |t|^(-a) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le huv] at ht
    change |u/t|^a = |u|^a*|t|^(-a)
    rw [abs_div, Real.div_rpow hU.le (abs_nonneg t), div_eq_mul_inv, Real.rpow_neg (abs_nonneg t)]
  rw [hEq]
  have hpow := Ri211.riaEs_positive_power_integral huv hv (show 0 < 1-a by linarith)
  rw [show 1-a-1 = -a by ring] at hpow
  calc
    _ ≤ |u|^a * (|u|^(1-a)/(1-a)) :=
      mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg hU.le _)
    _ = |u|/(1-a) := by rw [← mul_div_assoc, ← Real.rpow_add hU, show a+(1-a)=1 by ring]; simp

private theorem rr63C_outgoingTrace {u v a K : ℝ} {g dg : ℝ → ℝ}
    (huv : u ≤ v) (hv : v < 0) (ha : a < 1) (hK : 0 ≤ K)
    (hdg : ContinuousOn dg (Icc u v))
    (hFTC : (∫ t in u..v, dg t) = g v)
    (hbound : ∀ t ∈ Icc u v, |dg t| ≤ K*|u/t|^a) :
    |g v| ≤ K*(|u|/(1-a)) := by
  have hw : ContinuousOn (fun t : ℝ => |u/t|^a) (Icc u v) := by
    apply ContinuousOn.rpow_const
    · exact (continuousOn_const.div continuous_id.continuousOn
        (fun t ht => (ht.2.trans_lt hv).ne)).abs
    · intro t ht
      exact Or.inl (abs_pos.mpr (div_ne_zero (huv.trans_lt hv).ne (ht.2.trans_lt hv).ne)).ne'
  rw [← hFTC]
  calc
    _ ≤ ∫ t in u..v, |dg t| := intervalIntegral.abs_integral_le_integral_abs huv
    _ ≤ ∫ t in u..v, K*|u/t|^a :=
      intervalIntegral.integral_mono_on huv (hdg.abs.intervalIntegrable_of_Icc (μ := volume) huv)
        ((hw.const_mul K).intervalIntegrable_of_Icc (μ := volume) huv) hbound
    _ ≤ _ := by
      rw [intervalIntegral.integral_const_mul]
      exact mul_le_mul_of_nonneg_left (rr63C_outgoingPowerIntegral huv hv ha) hK

/-- Graph node RR-63-C (P63-65-RERUNS §3.3, Step C1):
an outgoing first-radius estimate gives the displayed radius displacement
with a full factor |u| and no outgoing coordinate weight. -/
theorem rr63C_outgoingRadiusDisplacement {D : Set (ℝ × ℝ)} {dr r : ℝ × ℝ → ℝ}
    {u v a K R : ℝ} (hD : UniqueDiffOn ℝ D) (hdr : ContDiffOn ℝ 2 dr D)
    (huv : u ≤ v) (hv : v < 0) (ha : a < 1) (hK : 0 ≤ K)
    (hseg : ∀ t ∈ Icc u v, (u,t) ∈ D) (hz : dr (u,u) = 0)
    (hr : ∀ t ∈ Icc u v, 0 ≤ r (u,t) ∧ r (u,t) ≤ R)
    (hV : ∀ t ∈ Icc u v, |partialV D dr (u,t)| ≤ K*(r (u,t))^2*|u/t|^a) :
    |dr (u,v)| ≤ K*R^2*(|u|/(1-a)) := by
  have hFTC := Energy2.integral_partialV_segment hD (hdr.of_le (by norm_num))
    (a := u) (b := v) (u := u) (by simpa only [uIcc_of_le huv] using hseg)
  rw [hz, sub_zero] at hFTC
  refine rr63C_outgoingTrace (g := fun t => dr (u,t)) huv hv ha
    (show 0 ≤ K*R^2 by positivity) ?_ hFTC ?_
  · exact (contDiffOn_partialV (n := 1) hdr hD).continuousOn.comp (by fun_prop) hseg
  · intro t ht
    have hr2 := pow_le_pow_left₀ (hr t ht).1 (hr t ht).2 2
    exact (hV t ht).trans (by gcongr)

/-- Graph node RR-63-C (P63-65-RERUNS §3.3, Step C1):
the radius-wave difference has a principal contribution from the zeroth
gamma difference and two contributions with small radius weights. This
algebraic estimate is valid at the centre. -/
theorem rr63C_radiusWaveBootstrap {g ge rv rve r re eps S P B G M Q : ℝ}
    (hr : 0 ≤ r) (he : 0 ≤ eps) (hS : 0 ≤ S) (hP : 0 ≤ P) (hSP : S ≤ P)
    (hB : 0 ≤ B) (hG : 0 ≤ G) (hM : 0 ≤ M) (hQ : 0 ≤ Q)
    (hg : |g| ≤ B*S) (hdg : |ge-g| ≤ G*eps*P)
    (hrv : |rv| ≤ 1) (hrve : |rve| ≤ 1) (hre : |re| ≤ 3*r)
    (hdrv : |rve-rv| ≤ M*eps*r^2*P)
    (hdr : |re-r| ≤ M*eps*r*Q)
    (hsmall : r^2*S ≤ Q) :
    |ge*rve*re-g*rv*r| ≤ (3*G+4*B*M*Q)*eps*r*P := by
  have e1 : |(ge-g)*rve*re| ≤ 3*G*eps*r*P := by
    simp only [abs_mul]
    calc
      _ ≤ (G*eps*P)*1*(3*r) := by gcongr
      _ = _ := by ring
  have e2 : |g*(rve-rv)*re| ≤ 3*B*M*Q*eps*r*P := by
    simp only [abs_mul]
    calc
      _ ≤ (B*S)*(M*eps*r^2*P)*(3*r) := by gcongr
      _ = (3*B*M*eps*r*P)*(r^2*S) := by ring
      _ ≤ (3*B*M*eps*r*P)*Q := by gcongr
      _ = _ := by ring
  have e3 : |g*rv*(re-r)| ≤ B*M*Q*eps*r*P := by
    simp only [abs_mul]
    calc
      _ ≤ (B*S)*1*(M*eps*r*Q) := by gcongr
      _ ≤ (B*P)*1*(M*eps*r*Q) := by gcongr
      _ = _ := by ring
  rw [show ge*rve*re-g*rv*r = (ge-g)*rve*re+g*(rve-rv)*re+g*rv*(re-r) by ring]
  exact ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans
    (by linarith only [e1,e2,e3])

/-- Graph node RR-63-C (P63-65-RERUNS §3.3, Step C1):
the mixed radius-wave majorant integrates from the centre or initial cone to
the outgoing radius jet, and from the centre to the incoming radius jet.
The incoming radius jet has the unweighted right-hand side in I-e. -/
theorem rr63C_radiusFirstFromWave {D : Set (ℝ × ℝ)} {dr r : ℝ × ℝ → ℝ}
    {uE a K : ℝ} {p : ℝ × ℝ}
    (hD : UniqueDiffOn ℝ D) (hdr : ContDiffOn ℝ 3 dr D)
    (huv : p.1 ≤ p.2) (hv : p.2 < 0) (huE : p.1 ≤ uE)
    (ha0 : 0 ≤ a) (ha1 : a < 1) (hK : 0 ≤ K)
    (hsub : deltaTriangle uE p ⊆ D)
    (hpi : ∀ q ∈ deltaTriangle uE p, q ∈ closure (interior D))
    (hgap : p.2-p.1 ≤ 4*r p)
    (hr : ∀ q ∈ deltaTriangle uE p, 0 ≤ r q ∧ r q ≤ r p)
    (hmixed : ∀ q ∈ deltaTriangle uE p,
      |partialU D (partialV D dr) q| ≤ K*r q*|q.1/q.2|^a)
    (hzU : partialU D dr (p.1,p.1) = 0)
    (hzV : partialV D dr (min p.2 uE,p.2) = 0) :
    |partialV D dr p| ≤ 4*K*(r p)^2*|p.1/p.2|^a ∧
    |partialU D dr p| ≤ K*r p*(|p.1|/(1-a)) ∧
    |partialU D dr p| ≤ 4*K*(r p)^2*|p.1/p.2|^a := by
  have hp : p ∈ deltaTriangle uE p := ⟨le_rfl,huE,huv,le_rfl⟩
  have hFirst := rr63Dc2I2_radiusFirstFromMixed hD hdr huv huE hsub hpi hK (hr p hp).1
    (Real.rpow_nonneg (abs_nonneg _) _) hgap
    (fun q hq => ⟨(hr q hq).1,(hr q hq).2,Real.rpow_nonneg (abs_nonneg _) _,
      (rr63Dc2I2_weightMonotone (a := 0) (b := a) hv (by norm_num) ha0 hq).2⟩)
    hmixed hzU hzV
  refine ⟨hFirst.1,?_,hFirst.2⟩
  have hseg (t : ℝ) (ht : t ∈ Icc p.1 p.2) : (p.1,t) ∈ deltaTriangle uE p :=
    rr63Dc2I2_triangleVertical hp ht
  have hru := contDiffOn_partialU (n := 2) hdr hD
  have hFTC := Energy2.integral_partialV_segment hD (hru.of_le (by norm_num))
    (a := p.1) (b := p.2) (u := p.1)
    (by simpa only [uIcc_of_le huv] using fun t ht => hsub (hseg t ht))
  rw [hzU,sub_zero] at hFTC
  refine rr63C_outgoingTrace (g := fun t => partialU D dr (p.1,t)) huv hv ha1
    (mul_nonneg hK (hr p hp).1) ?_ hFTC ?_
  · exact (contDiffOn_partialV (n := 1) hru hD).continuousOn.comp (by fun_prop)
      (fun t ht => hsub (hseg t ht))
  · intro t ht
    have hq := hseg t ht
    rw [← partialU_partialV_comm (hdr.of_le (by norm_num)) hD (hsub hq) (hpi _ hq)]
    exact (hmixed _ hq).trans (by gcongr; exact (hr _ hq).2)

/-- Graph node RR-63-C, Step C1 and correction C8:
after fixing the logarithmic bootstrap constant, choose the outgoing radius
bootstrap constant from the principal wave contribution. A smallness
condition on the cone then gives the half improvement. -/
theorem rr63C_radiusBootstrapConstant {L G B : ℝ} (hG : 0 ≤ G) (_hB : 0 ≤ B) :
    ∃ M > 0, ∀ Q : ℝ, 32*|L| *B*Q ≤ 1 →
      4*((|L|/2)*(3*G+4*B*M*Q)) ≤ M/2 := by
  let M := 1+24*|L| *G
  have hM : 0 < M := by dsimp [M]; positivity
  refine ⟨M,hM,?_⟩
  intro Q hQ
  have H := mul_le_mul_of_nonneg_right hQ hM.le
  have Hbase : 6*|L| *G ≤ M/4 := by dsimp [M]; linarith
  linarith only [show 32*|L| *B*Q*M = 32*|L| *B*M*Q by ring,H,Hbase]


/-- Graph node RR-63-C (P63-65-RERUNS §3.3, Step C1):
on a truncated null triangle the radius bootstrap improves by a factor of
two and gives both accompanying I-e estimates. The small radius weights
are specified separately from the bootstrap size. The mixed equation is
the gamma-form radius wave equation for the difference. -/
theorem rr63C_radiusBootstrapStep {L B G : ℝ} (hB : 0 ≤ B) (hG : 0 ≤ G) :
    ∃ M > 0, ∀ {D : Set (ℝ × ℝ)} {dr r rE g gE rv rvE : ℝ × ℝ → ℝ}
      {p : ℝ × ℝ} {uE eps s a Q : ℝ},
      UniqueDiffOn ℝ D → ContDiffOn ℝ 3 dr D →
      p.1 ≤ p.2 → p.2 < 0 → p.1 ≤ uE →
      0 ≤ eps → 0 ≤ s → s ≤ a → a < 1 → 0 ≤ Q → 32*|L| *B*Q ≤ 1 →
      deltaTriangle uE p ⊆ D →
      (∀ q ∈ deltaTriangle uE p, q ∈ closure (interior D)) →
      (∀ q ∈ deltaTriangle uE p,
        0 ≤ r q ∧ q.2-q.1 ≤ 4*r q ∧
        (∀ z ∈ deltaTriangle uE q, r z ≤ r q)) →
      (∀ q ∈ deltaTriangle uE p, dr (q.1,q.1) = 0) →
      partialU D dr (p.1,p.1) = 0 →
      partialV D dr (min p.2 uE,p.2) = 0 →
      (∀ q ∈ deltaTriangle uE p,
        dr q = rE q-r q ∧ partialV D dr q = rvE q-rv q ∧
        partialU D (partialV D dr) q = (L/2)*(gE q*rvE q*rE q-g q*rv q*r q)) →
      (∀ q ∈ deltaTriangle uE p,
        |rv q| ≤ 1 ∧ |rvE q| ≤ 1 ∧ |rE q| ≤ 3*r q ∧
        |g q| ≤ B*|q.1/q.2|^s ∧ |gE q-g q| ≤ G*eps*|q.1/q.2|^a) →
      (∀ q ∈ deltaTriangle uE p,
        (r q)^2*|q.1/q.2|^s ≤ Q ∧ r q*(|q.1|/(1-a)) ≤ Q) →
      (∀ q ∈ deltaTriangle uE p, |partialV D dr q| ≤ M*eps*(r q)^2*|q.1/q.2|^a) →
      |partialV D dr p| ≤ (M/2)*eps*(r p)^2*|p.1/p.2|^a ∧
      |partialU D dr p| ≤ (M/8)*eps*r p*(|p.1|/(1-a)) ∧
      |dr p| ≤ M*eps*(r p)^2*(|p.1|/(1-a)) ∧
      |partialU D dr p| ≤ (M/2)*eps*(r p)^2*|p.1/p.2|^a := by
  obtain ⟨M,hM,HM⟩ := rr63C_radiusBootstrapConstant (L := L) hG hB
  refine ⟨M,hM,?_⟩
  intro D dr r rE g gE rv rvE p uE eps s a Q hD hdr huv hv huE he hs hsa ha hQ hsmall
    hsub hpi hr hz hzU hzV heq hb hW hV
  let K := (|L| / 2)*(3*G+4*B*M*Q)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hKm : 4*K ≤ M/2 := HM Q hsmall
  have hp : p ∈ deltaTriangle uE p := ⟨le_rfl,huE,huv,le_rfl⟩
  have hdisp (q : ℝ × ℝ) (hq : q ∈ deltaTriangle uE p) :
      |dr q| ≤ M*eps*(r q)^2*(|q.1|/(1-a)) := by
    have hloc (t : ℝ) (ht : t ∈ Icc q.1 q.2) : (q.1,t) ∈ deltaTriangle uE q :=
      ⟨le_rfl,hq.2.1,ht.1,ht.2⟩
    have hnest := rr63Dc2I2_triangleNested hq
    have H := rr63C_outgoingRadiusDisplacement hD (hdr.of_le (by norm_num))
      hq.2.2.1 (hq.2.2.2.trans_lt hv) ha (mul_nonneg hM.le he)
      (fun t ht => hsub (hnest (hloc t ht))) (hz q hq)
      (fun t ht => ⟨(hr _ (hnest (hloc t ht))).1,(hr q hq).2.2 _ (hloc t ht)⟩)
      (fun t ht => hV _ (hnest (hloc t ht)))
    exact H
  have hmixed (q : ℝ × ℝ) (hq : q ∈ deltaTriangle uE p) :
      |partialU D (partialV D dr) q| ≤ (K*eps)*r q*|q.1/q.2|^a := by
    obtain ⟨hvv,hvE,hrE,hg,hdg⟩ := hb q hq
    obtain ⟨ed,ev,euv⟩ := heq q hq
    have hqv := hq.2.2.2.trans_lt hv
    have hX : 1 ≤ |q.1/q.2| := by
      rw [abs_div,le_div_iff₀ (abs_pos.mpr hqv.ne),one_mul,abs_of_neg hqv,
        abs_of_neg (hq.2.2.1.trans_lt hqv)]
      exact neg_le_neg hq.2.2.1
    have hd : |rE q-r q| ≤ M*eps*r q*Q := by
      rw [← ed]
      refine (hdisp q hq).trans ?_
      have H := mul_le_mul_of_nonneg_left (hW q hq).2
        (show 0 ≤ M*eps*r q by exact mul_nonneg (mul_nonneg hM.le he) (hr q hq).1)
      convert H using 1
      ring
    have H := rr63C_radiusWaveBootstrap (hr q hq).1 he
      (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg (abs_nonneg _) _)
      (Real.rpow_le_rpow_of_exponent_le hX hsa) hB hG hM.le hQ hg hdg hvv hvE hrE
      (ev ▸ hV q hq) hd (hW q hq).1
    rw [euv,abs_mul,abs_div,abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    calc
      _ ≤ (|L| / 2)*((3*G+4*B*M*Q)*eps*r q*|q.1/q.2|^a) :=
        mul_le_mul_of_nonneg_left H (by positivity)
      _ = _ := by dsimp [K]; ring
  obtain ⟨hOut,hIn,hInWeighted⟩ := rr63C_radiusFirstFromWave hD hdr huv hv huE (hs.trans hsa) ha
    (mul_nonneg hK he) hsub hpi (hr p hp).2.1
    (fun q hq => ⟨(hr q hq).1,(hr p hp).2.2 q hq⟩) hmixed hzU hzV
  have hScaled : 4*(K*eps)*(r p)^2*|p.1/p.2|^a ≤
      (M/2)*eps*(r p)^2*|p.1/p.2|^a := by
    have H := mul_le_mul_of_nonneg_right hKm
      (show 0 ≤ eps*(r p)^2*|p.1/p.2|^a by positivity)
    convert H using 1 <;> ring
  refine ⟨hOut.trans hScaled,hIn.trans ?_,hdisp p hp,hInWeighted.trans hScaled⟩
  have H := mul_le_mul_of_nonneg_right (show K ≤ M/8 by linarith only [hKm])
    (show 0 ≤ eps*r p*(|p.1|/(1-a)) by
      exact mul_nonneg (mul_nonneg he (hr p hp).1)
        (div_nonneg (abs_nonneg _) (by linarith)))
  convert H using 1 <;> ring

end CriticalCollapse.RrChainB
