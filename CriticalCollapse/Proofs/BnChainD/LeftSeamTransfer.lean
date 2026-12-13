module

public import CriticalCollapse.Proofs.BnChainC.NearCentre
public import CriticalCollapse.Proofs.Bnc181.RpLoc
public import CriticalCollapse.Proofs.GtCore148.HigherWords
public import CriticalCollapse.Proofs.BnChainD.SourceJetBounds
public import CriticalCollapse.Proofs.Energy2.EnergyIdentity

@[expose] public section
set_option autoImplicit false

namespace CriticalCollapse.BnChainD

open Set Filter Topology BnChainC Bnc181 GGGou2 GtCt14 Loc4b

/-- BNC09-06. On the part of the fixed strip above
 the moving seam, the vertical comparison segment stays in the retained
 polygon and is separated from the centre by at least `d/4`. -/
theorem bnc0906_left_seam_segment {a c d δ X : ℝ} {cn Xn : ℕ → ℝ}
    (hd : 0 < d) (hX : c < X)
    (hc : Tendsto cn atTop (𝓝 c)) (hXn : Tendsto Xn atTop (𝓝 X)) :
    ∀ᶠ n in atTop, ∀ p ∈ leftStrip a c δ ∩ {p | p.1 ≤ c-d/2}, p.2 > cn n →
      ∀ t ∈ Icc (cn n) p.2,
        (p.1,t) ∈ bnc04Domain a (cn n) (Xn n) ∧ d/4 ≤ t-p.1 := by
  have hnear : ∀ᶠ n in atTop, c-d/4 < cn n :=
    hc.eventually (lt_mem_nhds (by linarith))
  filter_upwards [hnear, hXn.eventually (lt_mem_nhds hX)] with n hn htop p hp _ t ht
  have ha : a ≤ p.1 := hp.1.1.1
  have hp₂ : p.2 ≤ c := hp.1.1.2.2
  have hp₁ : p.1 ≤ c-d/2 := hp.2
  exact ⟨⟨ha, by linarith, by linarith [ht.1], ht.2.trans (hp₂.trans htop.le)⟩,
    by linarith [ht.1]⟩

/-- BNC09-06/07. Integrate the outgoing slope
 from the centre to bound the radius on any fixed-width collar. -/
theorem bnc0906_seam_radius_lower {a c X m w : ℝ} {r : ℝ × ℝ → ℝ}
    (hm : 0 ≤ m) (hD : UniqueDiffOn ℝ (bnc04Domain a c X))
    (hr : ContDiffOn ℝ 2 r (bnc04Domain a c X))
    (hzero : ∀ t ∈ Icc a c, r (t,t) = 0)
    (hslope : ∀ p ∈ bnc04Domain a c X, m ≤ partialV (bnc04Domain a c X) r p)
    {p : ℝ × ℝ} (hp : p ∈ bnc04Domain a c X) (hw : w ≤ p.2-p.1) : m*w ≤ r p := by
  let D := bnc04Domain a c X
  have hle : p.1 ≤ p.2 := hp.2.2.1
  have hseg : MapsTo (fun t => (p.1,t)) (Icc p.1 p.2) D :=
    fun t ht => ⟨hp.1,hp.2.1,ht.1,ht.2.trans hp.2.2.2⟩
  have hi : IntervalIntegrable (fun t => partialV D r (p.1,t)) MeasureTheory.volume p.1 p.2 :=
    ((Calc.contDiffOn_partialV hD hr).continuousOn.comp (by fun_prop) hseg).intervalIntegrable_of_Icc hle
  have hFTC := Energy2.integral_partialV_segment (a := p.1) (b := p.2) (u := p.1) hD
    (hr.of_le (by norm_num)) (by rw [uIcc_of_le hle]; exact fun _ ht => hseg ht)
  rw [hzero p.1 ⟨hp.1,hp.2.1⟩,sub_zero] at hFTC
  have hmono := intervalIntegral.integral_mono_on (f := fun _ => m) hle
    intervalIntegrable_const hi (fun t ht => hslope _ (hseg ht))
  rw [intervalIntegral.integral_const,hFTC,smul_eq_mul,mul_comm] at hmono
  exact (mul_le_mul_of_nonneg_left hw hm).trans hmono

/-- BNC09-06. A bound for the next outgoing
 derivative on the short segment removes clamping from the fixed strip.
 The segment only uses the upper side of the seam. -/
theorem bnc0906_left_seam_word_limit {a c d δ X B : ℝ} {cn Xn : ℕ → ℝ}
    (hd : 0 < d) (hX : c < X) (hB : 0 ≤ B)
    (hc : Tendsto cn atTop (𝓝 c)) (hXn : Tendsto Xn atTop (𝓝 X))
    {f : ℕ → ℝ × ℝ → ℝ} {g : ℝ × ℝ → ℝ} (w : List Bool) :
    let D := fun n => bnc04Domain a (cn n) (Xn n)
    let L := leftStrip a c δ ∩ {p | p.1 ≤ c-d/2}
    (∀ᶠ n in atTop, UniqueDiffOn ℝ (D n) ∧ ContDiffOn ℝ (w.length+1) (f n) (D n)) →
    (∀ᶠ n in atTop, ∀ p ∈ D n, cn n ≤ p.2 → d/4 ≤ p.2-p.1 →
      |wordPartial (D n) (false :: w) (f n) p| ≤ B) →
    TendstoUniformlyOn
      (fun n p => wordPartial (D n) w (f n) (p.1,min p.2 (cn n))) g atTop L →
    TendstoUniformlyOn (fun n => wordPartial (D n) w (f n)) g atTop L := by
  intro D L hreg hbound hclamped
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hshort : ∀ᶠ n in atTop, |cn n-c| < ε/(2*(B+1)) := by
    have hη : 0 < ε/(2*(B+1)) := by positivity
    simpa only [Real.dist_eq] using (Metric.tendsto_nhds.mp hc _ hη)
  filter_upwards [bnc0906_left_seam_segment hd hX hc hXn, hreg, hbound, hshort,
    Metric.tendstoUniformlyOn_iff.mp hclamped (ε/2) (half_pos hε)] with n hseg hr hb hn hl p hp
  let F := wordPartial (D n) w (f n)
  rcases le_or_gt p.2 (cn n) with hleft | hright
  · exact (by simpa only [min_eq_left hleft, Prod.mk.eta] using hl p hp : dist (g p) (F p) < ε/2).trans
      (by linarith)
  · have hm : MapsTo (fun t => (p.1,t)) (Icc (cn n) p.2) (D n) :=
      fun t ht => (hseg p hp hright t ht).1
    have hdiff : DifferentiableOn ℝ F (D n) :=
      (Gt10Ck.contDiffOn_wordPartial hr.1 w 1
        (hr.2.of_le (by exact_mod_cast (Nat.add_comm w.length 1).ge))).differentiableOn one_ne_zero
    have hderiv (t : ℝ) (ht : t ∈ Icc (cn n) p.2) :
        HasDerivWithinAt (fun s => F (p.1,s)) (partialV (D n) F (p.1,t)) (Icc (cn n) p.2) t :=
      hasDerivWithinAt_slice_v (p := (p.1,t)) (hdiff _ (hm ht)) hm
    have hderivBound (t : ℝ) (ht : t ∈ Icc (cn n) p.2) :
        ‖partialV (D n) F (p.1,t)‖ ≤ B := by
      rw [Real.norm_eq_abs]
      exact hb _ (hm ht) ht.1 (hseg p hp hright t ht).2
    have he := (convex_Icc (cn n) p.2).norm_image_sub_le_of_norm_hasDerivWithin_le
      hderiv hderivBound ⟨le_rfl,hright.le⟩ ⟨hright.le,le_rfl⟩
    have hstep : dist (F (p.1,cn n)) (F p) ≤ B*(p.2-cn n) := by
      simpa only [dist_comm (F (p.1,cn n)),Real.dist_eq,Real.norm_eq_abs,
        abs_of_nonneg (sub_nonneg.mpr hright.le),Prod.mk.eta] using he
    have hp₂ : p.2 ≤ c := hp.1.1.2.2
    have hwidth : p.2-cn n ≤ |cn n-c| := by linarith [neg_le_abs (cn n-c)]
    have hsmall : B*(p.2-cn n) < ε/2 := by
      have hmul := mul_lt_mul_of_pos_left hn (show 0 < B+1 by positivity)
      have hid : (B+1)*(ε/(2*(B+1))) = ε/2 := by
        field_simp
      rw [hid] at hmul
      calc
        B*(p.2-cn n) ≤ B*|cn n-c| := mul_le_mul_of_nonneg_left hwidth hB
        _ ≤ (B+1)*|cn n-c| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
        _ < ε/2 := hmul
    have hfirst : dist (g p) (F (p.1,cn n)) < ε/2 := by
      simpa only [min_eq_right hright.le] using hl p hp
    exact (dist_triangle _ (F (p.1,cn n)) _).trans_lt (by linarith [hstep.trans_lt hsmall])

/-- BNC09-06. Positive lapse and a uniform
 third-order lapse bound give one uniform third-order log-lapse bound. -/
theorem bnc0906_log_lapse_jet_bound {m C : ℝ} (hm : 0 < m) (hC : 0 ≤ C) :
    ∃ B ≥ 0, ∀ (D : Set (ℝ × ℝ)) (Ω : ℝ × ℝ → ℝ), UniqueDiffOn ℝ D →
      ContDiffOn ℝ 3 Ω D → JetDist 3 D Ω (fun _ => 0) C →
      (∀ p ∈ D, m ≤ Ω p) → JetDist 3 D (fun p => Real.log (Ω p)) (fun _ => 0) B := by
  obtain ⟨K,hK,hinv⟩ := GtCore148.gt22_inverseJets_uniform 2 m C hm hC
  let B := |Real.log m| + |Real.log C| + 2^2*K*C
  refine ⟨B,by dsimp [B]; positivity,?_⟩
  intro D Ω hD hΩ hjet hlo
  have hpos (p : ℝ × ℝ) (hp : p ∈ D) : 0 < Ω p := hm.trans_le (hlo p hp)
  have hne p hp := (hpos p hp).ne'
  have hΩ₂ := hΩ.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)
  have hi := hinv D hD Ω hΩ₂ hjet.lower hlo
  have hci := hΩ₂.inv hne
  have hzero (p : ℝ × ℝ) (hp : p ∈ D) : |Real.log (Ω p)| ≤ B := by
    have hh : Ω p ≤ C := (le_abs_self _).trans (by simpa using hjet.zero p hp)
    have hc := (hpos p hp).trans_le hh
    have hl := Real.strictMonoOn_log.monotoneOn hm (hpos p hp) (hlo p hp)
    have hu := Real.strictMonoOn_log.monotoneOn (hpos p hp) hc hh
    dsimp [B]
    have hnonneg : 0 ≤ 2^2*K*C := by positivity
    exact abs_le.mpr ⟨by linarith [neg_abs_le (Real.log m),abs_nonneg (Real.log C)],
      by linarith [le_abs_self (Real.log C),abs_nonneg (Real.log m)]⟩
  have hd (b : Bool) : JetDist 2 D (pd D b (fun p => Real.log (Ω p))) (fun _ => 0) B := by
    have hp := jetBound_mul hD hK hC hci (pd_contDiffOn hD hΩ b) hi (hjet.pd_zero b)
    apply (hp.mono (show 2^2*K*C ≤ B from le_add_of_nonneg_left
      (add_nonneg (abs_nonneg _) (abs_nonneg _)))).congr
      (fun p hp => ?_) (fun _ _ => rfl)
    have he := fderivWithin.log (hΩ.differentiableOn (by norm_num) p hp) (hne p hp) (hD p hp)
    cases b <;> simp [pd,partialU,partialV,he]
  rw [jetDist_zero_succ]
  exact ⟨hzero,by simpa [pd] using hd true,by simpa [pd] using hd false⟩

/-- BNC09-06, using the class-K route's full
 BN-05f export. The radius, log lapse and scalar converge through order
 two in physical coordinates on the original fixed strip, including
 points that lie above the moving seam. -/
theorem bnc0906_left_seam_of_bn05f {a c d δ X₀ Λ H : ℝ} {J : Set ℝ}
    {εn : ℕ → ℝ} {u X Htilde : ℝ → ℝ} {chart inverse : ℝ → ℝ → ℝ}
    {Ω r φ : ℝ → ℝ × ℝ → ℝ} {Ω₀ r₀ φ₀ : ℝ × ℝ → ℝ}
    (ha : a < c) (hd : 0 < d) (hX : c < X₀) (hmem : ∀ n, εn n ∈ J)
    (hu : Tendsto (fun n => u (εn n)) atTop (𝓝 c))
    (hXn : Tendsto (fun n => X (εn n)) atTop (𝓝 X₀))
    (hsol : ∀ ε ∈ J, IsDoubleNullSolution 3 Λ (bnc04Domain a (u ε) (X ε)) (Ω ε) (r ε) (φ ε))
    (hBn05f : ∃ B > 0,
      (∀ ε ∈ J, ∀ p ∈ bnc04Domain a (u ε) (X ε),
        (∑ i ∈ Finset.range 4, ∑ j ∈ Finset.range (4-i),
          (|((partialU (bnc04Domain a (u ε) (X ε)))^[i]
            ((partialV (bnc04Domain a (u ε) (X ε)))^[j] (Ω ε))) p|+
           |((partialU (bnc04Domain a (u ε) (X ε)))^[i]
            ((partialV (bnc04Domain a (u ε) (X ε)))^[j] (r ε))) p|+
           |((partialU (bnc04Domain a (u ε) (X ε)))^[i]
            ((partialV (bnc04Domain a (u ε) (X ε)))^[j] (φ ε))) p|)) ≤ B ∧
        B⁻¹ ≤ Ω ε p ∧ B⁻¹ ≤ partialV (bnc04Domain a (u ε) (X ε)) (r ε) p) ∧
      ∀ ε ∈ J, YClass.ckNorm 4 H (chart ε)+YClass.ckNorm 4 (Htilde ε) (inverse ε) ≤ B) :
    let D := fun n => bnc04Domain a (u (εn n)) (X (εn n))
    let D₀ := bnc04Domain a c X₀
    let L := leftStrip a c δ ∩ {p | p.1 ≤ c-d/2}
    let clamp := fun n (p : ℝ × ℝ) => (p.1,min p.2 (u (εn n)))
    (∀ w : List Bool, w.length ≤ 2 → TendstoUniformlyOn
      (fun n p => wordPartial (D n) w (fun q => Real.log (Ω (εn n) q)) (clamp n p))
      (wordPartial D₀ w (fun q => Real.log (Ω₀ q))) atTop L) ∧
    (∀ w : List Bool, w.length ≤ 2 → TendstoUniformlyOn
      (fun n p => wordPartial (D n) w (r (εn n)) (clamp n p)) (wordPartial D₀ w r₀) atTop L) ∧
    (∀ w : List Bool, w.length ≤ 2 → TendstoUniformlyOn
      (fun n p => wordPartial (D n) w (φ (εn n)) (clamp n p)) (wordPartial D₀ w φ₀) atTop L) →
    (∀ w : List Bool, w.length ≤ 2 → TendstoUniformlyOn
      (fun n => wordPartial (D n) w (fun p => Real.log (Ω (εn n) p)))
      (wordPartial D₀ w (fun p => Real.log (Ω₀ p))) atTop L) ∧
    (∀ w : List Bool, w.length ≤ 2 → TendstoUniformlyOn
      (fun n => wordPartial (D n) w (r (εn n))) (wordPartial D₀ w r₀) atTop L) ∧
    (∀ w : List Bool, w.length ≤ 2 → TendstoUniformlyOn
      (fun n => wordPartial (D n) w (φ (εn n))) (wordPartial D₀ w φ₀) atTop L) := by
  intro D D₀ L clamp ⟨lΩ,lr,lφ⟩
  obtain ⟨B,hB,hBounds,_⟩ := hBn05f
  obtain ⟨K,hK,hlog⟩ := bnc0906_log_lapse_jet_bound (inv_pos.mpr hB) hB.le
  have hgeom : ∀ᶠ n in atTop, a < u (εn n) ∧ u (εn n) < X (εn n) :=
    (hu.eventually (lt_mem_nhds ha)).and (hu.eventually_lt hXn hX)
  have hsoln (n : ℕ) := hsol (εn n) (hmem n)
  have hΩreg (n : ℕ) : ContDiffOn ℝ 3 (Ω (εn n)) (D n) := (hsoln n).2.2.1
  have hrreg (n : ℕ) : ContDiffOn ℝ 3 (r (εn n)) (D n) :=
    (hsoln n).2.2.2.1.of_le (by norm_num)
  have hφreg (n : ℕ) : ContDiffOn ℝ 3 (φ (εn n)) (D n) := (hsoln n).2.2.2.2.1
  have hωreg (n : ℕ) : ContDiffOn ℝ 3 (fun p => Real.log (Ω (εn n) p)) (D n) :=
    (hΩreg n).log (fun p hp => ((hsoln n).2.2.2.2.2.1 p hp).ne')
  have hbnds : ∀ᶠ n in atTop,
      JetDist 3 (D n) (fun p => Real.log (Ω (εn n) p)) (fun _ => 0) K ∧
      JetDist 3 (D n) (r (εn n)) (fun _ => 0) B ∧
      JetDist 3 (D n) (φ (εn n)) (fun _ => 0) B := by
    filter_upwards [hgeom] with n hn
    obtain ⟨bΩ,br,bφ⟩ := bnc05_jetDist_of_canonical_sum (hsoln n).2.1
      (Cext206.bn17_mem_closure_interior hn.1 hn.2) (hΩreg n) (hrreg n) (hφreg n)
      (fun p hp => (hBounds (εn n) (hmem n) p hp).1)
    exact ⟨hlog _ _ (hsoln n).2.1 (hΩreg n) bΩ (fun p hp => (hBounds _ (hmem n) p hp).2.1),br,bφ⟩
  have transfer {f : ℕ → ℝ × ℝ → ℝ} {g : ℝ × ℝ → ℝ} {A : ℝ}
      (hA : 0 ≤ A) (hreg : ∀ n, ContDiffOn ℝ 3 (f n) (D n))
      (hb : ∀ᶠ n in atTop, JetDist 3 (D n) (f n) (fun _ => 0) A)
      (w : List Bool) (hw : w.length ≤ 2)
      (hl : TendstoUniformlyOn (fun n p => wordPartial (D n) w (f n) (clamp n p)) g atTop L) :
      TendstoUniformlyOn (fun n => wordPartial (D n) w (f n)) g atTop L := by
    have hlen : (false :: w).length ≤ 3 := Nat.succ_le_succ hw
    apply bnc0906_left_seam_word_limit hd hX hA hu hXn w
    · exact Eventually.of_forall (fun n => ⟨(hsoln n).2.1,
        (hreg n).of_le (by exact_mod_cast hlen)⟩)
    · exact hb.mono (fun n hn p hp _ _ => GtCore148.gt22_words_of_jetDist _ hn hlen p hp)
    · exact hl
  exact ⟨fun w hw => transfer hK hωreg (hbnds.mono fun _ h => h.1) w hw (lΩ w hw),
    fun w hw => transfer hB.le hrreg (hbnds.mono fun _ h => h.2.1) w hw (lr w hw),
    fun w hw => transfer hB.le hφreg (hbnds.mono fun _ h => h.2.2) w hw (lφ w hw)⟩

end CriticalCollapse.BnChainD
