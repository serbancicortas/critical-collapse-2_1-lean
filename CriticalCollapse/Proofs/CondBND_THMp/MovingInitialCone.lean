module

public import CriticalCollapse.Proofs.CondBND_THMp.OverlapContinuity
public import CriticalCollapse.Proofs.CondBND_THMp.RadiusJets
public import CriticalCollapse.Proofs.BnChainB.EqualRadius
public import CriticalCollapse.Proofs.BnChainE.RadialChartTransport
public import CriticalCollapse.Proofs.BnChainE.ExtensionGeometry

@[expose] public section

namespace CriticalCollapse.Cond

open Set Filter Topology Function BnChainB BnChainD BnChainE Bnc181

set_option autoImplicit false

private theorem affine_trace_jet {f A : ℝ → ℝ} {I J : Set ℝ} {k : ℝ}
    (hI : UniqueDiffOn ℝ I) (hJ : UniqueDiffOn ℝ J) (hm : MapsTo A I J)
    (hd : ∀ x, HasDerivAt A k x) (j : ℕ) (hf : ContDiffOn ℝ j f J) :
    EqOn (iteratedDerivWithin j (f ∘ A) I)
      (fun x => k^j * iteratedDerivWithin j f J (A x)) I := by
  induction j with
  | zero =>
    simp only [iteratedDerivWithin_zero,pow_zero,one_mul,comp_def]
    exact fun _ _ => rfl
  | succ j ih =>
    have hj : (j : WithTop ℕ∞) < (j+1 : ℕ) := by exact_mod_cast j.lt_succ_self
    have he := ih (hf.of_le hj.le)
    intro x hx
    rw [iteratedDerivWithin_succ,derivWithin_congr he (he hx)]
    have hD := ((hf.differentiableOn_iteratedDerivWithin hj hJ _ (hm hx)).hasDerivWithinAt.comp
      x (hd x).hasDerivWithinAt hm).const_mul (k^j)
    have hV := hD.derivWithin (hI x hx)
    simp only [Function.comp_apply] at hV
    rw [hV,iteratedDerivWithin_succ,pow_succ]
    ring

/-- Convergence on translated initial cones gives radial convergence even
if their right endpoints jump. An affine parameter on each cone fixes the
left endpoint and the right endpoint of the overlap. Its derivative tends
to one, so the reparametrization preserves the order-two comparison. -/
theorem bndThmp_moving_initial_cone_limit
    {a c H σ m ρ : ℝ} {s Hn : ℕ → ℝ} {rn fn : ℕ → ℝ → ℝ}
    {r f : ℝ × ℝ → ℝ}
    (ha : a < c) (hc : c < H) (hσ : 0 < σ) (hρ : 0 < ρ)
    (hm : a < m) (hmH : m ≤ H) (hmn : ∀ n, m ≤ Hn n)
    (hsmall : ∀ n, a-s n < m ∧ a-s n ≤ c)
    (hs : Tendsto s atTop (𝓝 0)) :
    let D := bnc04Domain (a-σ) c H
    let l := fun n => a-s n
    let I := fun n => Icc (l n) (Hn n)
    (UniqueDiffOn ℝ D) →
    ContDiffOn ℝ 3 r D → ContDiffOn ℝ 2 f D →
    (∀ x ∈ Icc a H, 0 < partialV D r (a,x)) →
    r (a,a) = 0 → ρ < r (a,H) →
    (∀ n, ContDiffOn ℝ 3 (rn n) (I n) ∧ ContDiffOn ℝ 2 (fn n) (I n) ∧
      (∀ x ∈ I n, 0 < derivWithin (rn n) (I n) x) ∧ rn n (l n) = 0 ∧ ρ ≤ rn n (Hn n)) →
    (∀ j ≤ 2, ∀ δ > 0, ∀ᶠ n in atTop, ∀ x ∈ Icc (l n) (min H (Hn n)),
      |iteratedDerivWithin j (rn n) (I n) x - (partialV D)^[j] r (l n,x)| < δ ∧
      |iteratedDerivWithin j (fn n) (I n) x - (partialV D)^[j] f (l n,x)| < δ) →
    Tendsto (fun n => YClass.ckNorm 2 ρ
      (fn n ∘ invFunOn (rn n) (I n) - coneDatum a a H r f))
      atTop (𝓝 0) := by
  intro D l I hD hr hf hrp hrz hmargin hn hcomp
  let Z := fun n => min H (Hn n)
  let β := fun n => (Z n-l n)/(Z n-a)
  let X := fun n => a+(Hn n-l n)/β n
  let A := fun n x => l n+β n*(x-a)
  let J := fun n => Icc a (X n)
  have hZ (n : ℕ) : m ≤ Z n := le_min hmH (hmn n)
  have hZa (n : ℕ) : a < Z n := hm.trans_le (hZ n)
  have hZl (n : ℕ) : l n < Z n := (hsmall n).1.trans_le (hZ n)
  have hβ (n : ℕ) : 0 < β n := div_pos (sub_pos.mpr (hZl n)) (sub_pos.mpr (hZa n))
  have hX (n : ℕ) : a < X n := by
    dsimp only [X]
    linarith [div_pos (sub_pos.mpr ((hZl n).trans_le (min_le_right _ _))) (hβ n)]
  have hAa (n : ℕ) : A n a = l n := by simp [A]
  have hAX (n : ℕ) : A n (X n) = Hn n := by
    dsimp only [A,X]
    rw [add_sub_cancel_left,mul_div_cancel₀ _ (hβ n).ne']
    ring
  have hAZ (n : ℕ) : A n (Z n) = Z n := by
    dsimp only [A,β]
    rw [div_mul_cancel₀ _ (sub_ne_zero.mpr (hZa n).ne')]
    ring
  have hmono (n : ℕ) : StrictMono (A n) := by
    intro x y hxy
    dsimp only [A]
    linarith [mul_pos (hβ n) (sub_pos.mpr hxy)]
  have hmd (n : ℕ) : MapsTo (A n) (J n) (I n) := by
    intro x hx
    exact ⟨hAa n ▸ (hmono n).monotone hx.1,hAX n ▸ (hmono n).monotone hx.2⟩
  have hZ' (n : ℕ) : min H (X n) = Z n := by
    rcases le_total H (Hn n) with h | h
    · have he : Z n = H := min_eq_left h
      have hb : H ≤ X n := (hmono n).le_iff_le.mp (by rw [← he,hAZ,hAX]; exact min_le_right _ _)
      exact (min_eq_left hb).trans he.symm
    · have he : Z n = Hn n := min_eq_right h
      have hb : X n = Z n := (hmono n).injective ((hAX n).trans (he.symm.trans (hAZ n).symm))
      rw [hb,min_eq_right (min_le_left _ _)]
  have hmap (n : ℕ) (x : ℝ) (hx : x ∈ Icc a (Z n)) : A n x ∈ Icc (l n) (Z n) :=
    ⟨hAa n ▸ (hmono n).monotone hx.1,hAZ n ▸ (hmono n).monotone hx.2⟩
  have hAn (n : ℕ) (x : ℝ) : HasDerivAt (A n) (β n) x := by
    simpa [A] using (((hasDerivAt_id x).sub_const a).const_mul (β n)).const_add (l n)
  have hβform (n : ℕ) : β n - 1 = s n / (Z n-a) := by
    dsimp only [β,l]
    field_simp [(sub_ne_zero.mpr (hZa n).ne')]
    ring
  have hlimβ : Tendsto β atTop (𝓝 1) := by
    rw [Metric.tendsto_nhds]
    intro δ hδ
    filter_upwards [Metric.tendsto_nhds.mp hs (δ*(m-a)) (by positivity)] with n hsn
    rw [Real.dist_eq, hβform,abs_div,abs_of_pos (sub_pos.mpr (hZa n)),div_lt_iff₀ (sub_pos.mpr (hZa n))]
    rw [Real.dist_eq,sub_zero] at hsn
    exact hsn.trans_le (mul_le_mul_of_nonneg_left (sub_le_sub_right (hZ n) a) hδ.le)
  have hcloseA (n : ℕ) (x : ℝ) (hx : x ∈ Icc a (Z n)) : |A n x-x| ≤ |s n| := by
    have hform : A n x-x = s n*(x-Z n)/(Z n-a) := by
      dsimp only [A,β,l]
      field_simp [(sub_ne_zero.mpr (hZa n).ne')]
      ring
    rw [hform,abs_div,abs_mul,abs_of_pos (sub_pos.mpr (hZa n)),div_le_iff₀ (sub_pos.mpr (hZa n))]
    exact mul_le_mul_of_nonneg_left (by rw [abs_of_nonpos (sub_nonpos.mpr hx.2)]; linarith [hx.1]) (abs_nonneg _)
  have hd0 (x : ℝ) (hx : x ∈ Icc a H) : (a,x) ∈ D := ⟨by linarith,ha.le,hx.1,hx.2⟩
  have hdn (n : ℕ) (hsn : s n < σ) (x : ℝ) (hx : x ∈ Icc (l n) (Z n)) : (l n,x) ∈ D :=
    ⟨by dsimp [l]; linarith,(hsmall n).2,hx.1,hx.2.trans (min_le_left _ _)⟩
  have hr0 : ContDiffOn ℝ 3 (fun x => r (a,x)) (Icc a H) :=
    hr.comp (contDiffOn_const.prodMk contDiffOn_id) hd0
  have hf0 : ContDiffOn ℝ 2 (fun x => f (a,x)) (Icc a H) :=
    hf.comp (contDiffOn_const.prodMk contDiffOn_id) hd0
  have hpos0 (x : ℝ) (hx : x ∈ Icc a H) :
      0 < derivWithin (fun y => r (a,y)) (Icc a H) x := by
    rw [(GammaCe.trace_hasDerivWithinAt hd0 (hr.differentiableOn (by norm_num) _ (hd0 x hx))).derivWithin
      (uniqueDiffOn_Icc (ha.trans hc) x hx)]
    exact hrp _ hx
  have har (n : ℕ) : ContDiffOn ℝ 3 (rn n ∘ A n) (J n) :=
    (hn n).1.comp (by unfold A; fun_prop) (hmd n)
  have haf (n : ℕ) : ContDiffOn ℝ 2 (fn n ∘ A n) (J n) :=
    (hn n).2.1.comp (by unfold A; fun_prop) (hmd n)
  have hap (n : ℕ) (x : ℝ) (hx : x ∈ J n) : 0 < derivWithin (rn n ∘ A n) (J n) x := by
    have hd := affine_trace_jet (uniqueDiffOn_Icc (hX n))
      (uniqueDiffOn_Icc ((hZl n).trans_le (min_le_right _ _))) (hmd n) (hAn n) 1
      ((hn n).1.of_le (by norm_num)) hx
    simp only [iteratedDerivWithin_one,pow_one] at hd
    rw [hd]
    exact mul_pos (hβ n) ((hn n).2.2.1 _ (hmd n hx))
  have haz (n : ℕ) : (rn n ∘ A n) a = 0 :=
    (congrArg (rn n) (hAa n)).trans (hn n).2.2.2.1
  have ham (n : ℕ) : ρ ≤ (rn n ∘ A n) (X n) := by
    change ρ ≤ rn n (A n (X n))
    rw [hAX n]
    exact (hn n).2.2.2.2
  have hlimit {g : ℝ × ℝ → ℝ} {gn : ℕ → ℝ → ℝ}
      (hg : ContDiffOn ℝ 2 g D) (hgn : ∀ n, ContDiffOn ℝ 2 (gn n) (I n))
      (hcmp : ∀ j ≤ 2, ∀ δ > 0, ∀ᶠ n in atTop, ∀ x ∈ Icc (l n) (Z n),
        |iteratedDerivWithin j (gn n) (I n) x - (partialV D)^[j] g (l n,x)| < δ) :
      ∀ j ≤ 2, ∀ δ > 0, ∀ᶠ n in atTop, ∀ x ∈ Icc a (min H (X n)),
        dist (iteratedDerivWithin j (fun v => g (a,v)) (Icc a H) x)
          (iteratedDerivWithin j (gn n ∘ A n) (J n) x) < δ := by
    intro j hj δ hδ
    let F := (partialV D)^[j] g
    have hF : ContinuousOn F D :=
      (Calc.contDiffOn_iterate_partialV hD j 0
        (hg.of_le (by simpa only [zero_add] using (show (j : WithTop ℕ∞) ≤ 2 by exact_mod_cast hj)))).continuousOn
    have hDc : IsCompact D := bndExt_compact_polygon _ _ _
    obtain ⟨M,hM⟩ := hDc.bddAbove_image hF.abs
    let B := max 1 (M+1)
    have hB : 0 < B := zero_lt_one.trans_le (le_max_left _ _)
    obtain ⟨e,he,he'⟩ := Metric.uniformContinuousOn_iff.mp
      (hDc.uniformContinuousOn_of_continuous hF) (δ/3) (by positivity)
    have hk : Tendsto (fun n => β n ^ j) atTop (𝓝 1) := by simpa using hlimβ.pow j
    filter_upwards [Metric.tendsto_nhds.mp hs e he,hs.eventually (eventually_lt_nhds hσ),hcmp j hj 1 zero_lt_one,
      hcmp j hj (δ/3) (by positivity),Metric.tendsto_nhds.mp hk (δ/(3*B)) (by positivity)]
      with n hs' hσn hbd hcmp' hk' x hx
    rw [hZ' n] at hx
    have hx₀ := hd0 x ⟨hx.1,hx.2.trans (min_le_left _ _)⟩
    have hAx := hmap n x hx
    have hxn := hdn n hσn _ hAx
    have hdist : dist (a,x) (l n,A n x) < e := by
      rw [Prod.dist_eq,max_lt_iff,Real.dist_eq,Real.dist_eq]
      rw [Real.dist_eq,sub_zero] at hs'
      exact ⟨by simpa [l] using hs',
        (by rw [abs_sub_comm]; exact hcloseA n x hx : |x-A n x| ≤ |s n|).trans_lt hs'⟩
    have h₁ := he' _ hx₀ _ hxn hdist
    rw [Real.dist_eq] at h₁
    have hd' := hcmp' _ hAx
    have hb := hbd _ hAx
    have hMb := hM (mem_image_of_mem _ hxn)
    let G := iteratedDerivWithin j (gn n) (I n) (A n x)
    have hGb : |G| ≤ B := by
      have hh := abs_sub_abs_le_abs_sub G (F (l n,A n x))
      exact (show |G| ≤ M+1 by dsimp [G] at *; linarith).trans (le_max_right _ _)
    have hxj : x ∈ J n := ⟨hx.1,hx.2.trans (by rw [← hZ' n]; exact min_le_right _ _)⟩
    rw [bndThmp_outgoing_trace_jet (ha.trans hc) hD hd0 j (hg.of_le (by exact_mod_cast hj))
      ⟨hx.1,hx.2.trans (min_le_left _ _)⟩,affine_trace_jet (uniqueDiffOn_Icc (hX n))
      (uniqueDiffOn_Icc ((hZl n).trans_le (min_le_right _ _))) (hmd n) (hAn n) j
      ((hgn n).of_le (by exact_mod_cast hj)) hxj,Real.dist_eq]
    change |F (a,x)-β n^j * G| < δ
    have h₂ : |F (l n,A n x)-G| < δ/3 := by rw [abs_sub_comm]; exact hd'
    have h₃ : |G-β n^j * G| < δ/3 := by
      rw [show G-β n^j*G = (1-β n^j)*G by ring,abs_mul,abs_sub_comm]
      rw [Real.dist_eq] at hk'
      apply ((mul_le_mul_of_nonneg_left hGb (abs_nonneg _)).trans_lt
        (mul_lt_mul_of_pos_right hk' hB)).trans_le
      field_simp
      ring_nf
      exact le_rfl
    have hh := abs_add_le (F (a,x)-F (l n,A n x)) (F (l n,A n x)-G)
    have hhh := abs_add_le (F (a,x)-G) (G-β n^j*G)
    rw [sub_add_sub_cancel] at hh hhh
    linarith only [hh,hhh,h₁,h₂,h₃]
  have hresult := bndThmp_radial_limit_of_overlap (ha.trans hc) hX hρ hr0 hf0 har haf hpos0 hap
    hrz haz hmargin ham
    (hlimit (hr.of_le (by norm_num)) (fun n => (hn n).1.of_le (by norm_num))
      (fun j hj δ hδ => (hcomp j hj δ hδ).mono fun _ hn x hx => (hn x hx).1))
    (hlimit hf (fun n => (hn n).2.1)
      (fun j hj δ hδ => (hcomp j hj δ hδ).mono fun _ hn x hx => (hn x hx).2))
  refine hresult.congr (fun n => ?_)
  apply bnc07_ckNorm_congr
  intro d hd
  have hBij {F : ℝ → ℝ} {a b : ℝ} (hab : a < b)
      (hf : ContDiffOn ℝ 3 F (Icc a b)) (hp : ∀ x ∈ Icc a b, 0 < derivWithin F (Icc a b) x)
      (h₀ : F a = 0) : BijOn F (Icc a b) (Icc 0 (F b)) :=
    by
      have hmono : StrictMonoOn F (Icc a b) :=
        strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc _ _) hf.continuousOn
          (fun x hx => ((hf.differentiableOn (by norm_num) x (interior_subset hx)).hasDerivWithinAt).mono
            interior_subset) (fun x hx => hp x (interior_subset hx))
      have him := hf.continuousOn.image_Icc_of_monotoneOn hab.le hmono.monotoneOn
      rw [h₀] at him
      exact ⟨him ▸ mapsTo_image _ _,hmono.injOn,him ▸ surjOn_image _ _⟩
  have hnew := hBij (hX n) (har n) (hap n) (haz n)
  have hold := hBij ((hZl n).trans_le (min_le_right _ _)) (hn n).1 (hn n).2.2.1 (hn n).2.2.2.1
  have hd' : d ∈ Icc 0 ((rn n ∘ A n) (X n)) := ⟨hd.1,hd.2.trans (ham n)⟩
  have hrel := bndThmp_radial_datum_reparam (φI := fn n ∘ A n) (φJ := fn n) (hmd n)
    hnew.surjOn hold.injOn (fun _ _ => rfl) (fun _ _ => rfl) hd'
  exact congrArg (fun x => x - coneDatum a a H r f d) hrel.symm

end CriticalCollapse.Cond
