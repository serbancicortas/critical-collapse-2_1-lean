module
public import Mathlib
public import CriticalCollapse.Proofs.GGGou2.FormalRelations
public import CriticalCollapse.Proofs.Ode4.BN08JetTransport
public import CriticalCollapse.Proofs.Model2.Restrict
public import CriticalCollapse.Proofs.Calc.Schwarz
public import CriticalCollapse.Proofs.GT03.ConstraintPropagation
public import CriticalCollapse.Proofs.CentreExt.RhoTCoordinates
public import CriticalCollapse.Model.IsDoubleNullSolution
@[expose] public section
namespace CriticalCollapse.Gt36Q.Gluing
open Set Calc Ode4 Filter Topology
open Set
/-- Graph node GT-20, singular homogeneous selection step: if `r(a)=0`, `r>0` after `a`, and the continuous bounded-at-centre jet difference solves `2r z' + r' z = 0`, then it vanishes after the centre. The conserved quantity is `r*z^2`; no asymptotic comparison `r ~ v-a` or additional initial scalar jet is needed. -/
theorem gt20_singularHomogeneous_unique {a b : ℝ} {r z r' z' : ℝ → ℝ} (hr : ContinuousOn r (Icc a b)) (hz : ContinuousOn z (Icc a b))
    (hrzero : r a = 0) (hrpos : ∀ x ∈ Ioc a b, 0 < r x) (hdr : ∀ x ∈ Ioo a b, HasDerivAt r (r' x) x)
    (hdz : ∀ x ∈ Ioo a b, HasDerivAt z (z' x) x) (hode : ∀ x ∈ Ioo a b, 2 * r x * z' x + r' x * z x = 0) :
    ∀ x ∈ Ioc a b, z x = 0 := by
  let W : ℝ → ℝ := fun x => r x * z x ^ 2
  have hW : ContinuousOn W (Icc a b) := hr.mul (hz.pow 2)
  have hWzero : W a = 0 := by simp [W, hrzero]
  have hWD : ∀ x ∈ Ioo a b, HasDerivAt W 0 x := by
    intro x hx
    convert (hdr x hx).mul ((hdz x hx).pow 2) using 1
    dsimp [W]
    have h := hode x hx
    have he := congrArg (fun t : ℝ => t * z x) h
    symm
    simpa only [pow_one] using (show r' x * z x ^ 2 + r x * (2 * z x * z' x) = 0 by nlinarith [he])
  intro x hx
  have hcont : ContinuousOn W (Icc a x) := hW.mono (Icc_subset_Icc_right hx.2)
  obtain ⟨ξ, _, he⟩ := exists_hasDerivAt_eq_slope W (fun _ => 0) hx.1 hcont
    (fun y hy => hWD y ⟨hy.1, hy.2.trans_le hx.2⟩)
  have hden : x - a ≠ 0 := sub_ne_zero.mpr hx.1.ne'
  have heq := (eq_div_iff hden).mp he
  rw [hWzero] at heq
  have hprod : r x * z x ^ 2 = 0 := by change W x = 0; linarith
  have hzsq : z x ^ 2 = 0 := (mul_eq_zero.mp hprod).resolve_left (hrpos x hx).ne'
  exact (sq_eq_zero_iff).mp hzsq
/-- Graph node GT-20, regular transport uniqueness: continuous jets with the same interior derivative and the same centre value agree on the closed outgoing segment. -/
theorem gt20_regularTransport_unique {a b : ℝ} {f g F : ℝ → ℝ} (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b))
    (hdf : ∀ x ∈ Ioo a b, HasDerivAt f (F x) x) (hdg : ∀ x ∈ Ioo a b, HasDerivAt g (F x) x) (hinit : f a = g a) :
    EqOn f g (Icc a b) := by
  intro x hx
  rcases hx.1.eq_or_lt with he | hax
  · simpa only [← he] using hinit
  have hd : ∀ y ∈ Ioo a x, HasDerivAt (fun t => f t - g t) 0 y := by
    intro y hy
    convert! (hdf y ⟨hy.1, hy.2.trans_le hx.2⟩).sub
      (hdg y ⟨hy.1, hy.2.trans_le hx.2⟩) using 1
    simp
  obtain ⟨_, _, hs⟩ := exists_hasDerivAt_eq_slope (fun t => f t - g t) (fun _ => 0)
    hax ((hf.sub hg).mono (Icc_subset_Icc_right hx.2)) hd
  have he := (eq_div_iff (sub_ne_zero.mpr hax.ne')).mp hs
  rw [hinit] at he
  linarith
/-- Graph node GT-20, trace calculus: the tangential derivative along the shared outgoing segment is the frozen partialV within the original side domain. -/
theorem gt20_trace_derivative {D : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ} {a c b v : ℝ} (htrace : ∀ t ∈ Icc c b, (a, t) ∈ D) (_hv : v ∈ Icc c b)
    (hf : DifferentiableWithinAt ℝ f D (a, v)) : HasDerivWithinAt (fun t => f (a, t)) (partialV D f (a, v)) (Icc c b) v := by
  exact hf.hasFDerivWithinAt.comp_hasDerivWithinAt v
    ((hasDerivWithinAt_const v (Icc c b) a).prodMk (hasDerivWithinAt_id v (Icc c b))) htrace
/-- Graph node GT-20, trace calculus: fields agreeing on the outgoing interface have equal tangential derivatives there, including the one-sided centre endpoint. -/
theorem gt20_tangential_eq {DL DR : Set (ℝ × ℝ)} {f g : ℝ × ℝ → ℝ} {a c b : ℝ} (hab : c < b)
    (hL : ∀ t ∈ Icc c b, (a, t) ∈ DL) (hR : ∀ t ∈ Icc c b, (a, t) ∈ DR) (hf : DifferentiableOn ℝ f DL) (hg : DifferentiableOn ℝ g DR)
    (heq : ∀ t ∈ Icc c b, f (a, t) = g (a, t)) : ∀ t ∈ Icc c b, partialV DL f (a, t) = partialV DR g (a, t) := by
  intro t ht
  have hdL := gt20_trace_derivative hL ht (hf _ (hL t ht))
  have hdR := gt20_trace_derivative hR ht (hg _ (hR t ht))
  exact (uniqueDiffOn_Icc hab t ht).eq_deriv _ hdL (hdR.congr_of_mem heq ht)
open Set Calc Ode4 Filter Topology
/-- The finite Leibniz convolution of two normal-jet sequences, used in GT-20's differentiated system. -/
noncomputable def normalJetProduct (n : ℕ) (F G : ℕ → ℝ) : ℝ :=
  ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * F i * G (n - i)
/-- Graph node GT-20, all-order within-domain Leibniz rule: pure normal jets of a product are the finite Leibniz convolution, on closed one-sided rectangles as well as open ones. -/
theorem gt20_normalJet_product {I J : Set ℝ} {n : ℕ} {f g : ℝ × ℝ → ℝ} (hI : I.OrdConnected) (hIn : I.Nontrivial)
    (hQ : UniqueDiffOn ℝ (I ×ˢ J)) (hf : ContDiffOn ℝ n f (I ×ˢ J)) (hg : ContDiffOn ℝ n g (I ×ˢ J))
    {p : ℝ × ℝ} (hp : p ∈ I ×ˢ J) : ((partialU (I ×ˢ J))^[n] (fun q => f q * g q)) p =
    normalJetProduct n (fun i => ((partialU (I ×ˢ J))^[i] f) p) (fun i => ((partialU (I ×ˢ J))^[i] g) p) := by
  have hIU : UniqueDiffOn ℝ I := uniqueDiffOn_of_ordConnected hI hIn
  have hfs : ContDiffOn ℝ n (fun u => f (u, p.2)) I :=
    hf.comp (contDiffOn_id.prodMk contDiffOn_const) (fun u hu => ⟨hu, hp.2⟩)
  have hgs : ContDiffOn ℝ n (fun u => g (u, p.2)) I :=
    hg.comp (contDiffOn_id.prodMk contDiffOn_const) (fun u hu => ⟨hu, hp.2⟩)
  rw [GGGou2.iterate_partialU_edge hIU hQ hp.2 n (hf.mul hg) p.1 hp.1]
  change iteratedDerivWithin n ((fun u => f (u, p.2)) * (fun u => g (u, p.2))) I p.1 = _
  rw [iteratedDerivWithin_mul hp.1 hIU (hfs p.1 hp.1) (hgs p.1 hp.1)]
  unfold normalJetProduct
  apply Finset.sum_congr rfl
  intro i hi
  have hin : i ≤ n := by simpa only [Finset.mem_range, Nat.lt_succ_iff] using hi
  dsimp only
  rw [← GGGou2.iterate_partialU_edge hIU hQ hp.2 i (hf.of_le (by exact_mod_cast hin)) p.1 hp.1,
    ← GGGou2.iterate_partialU_edge hIU hQ hp.2 (n - i)
      (hg.of_le (by exact_mod_cast (Nat.sub_le n i))) p.1 hp.1]
/-- Graph node GT-20, algebra of the differentiated system: matching normal jets gives matching product jets through the same order. -/
theorem gt20_normalJetProduct_congr {n : ℕ} {F G F' G' : ℕ → ℝ} (hF : ∀ i ≤ n, F i = F' i) (hG : ∀ i ≤ n, G i = G' i) :
    normalJetProduct n F G = normalJetProduct n F' G' := by
  unfold normalJetProduct
  apply Finset.sum_congr rfl
  intro i hi
  have hin : i ≤ n := by simpa only [Finset.mem_range, Nat.lt_succ_iff] using hi
  rw [hF i hin, hG (n-i) (Nat.sub_le n i)]
/-- Graph node GT-20, isolation of the top scalar jet: when lower jets agree, a differentiated product difference contains only its undifferentiated first factor times the highest second-factor difference. -/
theorem gt20_normalJetProduct_top_difference {n : ℕ} {F G F' G' : ℕ → ℝ} (hF : ∀ i ≤ n, F i = F' i) (hG : ∀ i < n, G i = G' i) :
    normalJetProduct n F G - normalJetProduct n F' G' = F 0 * (G n - G' n) := by
  unfold normalJetProduct
  rw [Finset.sum_range_succ', Finset.sum_range_succ']
  have he : (∑ i ∈ Finset.range n, (n.choose (i+1) : ℝ) * F (i+1) * G (n-(i+1))) =
      ∑ i ∈ Finset.range n, (n.choose (i+1) : ℝ) * F' (i+1) * G' (n-(i+1)) := by
    apply Finset.sum_congr rfl
    intro i hi
    have hin : i < n := Finset.mem_range.mp hi
    rw [hF (i+1) (by omega), hG (n-(i+1)) (by omega)]
  rw [he, ← hF 0 (Nat.zero_le n)]
  simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero]
  ring
/-- Graph node GT-20, differentiated-system sources: away from the centre, a C^k frozen solution has C^(k-1) scalar/log-lapse mixed forcing and C^k radius forcing. This is the all-order version of the landed BN-08 source lemma. -/
theorem gt20_sources {k : ℕ} {Λ : ℝ} {D : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ} (hsol : IsDoubleNullSolution k Λ D Ω2 r φ)
    (hrpos : ∀ p ∈ D, 0 < r p) : ContDiffOn ℝ (k - 1 : ℕ) (bn08PhiSource D r φ) D ∧
    ContDiffOn ℝ (k - 1 : ℕ) (bn08LogSource Λ D Ω2 φ) D ∧ ContDiffOn ℝ k (bn08RadiusSource Λ Ω2 r) D ∧
    EqOn (partialU D (partialV D φ)) (bn08PhiSource D r φ) D ∧ EqOn (partialU D (partialV D (fun p => Real.log (Ω2 p)))) (bn08LogSource Λ D Ω2 φ) D ∧
    EqOn (partialU D (partialV D r)) (bn08RadiusSource Λ Ω2 r) D := by
  obtain ⟨hk, hD, hΩ, hr, hφ, hΩpos, heqs⟩ := hsol
  have hφ' : ContDiffOn ℝ (k - 1 + 1 : ℕ) φ D := hφ.of_le (by norm_cast; omega)
  have hr' : ContDiffOn ℝ (k - 1 + 1 : ℕ) r D := hr.of_le (by norm_cast; omega)
  have hP := contDiffOn_partialU hD hφ'
  have hQ := contDiffOn_partialV hD hφ'
  have hA := contDiffOn_partialU hD hr'
  have hB := contDiffOn_partialV hD hr'
  have hΩ' : ContDiffOn ℝ (k - 1 : ℕ) Ω2 D := hΩ.of_le (by norm_cast; omega)
  have hr₀ : ContDiffOn ℝ (k - 1 : ℕ) r D := hr.of_le (by norm_cast; omega)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ((hA.mul hQ).add (hB.mul hP)).neg.div (contDiffOn_const.mul hr₀)
      (fun p hp => mul_ne_zero (by norm_num) (hrpos p hp).ne')
  · exact (hP.neg.mul hQ).add ((contDiffOn_const.mul hΩ').div_const 2)
  · exact ((contDiffOn_const.mul hΩ).mul (hr.of_le (by norm_cast; omega))).div_const 2
  · intro p hp
    have hw := (heqs p hp).1
    dsimp [bn08PhiSource]
    apply (eq_div_iff (mul_ne_zero (by norm_num) (hrpos p hp).ne')).mpr
    linear_combination hw
  · intro p hp
    have hw := (heqs p hp).2.2.1
    dsimp [bn08LogSource]
    linarith
  · intro p hp
    have hw := (heqs p hp).2.1
    dsimp [bn08RadiusSource]
    linarith
/-- Graph node GT-20, highest-order transport existence: on any positive-radius rectangle in a side domain, every pure normal jet through the source order has its actual tangential derivative, including the top jet that is only continuous a priori. The asymmetric Schwarz gain comes from landed GG-GOU, and no C^(k+1) assumption on the scalar or lapse is introduced. -/
theorem gt20_all_order_transport {I J : Set ℝ} {k : ℕ} {Λ : ℝ} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hI : I.OrdConnected) (hJ : J.OrdConnected) (hIn : I.Nontrivial) (hJn : J.Nontrivial) (hsol : IsDoubleNullSolution k Λ (I ×ˢ J) Ω2 r φ)
    (hrpos : ∀ p ∈ I ×ˢ J, 0 < r p) : (∀ n : ℕ, n + 1 ≤ k → ∀ p ∈ I ×ˢ J,
    HasDerivWithinAt (fun v => ((partialU (I ×ˢ J))^[n + 1] φ) (p.1, v)) (((partialU (I ×ˢ J))^[n] (bn08PhiSource (I ×ˢ J) r φ)) p) J p.2 ∧
    HasDerivWithinAt (fun v => ((partialU (I ×ˢ J))^[n + 1] (fun q => Real.log (Ω2 q))) (p.1, v)) (((partialU (I ×ˢ J))^[n] (bn08LogSource Λ (I ×ˢ J) Ω2 φ)) p) J p.2) ∧
    (∀ n : ℕ, n + 1 ≤ k + 1 → ∀ p ∈ I ×ˢ J, HasDerivWithinAt (fun v => ((partialU (I ×ˢ J))^[n + 1] r) (p.1, v))
    (((partialU (I ×ˢ J))^[n] (bn08RadiusSource Λ Ω2 r)) p) J p.2) := by
  let D := I ×ˢ J
  obtain ⟨hF, hG, hH, heφ, heω, her⟩ := gt20_sources hsol hrpos
  have hD := hsol.2.1
  have hcl := (bn08_rectangle_calculus hI hJ hIn hJn).2
  have hφ2 : ContDiffOn ℝ 2 φ D := hsol.2.2.2.2.1.of_le (by exact_mod_cast hsol.1)
  have hω : ContDiffOn ℝ k (fun p => Real.log (Ω2 p)) D :=
    hsol.2.2.1.log (fun p hp => (hsol.2.2.2.2.2.1 p hp).ne')
  have hω2 : ContDiffOn ℝ 2 (fun p => Real.log (Ω2 p)) D := hω.of_le (by exact_mod_cast hsol.1)
  have hr2 : ContDiffOn ℝ 2 r D := hsol.2.2.2.1.of_le
    (by exact_mod_cast (show 2 ≤ k + 1 by have := hsol.1; omega))
  have base {f H : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 2 f D)
      (he : EqOn (partialU D (partialV D f)) H D) :
      ∀ p ∈ D, HasDerivWithinAt (fun v => partialU D f (p.1, v)) (H p) J p.2 := by
    intro p hp
    have hd := Calc.hasDerivWithinAt_slice_partialV hp.1
      ((contDiffOn_partialU hD hf).differentiableOn one_ne_zero p hp)
    have hm := partialV_partialU_comm hD hcl hf hp
    rw [hm, he hp] at hd
    exact hd
  constructor
  · intro n hn p hp
    exact ⟨GGGou2.pureU_mixed_derivative hI hJ hIn hD n
      (hsol.2.2.2.2.1.of_le (by exact_mod_cast hn))
      (hF.of_le (by exact_mod_cast (show n ≤ k - 1 by omega))) (base hφ2 heφ) p hp,
      GGGou2.pureU_mixed_derivative hI hJ hIn hD n
      (hω.of_le (by exact_mod_cast hn))
      (hG.of_le (by exact_mod_cast (show n ≤ k - 1 by omega))) (base hω2 heω) p hp⟩
  · intro n hn p hp
    exact GGGou2.pureU_mixed_derivative hI hJ hIn hD n
      (hsol.2.2.2.1.of_le (by exact_mod_cast hn))
      (hH.of_le (by exact_mod_cast (show n ≤ k by omega))) (base hr2 her) p hp
/-- Graph node GT-20, localization of normal jets: restricting a source side to a full dimensional patch preserves every pure normal jet through the source regularity order. -/
theorem gt20_iterate_partialU_subset {D Q : Set (ℝ × ℝ)} (hQD : Q ⊆ D) (hQ : UniqueDiffOn ℝ Q) (hD : UniqueDiffOn ℝ D) (j : ℕ) :
    ∀ {f : ℝ × ℝ → ℝ}, ContDiffOn ℝ j f D → EqOn ((partialU Q)^[j] f) ((partialU D)^[j] f) Q := by
  induction j with
  | zero => intro f _ p _; rfl
  | succ j ih =>
    intro f hf p hp
    have hf1 : ContDiffOn ℝ 1 f D := hf.of_le (by norm_cast; omega)
    have he : EqOn (partialU Q f) (partialU D f) Q := fun q hq =>
      Model2.partialU_subset hQD hQ hq (hf1.differentiableOn one_ne_zero q (hQD hq))
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    exact (GGGou2.iterate_partialU_congr j he hp).trans
      (ih (contDiffOn_partialU hD hf) hp)
/-- Graph node GT-20, top-order gain on a patch of an arbitrary source side. The jets are those of the ORIGINAL side, not just the restricted rectangle. Scalar and log-lapse orders run through k, and the radius through k+1; no additional scalar/lapse derivative is assumed. -/
theorem gt20_transport_on_patch {I J : Set ℝ} {S : Set (ℝ × ℝ)} {k : ℕ} {Λ : ℝ} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hI : I.OrdConnected) (hJ : J.OrdConnected) (hIn : I.Nontrivial) (hJn : J.Nontrivial) (hsol : IsDoubleNullSolution k Λ S Ω2 r φ)
    (hpatch : I ×ˢ J ⊆ S) (hrpos : ∀ p ∈ I ×ˢ J, 0 < r p) : (∀ n : ℕ, n + 1 ≤ k → ∀ p ∈ I ×ˢ J,
    HasDerivWithinAt (fun v => ((partialU S)^[n + 1] φ) (p.1, v)) (((partialU (I ×ˢ J))^[n] (bn08PhiSource (I ×ˢ J) r φ)) p) J p.2 ∧
    HasDerivWithinAt (fun v => ((partialU S)^[n + 1] (fun q => Real.log (Ω2 q))) (p.1, v)) (((partialU (I ×ˢ J))^[n] (bn08LogSource Λ (I ×ˢ J) Ω2 φ)) p) J p.2) ∧
    (∀ n : ℕ, n + 1 ≤ k + 1 → ∀ p ∈ I ×ˢ J, HasDerivWithinAt (fun v => ((partialU S)^[n + 1] r) (p.1, v))
    (((partialU (I ×ˢ J))^[n] (bn08RadiusSource Λ Ω2 r)) p) J p.2) := by
  have hQ := (bn08_rectangle_calculus hI hJ hIn hJn).1
  have hres := Model2.isDoubleNullSolution_mono hsol hpatch hQ
  have htr := gt20_all_order_transport hI hJ hIn hJn hres hrpos
  have hω := hsol.2.2.1.log (fun p hp => (hsol.2.2.2.2.2.1 p hp).ne')
  constructor
  · intro n hn p hp
    have heφ := gt20_iterate_partialU_subset hpatch hQ hsol.2.1 (n + 1)
      (hsol.2.2.2.2.1.of_le (by exact_mod_cast hn))
    have heω := gt20_iterate_partialU_subset hpatch hQ hsol.2.1 (n + 1)
      (hω.of_le (by exact_mod_cast hn))
    exact ⟨(htr.1 n hn p hp).1.congr (fun v hv => (heφ (show (p.1, v) ∈ I ×ˢ J from ⟨hp.1, hv⟩)).symm) (heφ hp).symm,
      (htr.1 n hn p hp).2.congr (fun v hv => (heω (show (p.1, v) ∈ I ×ˢ J from ⟨hp.1, hv⟩)).symm) (heω hp).symm⟩
  · intro n hn p hp
    have her := gt20_iterate_partialU_subset hpatch hQ hsol.2.1 (n + 1)
      (hsol.2.2.2.1.of_le (by exact_mod_cast hn))
    exact (htr.2 n hn p hp).congr (fun v hv => (her (show (p.1, v) ∈ I ×ˢ J from ⟨hp.1, hv⟩)).symm) (her hp).symm
/-- Graph node GT-20, linearity of normal jets: normal differentiation distributes over addition at every available order. -/
theorem gt20_normalJet_add {D : Set (ℝ × ℝ)} (hD : UniqueDiffOn ℝ D) (n : ℕ) : ∀ {f g : ℝ × ℝ → ℝ}, ContDiffOn ℝ n f D → ContDiffOn ℝ n g D →
    ∀ p ∈ D, ((partialU D)^[n] (fun q => f q + g q)) p = ((partialU D)^[n] f) p + ((partialU D)^[n] g) p := by
  induction n with
  | zero => intro f g _ _ p _; rfl
  | succ n ih =>
    intro f g hf hg p hp
    have he : EqOn (partialU D (fun q => f q + g q))
        (fun q => partialU D f q + partialU D g q) D := fun q hq =>
      DoubleNull.partialU_add (hD q hq)
        (hf.differentiableOn (by simp) q hq)
        (hg.differentiableOn (by simp) q hq)
    rw [Function.iterate_succ_apply, GGGou2.iterate_partialU_congr n he hp,
      ih (contDiffOn_partialU hD hf) (contDiffOn_partialU hD hg) p hp,
      ← Function.iterate_succ_apply, ← Function.iterate_succ_apply]
/-- Graph node GT-20, linearity of normal jets: constant multiples commute with every available normal derivative. -/
theorem gt20_normalJet_const_mul {D : Set (ℝ × ℝ)} (hD : UniqueDiffOn ℝ D) (n : ℕ) (c : ℝ) : ∀ {f : ℝ × ℝ → ℝ}, ContDiffOn ℝ n f D → ∀ p ∈ D,
    ((partialU D)^[n] (fun q => c * f q)) p = c * ((partialU D)^[n] f) p := by
  induction n with
  | zero => intro f _ p _; rfl
  | succ n ih =>
    intro f hf p hp
    have he : EqOn (partialU D (fun q => c * f q))
        (fun q => c * partialU D f q) D := by
      intro q hq
      exact jetPartial_const_mul (hD q hq)
        (hf.differentiableOn (by simp) q hq) (1,0) c
    rw [Function.iterate_succ_apply, GGGou2.iterate_partialU_congr n he hp,
      ih (contDiffOn_partialU hD hf) p hp, ← Function.iterate_succ_apply]
/-- Graph node GT-20, the fully differentiated scalar transport equation: the exact Leibniz hierarchy through the highest scalar jet. It uses C^k of phi and C^(k-1) of its mixed forcing, so the top derivative is obtained from the equation without an extra premise. -/
theorem gt20_scalar_hierarchy {I J : Set ℝ} {k n : ℕ} {Λ : ℝ}
    {Ω2 r φ : ℝ × ℝ → ℝ}
    (hI : I.OrdConnected) (hIn : I.Nontrivial)
    (hsol : IsDoubleNullSolution k Λ (I ×ˢ J) Ω2 r φ)
    (hrpos : ∀ p ∈ I ×ˢ J, 0 < r p) (hn : n + 1 ≤ k)
    {p : ℝ × ℝ} (hp : p ∈ I ×ˢ J) :
    let U := partialU (I ×ˢ J)
    let V := partialV (I ×ˢ J)
    let jet := fun f i => (U^[i] f) p
    2 * normalJetProduct n (jet r) (jet (bn08PhiSource (I ×ˢ J) r φ)) =
      -normalJetProduct n (jet (U r)) (jet (V φ)) -
        normalJetProduct n (jet (V r)) (jet (U φ)) := by
  let D := I ×ˢ J
  have hD := hsol.2.1
  have hr : ContDiffOn ℝ (n + 1 : ℕ) r D := hsol.2.2.2.1.of_le
    (by exact_mod_cast (show n+1 ≤ k+1 by omega))
  have hφ : ContDiffOn ℝ (n + 1 : ℕ) φ D := hsol.2.2.2.2.1.of_le (by exact_mod_cast hn)
  have hA := contDiffOn_partialU hD hr
  have hB := contDiffOn_partialV hD hr
  have hP := contDiffOn_partialU hD hφ
  have hQ := contDiffOn_partialV hD hφ
  have hrn : ContDiffOn ℝ n r D := hr.of_le (by norm_cast; omega)
  obtain ⟨hF, _, _, heF, _, _⟩ := gt20_sources hsol hrpos
  have hFn : ContDiffOn ℝ n (bn08PhiSource D r φ) D :=
    hF.of_le (by exact_mod_cast (show n ≤ k-1 by omega))
  have he : EqOn (fun q => 2 * (r q * bn08PhiSource D r φ q))
      (fun q => -1 * (partialU D r q * partialV D φ q) +
        -1 * (partialV D r q * partialU D φ q)) D := by
    intro q hq
    have hw := (hsol.2.2.2.2.2.2 q hq).1
    rw [heF hq] at hw
    linarith
  have he' := GGGou2.iterate_partialU_congr n he hp
  rw [gt20_normalJet_const_mul hD n 2 (hrn.mul hFn) p hp,
    gt20_normalJet_add hD n (contDiffOn_const.mul (hA.mul hQ))
      (contDiffOn_const.mul (hB.mul hP)) p hp,
    gt20_normalJet_const_mul hD n (-1) (hA.mul hQ) p hp,
    gt20_normalJet_const_mul hD n (-1) (hB.mul hP) p hp,
    gt20_normalJet_product hI hIn hD hrn hFn hp,
    gt20_normalJet_product hI hIn hD hA hQ hp,
    gt20_normalJet_product hI hIn hD hB hP hp] at he'
  dsimp only
  change 2 * normalJetProduct n _ _ = -normalJetProduct n _ _ - normalJetProduct n _ _
  dsimp only [D] at he'
  linarith
/-- Graph node GT-20, the all-order log-lapse transport hierarchy: its n-th differentiated source depends on scalar jets through n+1 and lapse jets through n. -/
theorem gt20_log_hierarchy {I J : Set ℝ} {k n : ℕ} {Λ : ℝ}
    {Ω2 r φ : ℝ × ℝ → ℝ}
    (hI : I.OrdConnected) (hIn : I.Nontrivial)
    (hsol : IsDoubleNullSolution k Λ (I ×ˢ J) Ω2 r φ) (hn : n + 1 ≤ k)
    {p : ℝ × ℝ} (hp : p ∈ I ×ˢ J) :
    let U := partialU (I ×ˢ J)
    let V := partialV (I ×ˢ J)
    let jet := fun f i => (U^[i] f) p
    (U^[n] (bn08LogSource Λ (I ×ˢ J) Ω2 φ)) p =
      -normalJetProduct n (jet (U φ)) (jet (V φ)) +
        (Λ/2) * jet Ω2 n := by
  let D := I ×ˢ J
  have hD := hsol.2.1
  have hφ : ContDiffOn ℝ (n+1 : ℕ) φ D := hsol.2.2.2.2.1.of_le (by exact_mod_cast hn)
  have hΩ : ContDiffOn ℝ n Ω2 D := hsol.2.2.1.of_le
    (by exact_mod_cast (show n ≤ k by omega))
  have hP := contDiffOn_partialU hD hφ
  have hQ := contDiffOn_partialV hD hφ
  have he : EqOn (bn08LogSource Λ D Ω2 φ)
      (fun q => -1 * (partialU D φ q * partialV D φ q) + (Λ/2)*Ω2 q) D := by
    intro q _
    dsimp only [bn08LogSource]
    ring
  have he' := GGGou2.iterate_partialU_congr n he hp
  rw [gt20_normalJet_add hD n (contDiffOn_const.mul (hP.mul hQ))
      (contDiffOn_const.mul hΩ) p hp,
    gt20_normalJet_const_mul hD n (-1) (hP.mul hQ) p hp,
    gt20_normalJet_const_mul hD n (Λ/2) hΩ p hp,
    gt20_normalJet_product hI hIn hD hP hQ hp] at he'
  dsimp only [D] at he'
  dsimp only
  linarith
/-- Graph node GT-20, all-order tangential matching: equality of normal traces through n gives equality of their mixed tangential derivatives through n, including closed edge endpoints. -/
theorem gt20_tangential_normalJets {IL IR J : Set ℝ} {a v : ℝ} {n : ℕ} {f g : ℝ × ℝ → ℝ}
    (hIL : IL.OrdConnected) (hIR : IR.OrdConnected) (hJ : J.OrdConnected) (hILn : IL.Nontrivial) (hIRn : IR.Nontrivial) (hJn : J.Nontrivial)
    (haL : a ∈ IL) (haR : a ∈ IR) (hv : v ∈ J) (hf : ContDiffOn ℝ (n+1 : ℕ) f (IL ×ˢ J))
    (hg : ContDiffOn ℝ (n+1 : ℕ) g (IR ×ˢ J)) (he : ∀ i ≤ n, ∀ w ∈ J,
    ((partialU (IL ×ˢ J))^[i] f) (a,w) = ((partialU (IR ×ˢ J))^[i] g) (a,w)) : ∀ i ≤ n, ((partialU (IL ×ˢ J))^[i] (partialV (IL ×ˢ J) f)) (a,v) =
    ((partialU (IR ×ˢ J))^[i] (partialV (IR ×ˢ J) g)) (a,v) := by
  obtain ⟨hL, hLc⟩ := bn08_rectangle_calculus hIL hJ hILn hJn
  obtain ⟨hR, hRc⟩ := bn08_rectangle_calculus hIR hJ hIRn hJn
  have hJU := uniqueDiffOn_of_ordConnected hJ hJn
  intro i hi
  have hfi : ContDiffOn ℝ (i+1 : ℕ) f (IL ×ˢ J) := hf.of_le (by exact_mod_cast (show i+1 ≤ n+1 by omega))
  have hgi : ContDiffOn ℝ (i+1 : ℕ) g (IR ×ˢ J) := hg.of_le (by exact_mod_cast (show i+1 ≤ n+1 by omega))
  have hf1 := GGGou2.contDiffOn_iterate_partialU hL i 1
    (show ContDiffOn ℝ (1+i : ℕ) f (IL ×ˢ J) by simpa [Nat.add_comm] using hfi)
  have hg1 := GGGou2.contDiffOn_iterate_partialU hR i 1
    (show ContDiffOn ℝ (1+i : ℕ) g (IR ×ˢ J) by simpa [Nat.add_comm] using hgi)
  have hdL := Calc.hasDerivWithinAt_slice_partialV haL
    (hf1.differentiableOn one_ne_zero (a,v) ⟨haL,hv⟩)
  have hdR := Calc.hasDerivWithinAt_slice_partialV haR
    (hg1.differentiableOn one_ne_zero (a,v) ⟨haR,hv⟩)
  rw [GGGou2.iterate_partialU_partialV_comm hL hLc i hfi ⟨haL,hv⟩,
    GGGou2.iterate_partialU_partialV_comm hR hRc i hgi ⟨haR,hv⟩]
  exact (hJU v hv).eq_deriv _ hdL (hdR.congr_of_mem (he i hi) hv)
/-- Graph node GT-20, matching lower mixed scalar forcing: equality of the lower normal scalar traces forces equality of all lower differentiated mixed sources. -/
theorem gt20_lower_scalar_sources_eq {IL IR J : Set ℝ} {a v : ℝ} {k n : ℕ} {Λ : ℝ} {ΩL rL φL ΩR rR φR : ℝ × ℝ → ℝ}
    (hIL : IL.OrdConnected) (hIR : IR.OrdConnected) (hJ : J.OrdConnected) (hILn : IL.Nontrivial) (hIRn : IR.Nontrivial) (hJn : J.Nontrivial)
    (haL : a ∈ IL) (haR : a ∈ IR) (hv : v ∈ J) (hL : IsDoubleNullSolution k Λ (IL ×ˢ J) ΩL rL φL)
    (hR : IsDoubleNullSolution k Λ (IR ×ˢ J) ΩR rR φR) (hrL : ∀ p ∈ IL ×ˢ J, 0 < rL p) (hrR : ∀ p ∈ IR ×ˢ J, 0 < rR p)
    (hn : n ≤ k) (he : ∀ i ≤ n, ∀ w ∈ J,
    ((partialU (IL ×ˢ J))^[i] φL) (a,w) = ((partialU (IR ×ˢ J))^[i] φR) (a,w)) : ∀ i < n,
    ((partialU (IL ×ˢ J))^[i] (bn08PhiSource (IL ×ˢ J) rL φL)) (a,v) = ((partialU (IR ×ˢ J))^[i] (bn08PhiSource (IR ×ˢ J) rR φR)) (a,v) := by
  have htrL := gt20_all_order_transport hIL hJ hILn hJn hL hrL
  have htrR := gt20_all_order_transport hIR hJ hIRn hJn hR hrR
  intro i hi
  have hik : i+1 ≤ k := by omega
  have hdL := (htrL.1 i hik (a,v) ⟨haL,hv⟩).1
  have hdR := (htrR.1 i hik (a,v) ⟨haR,hv⟩).1
  exact (uniqueDiffOn_of_ordConnected hJ hJn v hv).eq_deriv _ hdL
    (hdR.congr_of_mem (he (i+1) (by omega)) hv)
/-- Graph node GT-20, the all-order singular difference equation. After lower normal jets match, the actual frozen scalar equations give 2r Z' + r_v Z = 0 for the next jet difference. This is derived at every finite order, including the top order. -/
theorem gt20_scalar_next_difference {IL IR J : Set ℝ} {a v : ℝ} {k n : ℕ} {Λ : ℝ}
    {ΩL rL φL ΩR rR φR : ℝ × ℝ → ℝ}
    (hIL : IL.OrdConnected) (hIR : IR.OrdConnected) (hJ : J.OrdConnected)
    (hILn : IL.Nontrivial) (hIRn : IR.Nontrivial) (hJn : J.Nontrivial)
    (haL : a ∈ IL) (haR : a ∈ IR) (hv : v ∈ J)
    (hL : IsDoubleNullSolution k Λ (IL ×ˢ J) ΩL rL φL)
    (hR : IsDoubleNullSolution k Λ (IR ×ˢ J) ΩR rR φR)
    (hrL : ∀ p ∈ IL ×ˢ J, 0 < rL p) (hrR : ∀ p ∈ IR ×ˢ J, 0 < rR p)
    (hn : n+1 ≤ k)
    (her : ∀ i ≤ n+1, ∀ w ∈ J,
      ((partialU (IL ×ˢ J))^[i] rL) (a,w) = ((partialU (IR ×ˢ J))^[i] rR) (a,w))
    (heφ : ∀ i ≤ n, ∀ w ∈ J,
      ((partialU (IL ×ˢ J))^[i] φL) (a,w) = ((partialU (IR ×ˢ J))^[i] φR) (a,w)) :
    let UL := partialU (IL ×ˢ J)
    let UR := partialU (IR ×ˢ J)
    2*rL (a,v) * ((UL^[n] (bn08PhiSource (IL ×ˢ J) rL φL)) (a,v) -
      (UR^[n] (bn08PhiSource (IR ×ˢ J) rR φR)) (a,v)) +
      partialV (IL ×ˢ J) rL (a,v) *
        ((UL^[n+1] φL) (a,v) - (UR^[n+1] φR) (a,v)) = 0 := by
  let UL := partialU (IL ×ˢ J)
  let UR := partialU (IR ×ˢ J)
  let VL := partialV (IL ×ˢ J)
  let VR := partialV (IR ×ˢ J)
  let jetL := fun f i => (UL^[i] f) (a,v)
  let jetR := fun f i => (UR^[i] f) (a,v)
  have hφLc : ContDiffOn ℝ (n+1 : ℕ) φL (IL ×ˢ J) := hL.2.2.2.2.1.of_le (by exact_mod_cast hn)
  have hφRc : ContDiffOn ℝ (n+1 : ℕ) φR (IR ×ˢ J) := hR.2.2.2.2.1.of_le (by exact_mod_cast hn)
  have hrLc : ContDiffOn ℝ (n+1 : ℕ) rL (IL ×ˢ J) := hL.2.2.2.1.of_le
    (by exact_mod_cast (show n+1 ≤ k+1 by omega))
  have hrRc : ContDiffOn ℝ (n+1 : ℕ) rR (IR ×ˢ J) := hR.2.2.2.1.of_le
    (by exact_mod_cast (show n+1 ≤ k+1 by omega))
  have hVφ := gt20_tangential_normalJets hIL hIR hJ hILn hIRn hJn haL haR hv hφLc hφRc heφ
  have hVr := gt20_tangential_normalJets hIL hIR hJ hILn hIRn hJn haL haR hv hrLc hrRc
    (fun i hi w hw => her i (by omega) w hw)
  have hF := gt20_lower_scalar_sources_eq hIL hIR hJ hILn hIRn hJn haL haR hv
    hL hR hrL hrR (by omega : n ≤ k) heφ
  have hleft := gt20_normalJetProduct_top_difference
    (fun i hi => her i (by omega) v hv) hF
  have hA := gt20_normalJetProduct_congr
    (F := jetL (UL rL)) (F' := jetR (UR rR))
    (G := jetL (VL φL)) (G' := jetR (VR φR))
    (fun i hi => by
      simpa only [jetL, jetR, UL, UR, Function.iterate_succ_apply] using her (i+1) (by omega) v hv)
    hVφ
  have hright := gt20_normalJetProduct_top_difference hVr
    (G := jetL (UL φL)) (G' := jetR (UR φR))
    (fun i hi => by
      simpa only [jetL, jetR, UL, UR, Function.iterate_succ_apply] using heφ (i+1) (by omega) v hv)
  have hHL := gt20_scalar_hierarchy hIL hILn hL hrL hn (p := (a,v)) ⟨haL,hv⟩
  have hHR := gt20_scalar_hierarchy hIR hIRn hR hrR hn (p := (a,v)) ⟨haR,hv⟩
  change 2*normalJetProduct n (jetL rL) (jetL (bn08PhiSource (IL ×ˢ J) rL φL)) =
    -normalJetProduct n (jetL (UL rL)) (jetL (VL φL)) -
    normalJetProduct n (jetL (VL rL)) (jetL (UL φL)) at hHL
  change 2*normalJetProduct n (jetR rR) (jetR (bn08PhiSource (IR ×ˢ J) rR φR)) =
    -normalJetProduct n (jetR (UR rR)) (jetR (VR φR)) -
    normalJetProduct n (jetR (VR rR)) (jetR (UR φR)) at hHR
  change normalJetProduct n (jetL rL) (jetL (bn08PhiSource (IL ×ˢ J) rL φL)) -
    normalJetProduct n (jetR rR) (jetR (bn08PhiSource (IR ×ˢ J) rR φR)) =
    rL (a,v) * (jetL (bn08PhiSource (IL ×ˢ J) rL φL) n -
      jetR (bn08PhiSource (IR ×ˢ J) rR φR) n) at hleft
  change normalJetProduct n (jetL (VL rL)) (jetL (UL φL)) -
    normalJetProduct n (jetR (VR rR)) (jetR (UR φR)) =
    VL rL (a,v) * (jetL (UL φL) n - jetR (UR φR) n) at hright
  dsimp only
  change 2*rL (a,v) * (jetL (bn08PhiSource (IL ×ˢ J) rL φL) n -
    jetR (bn08PhiSource (IR ×ˢ J) rR φR) n) +
    VL rL (a,v) * ((UL^[n+1] φL) (a,v) - (UR^[n+1] φR) (a,v)) = 0
  rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
  change 2*rL (a,v) * (jetL (bn08PhiSource (IL ×ˢ J) rL φL) n -
    jetR (bn08PhiSource (IR ×ˢ J) rR φR) n) +
    VL rL (a,v) * (jetL (UL φL) n - jetR (UR φR) n) = 0
  nlinarith [hA, hleft, hright, hHL, hHR]
/-- Local geometry used in the punctured-interface steps of GT-20. The two original sides contain positive-radius rectangles with a common tangential neighbourhood. This is a helper carrier; its existence must be discharged from the chosen source domains. -/
structure InterfacePatch (DL DR : Set (ℝ × ℝ)) (rL rR : ℝ × ℝ → ℝ) (a v : ℝ) where
  IL : Set ℝ
  IR : Set ℝ
  J : Set ℝ
  ordL : IL.OrdConnected
  ordR : IR.OrdConnected
  ordJ : J.OrdConnected
  nontrivL : IL.Nontrivial
  nontrivR : IR.Nontrivial
  nontrivJ : J.Nontrivial
  memL : a ∈ IL
  memR : a ∈ IR
  nhdsJ : J ∈ nhds v
  subsetL : IL ×ˢ J ⊆ DL
  subsetR : IR ×ˢ J ⊆ DR
  positiveL : ∀ p ∈ IL ×ˢ J, 0 < rL p
  positiveR : ∀ p ∈ IR ×ˢ J, 0 < rR p
/-- Graph node GT-20, propagation of the next scalar jet on original centre domains. All lower-jet hypotheses are induction inputs. The singular equation is DERIVED from the frozen solutions on local patches, and boundedness at the centre proves the next equality without prescribing a scalar vertex jet. -/
theorem gt20_scalar_next_on_domain {DL DR : Set (ℝ × ℝ)} {a b Λ : ℝ} {k n : ℕ} {ΩL rL φL ΩR rR φR : ℝ × ℝ → ℝ} (hab : a < b)
    (hL : IsDoubleNullSolution k Λ DL ΩL rL φL) (hR : IsDoubleNullSolution k Λ DR ΩR rR φR)
    (htraceL : ∀ v ∈ Icc a b, (a,v) ∈ DL) (htraceR : ∀ v ∈ Icc a b, (a,v) ∈ DR) (hpatch : ∀ v ∈ Ioo a b, Nonempty (InterfacePatch DL DR rL rR a v))
    (hn : n+1 ≤ k) (hrzero : rL (a,a) = 0) (hrpos : ∀ v ∈ Ioc a b, 0 < rL (a,v)) (her : ∀ i ≤ n+1, ∀ v ∈ Icc a b,
    ((partialU DL)^[i] rL) (a,v) = ((partialU DR)^[i] rR) (a,v)) (heφ : ∀ i ≤ n, ∀ v ∈ Icc a b,
    ((partialU DL)^[i] φL) (a,v) = ((partialU DR)^[i] φR) (a,v)) : ∀ v ∈ Icc a b, ((partialU DL)^[n+1] φL) (a,v) =
    ((partialU DR)^[n+1] φR) (a,v) := by
  let ZL := fun v => ((partialU DL)^[n+1] φL) (a,v)
  let ZR := fun v => ((partialU DR)^[n+1] φR) (a,v)
  have hφL : ContDiffOn ℝ (n+1 : ℕ) φL DL := hL.2.2.2.2.1.of_le (by exact_mod_cast hn)
  have hφR : ContDiffOn ℝ (n+1 : ℕ) φR DR := hR.2.2.2.2.1.of_le (by exact_mod_cast hn)
  have hrL : ContDiffOn ℝ (n+1 : ℕ) rL DL := hL.2.2.2.1.of_le
    (by exact_mod_cast (show n+1 ≤ k+1 by omega))
  have hrR : ContDiffOn ℝ (n+1 : ℕ) rR DR := hR.2.2.2.1.of_le
    (by exact_mod_cast (show n+1 ≤ k+1 by omega))
  have hZLc : ContinuousOn ZL (Icc a b) :=
    (GGGou2.contDiffOn_iterate_partialU hL.2.1 (n+1) 0 (by simpa using hφL)).continuousOn.comp
      (continuous_const.prodMk continuous_id).continuousOn htraceL
  have hZRc : ContinuousOn ZR (Icc a b) :=
    (GGGou2.contDiffOn_iterate_partialU hR.2.1 (n+1) 0 (by simpa using hφR)).continuousOn.comp
      (continuous_const.prodMk continuous_id).continuousOn htraceR
  have hrd : ∀ v ∈ Ioo a b, HasDerivAt (fun v => rL (a,v)) (partialV DL rL (a,v)) v := by
    intro v hv
    exact (gt20_trace_derivative htraceL (Ioo_subset_Icc_self hv)
      (hrL.differentiableOn (by simp) (a,v) (htraceL v (Ioo_subset_Icc_self hv)))).hasDerivAt
        (Icc_mem_nhds hv.1 hv.2)
  have hstep : ∀ v ∈ Ioo a b,
      HasDerivAt ZL (deriv ZL v) v ∧ HasDerivAt ZR (deriv ZR v) v ∧
      2*rL (a,v)*(deriv ZL v-deriv ZR v) +
        partialV DL rL (a,v)*(ZL v-ZR v) = 0 := by
    intro v hv
    obtain ⟨P⟩ := hpatch v hv
    let J := P.J ∩ Icc a b
    have hJ : J.OrdConnected := P.ordJ.inter ordConnected_Icc
    have hJnhds : J ∈ nhds v := Filter.inter_mem P.nhdsJ (Icc_mem_nhds hv.1 hv.2)
    have hvJ : v ∈ J := mem_of_mem_nhds hJnhds
    have hJn : J.Nontrivial := by
      obtain ⟨l, r, hvint, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp hJnhds
      refine ⟨v, hvJ, (v+r)/2, hsub ?_, ?_⟩
      · exact ⟨by linarith [hvint.1, hvint.2], by linarith [hvint.2]⟩
      · linarith [hvint.2]
    have hsubL : P.IL ×ˢ J ⊆ DL := fun p hp => P.subsetL ⟨hp.1,hp.2.1⟩
    have hsubR : P.IR ×ˢ J ⊆ DR := fun p hp => P.subsetR ⟨hp.1,hp.2.1⟩
    have hposL : ∀ p ∈ P.IL ×ˢ J, 0 < rL p := fun p hp => P.positiveL p ⟨hp.1,hp.2.1⟩
    have hposR : ∀ p ∈ P.IR ×ˢ J, 0 < rR p := fun p hp => P.positiveR p ⟨hp.1,hp.2.1⟩
    have hQL := (bn08_rectangle_calculus P.ordL hJ P.nontrivL hJn).1
    have hQR := (bn08_rectangle_calculus P.ordR hJ P.nontrivR hJn).1
    have hresL := Model2.isDoubleNullSolution_mono hL hsubL hQL
    have hresR := Model2.isDoubleNullSolution_mono hR hsubR hQR
    have erL {i : ℕ} (hi : i ≤ n+1) := gt20_iterate_partialU_subset hsubL hQL hL.2.1 i
      (hrL.of_le (by exact_mod_cast hi))
    have erR {i : ℕ} (hi : i ≤ n+1) := gt20_iterate_partialU_subset hsubR hQR hR.2.1 i
      (hrR.of_le (by exact_mod_cast hi))
    have eφL {i : ℕ} (hi : i ≤ n+1) := gt20_iterate_partialU_subset hsubL hQL hL.2.1 i
      (hφL.of_le (by exact_mod_cast hi))
    have eφR {i : ℕ} (hi : i ≤ n+1) := gt20_iterate_partialU_subset hsubR hQR hR.2.1 i
      (hφR.of_le (by exact_mod_cast hi))
    have herQ : ∀ i ≤ n+1, ∀ w ∈ J,
        ((partialU (P.IL ×ˢ J))^[i] rL) (a,w) = ((partialU (P.IR ×ˢ J))^[i] rR) (a,w) := by
      intro i hi w hw
      rw [erL hi ⟨P.memL,hw⟩, erR hi ⟨P.memR,hw⟩]
      exact her i hi w hw.2
    have heφQ : ∀ i ≤ n, ∀ w ∈ J,
        ((partialU (P.IL ×ˢ J))^[i] φL) (a,w) = ((partialU (P.IR ×ˢ J))^[i] φR) (a,w) := by
      intro i hi w hw
      rw [eφL (by omega) ⟨P.memL,hw⟩, eφR (by omega) ⟨P.memR,hw⟩]
      exact heφ i hi w hw.2
    have hdiff := gt20_scalar_next_difference P.ordL P.ordR hJ P.nontrivL P.nontrivR hJn
      P.memL P.memR hvJ hresL hresR hposL hposR hn herQ heφQ
    have hdL := ((gt20_transport_on_patch P.ordL hJ P.nontrivL hJn hL hsubL hposL).1
      n hn (a,v) ⟨P.memL,hvJ⟩).1.hasDerivAt hJnhds
    have hdR := ((gt20_transport_on_patch P.ordR hJ P.nontrivR hJn hR hsubR hposR).1
      n hn (a,v) ⟨P.memR,hvJ⟩).1.hasDerivAt hJnhds
    have hrv := Model2.partialV_subset hsubL hQL (show (a,v) ∈ P.IL ×ˢ J from ⟨P.memL,hvJ⟩)
      (hrL.differentiableOn (by simp) _ (htraceL v (Ioo_subset_Icc_self hv)))
    dsimp only at hdiff
    rw [eφL le_rfl ⟨P.memL,hvJ⟩, eφR le_rfl ⟨P.memR,hvJ⟩, hrv,
      ← hdL.deriv, ← hdR.deriv] at hdiff
    exact ⟨hdL.differentiableAt.hasDerivAt, hdR.differentiableAt.hasDerivAt, hdiff⟩
  have hz := gt20_singularHomogeneous_unique
    (hrL.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn htraceL)
    (hZLc.sub hZRc) hrzero hrpos hrd
    (fun v hv => (hstep v hv).1.sub (hstep v hv).2.1)
    (fun v hv => (hstep v hv).2.2)
  have he : EqOn ZL ZR (Ioc a b) := fun v hv => sub_eq_zero.mp (hz v hv)
  exact he.of_subset_closure hZLc hZRc Ioc_subset_Icc_self (by rw [closure_Ioc hab.ne])
open Set
/-- Graph node GT-20, radius-jet recursion at order two: the frozen u-Raychaudhuri constraint expresses r_uu in terms of r, r_u, phi_u and omega_u. This identity holds also at the centre, without division by r. -/
theorem gt20_radius_constraint {k : ℕ} {Λ : ℝ} {D : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ} (hsol : IsDoubleNullSolution k Λ D Ω2 r φ) :
    EqOn (partialU D (partialU D r)) (fun p => partialU D (fun q => Real.log (Ω2 q)) p * partialU D r p -
    r p * (partialU D φ p) ^ 2) D := by
  obtain ⟨hk, hD, hΩc, hrc, _, hpos, heqs⟩ := hsol
  have hΩ1 : ContDiffOn ℝ 1 Ω2 D := hΩc.of_le (by exact_mod_cast (show 1 ≤ k by omega))
  have hr2 : ContDiffOn ℝ 2 r D := hrc.of_le (by exact_mod_cast (show 2 ≤ k + 1 by omega))
  intro p hp
  have hne := (hpos p hp).ne'
  have dΩ := hΩ1.differentiableOn (by norm_num) p hp
  have hinv := (hasFDerivAt_inv hne).comp_hasFDerivWithinAt p dΩ.hasFDerivWithinAt
  simp only [Function.comp_def] at hinv
  have hInv : partialU D (fun q => (Ω2 q)⁻¹) p =
      -((Ω2 p)⁻¹ ^ 2) * partialU D Ω2 p := by
    rw [DoubleNull.partialU_eq_of_hasFDerivWithinAt hinv (hD p hp)]
    simp [partialU, ContinuousLinearMap.comp_apply, inv_pow]
    ring
  have hlog := GT03.partialU_log (hD p hp) dΩ hne
  have hRay := (heqs p hp).2.2.2.1
  rw [DoubleNull.partialU_mul (hD p hp) hinv.differentiableWithinAt
    (DoubleNull.differentiableWithinAt_partialU hr2 hD hp), hInv] at hRay
  have hmul : (Ω2 p)⁻¹ * (partialU D (partialU D r) p -
      partialU D (fun q => Real.log (Ω2 q)) p * partialU D r p +
      r p * (partialU D φ p) ^ 2) = 0 := by
    rw [hlog]
    linear_combination hRay
  have hz := (mul_eq_zero.mp hmul).resolve_left (inv_ne_zero hne)
  linarith
/-- Graph node GT-20 (GENERAL-THEORY L.676): matched logarithmic lapse jets imply matched lapse jets. The recurrence is Omega_u = Omega omega_u; only within-domain derivatives on the two one-sided rectangles are used. -/
theorem gt20_lapseJets_of_logJets {IL IR J : Set ℝ} {a v : ℝ} {k n : ℕ} {Λ : ℝ} {ΩL rL φL ΩR rR φR : ℝ × ℝ → ℝ}
    (hIL : IL.OrdConnected) (hIR : IR.OrdConnected) (hILn : IL.Nontrivial) (hIRn : IR.Nontrivial)
    (hL : IsDoubleNullSolution k Λ (IL ×ˢ J) ΩL rL φL) (hR : IsDoubleNullSolution k Λ (IR ×ˢ J) ΩR rR φR)
    (hpL : (a,v) ∈ IL ×ˢ J) (hpR : (a,v) ∈ IR ×ˢ J) (hn : n ≤ k) (he : ∀ i ≤ n, ((partialU (IL ×ˢ J))^[i] (fun p => Real.log (ΩL p))) (a,v) =
    ((partialU (IR ×ˢ J))^[i] (fun p => Real.log (ΩR p))) (a,v)) : ((partialU (IL ×ˢ J))^[n] ΩL) (a,v) = ((partialU (IR ×ˢ J))^[n] ΩR) (a,v) := by
  induction n using Nat.strong_induction_on with
  | h m ih =>
    cases m with
    | zero =>
      have hh := he 0 le_rfl
      simp only [Function.iterate_zero, id_eq] at hh ⊢
      rw [← Real.exp_log (hL.2.2.2.2.2.1 _ hpL), ← Real.exp_log (hR.2.2.2.2.2.1 _ hpR), hh]
    | succ n =>
      have hΩL : ContDiffOn ℝ (n+1 : ℕ) ΩL (IL ×ˢ J) := hL.2.2.1.of_le (by exact_mod_cast hn)
      have hΩR : ContDiffOn ℝ (n+1 : ℕ) ΩR (IR ×ˢ J) := hR.2.2.1.of_le (by exact_mod_cast hn)
      have hωL := hΩL.log (fun p hp => (hL.2.2.2.2.2.1 p hp).ne')
      have hωR := hΩR.log (fun p hp => (hR.2.2.2.2.2.1 p hp).ne')
      have recL : EqOn (partialU (IL ×ˢ J) ΩL)
          (fun p => ΩL p * partialU (IL ×ˢ J) (fun q => Real.log (ΩL q)) p) (IL ×ˢ J) := by
        intro p hp
        dsimp only
        rw [GT03.partialU_log (hL.2.1 p hp) (hΩL.differentiableOn (by simp) p hp)
          (hL.2.2.2.2.2.1 p hp).ne']
        field_simp [(hL.2.2.2.2.2.1 p hp).ne']
      have recR : EqOn (partialU (IR ×ˢ J) ΩR)
          (fun p => ΩR p * partialU (IR ×ˢ J) (fun q => Real.log (ΩR q)) p) (IR ×ˢ J) := by
        intro p hp
        dsimp only
        rw [GT03.partialU_log (hR.2.1 p hp) (hΩR.differentiableOn (by simp) p hp)
          (hR.2.2.2.2.2.1 p hp).ne']
        field_simp [(hR.2.2.2.2.2.1 p hp).ne']
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
        GGGou2.iterate_partialU_congr n recL hpL, GGGou2.iterate_partialU_congr n recR hpR,
        gt20_normalJet_product hIL hILn hL.2.1 (hΩL.of_le (by norm_cast; omega))
          (contDiffOn_partialU hL.2.1 hωL) hpL,
        gt20_normalJet_product hIR hIRn hR.2.1 (hΩR.of_le (by norm_cast; omega))
          (contDiffOn_partialU hR.2.1 hωR) hpR]
      apply gt20_normalJetProduct_congr
      · intro i hi
        exact ih i (by omega) (by omega) (fun j hj => he j (by omega))
      · intro i hi
        simpa only [← Function.iterate_succ_apply] using he (i+1) (by omega)
/-- Graph node GT-20 (GENERAL-THEORY L.676): the next log-lapse transport source agrees once scalar jets through n+1 and lapse jets through n agree. These are induction inputs, rather than a gluing theorem's assumptions. -/
theorem gt20_log_sources_eq {IL IR J : Set ℝ} {a v : ℝ} {k n : ℕ} {Λ : ℝ} {ΩL rL φL ΩR rR φR : ℝ × ℝ → ℝ}
    (hIL : IL.OrdConnected) (hIR : IR.OrdConnected) (hJ : J.OrdConnected) (hILn : IL.Nontrivial) (hIRn : IR.Nontrivial) (hJn : J.Nontrivial)
    (haL : a ∈ IL) (haR : a ∈ IR) (hv : v ∈ J) (hL : IsDoubleNullSolution k Λ (IL ×ˢ J) ΩL rL φL)
    (hR : IsDoubleNullSolution k Λ (IR ×ˢ J) ΩR rR φR) (hn : n+1 ≤ k) (heΩ : ((partialU (IL ×ˢ J))^[n] ΩL) (a,v) = ((partialU (IR ×ˢ J))^[n] ΩR) (a,v))
    (heφ : ∀ i ≤ n+1, ∀ w ∈ J, ((partialU (IL ×ˢ J))^[i] φL) (a,w) = ((partialU (IR ×ˢ J))^[i] φR) (a,w)) :
    ((partialU (IL ×ˢ J))^[n] (bn08LogSource Λ (IL ×ˢ J) ΩL φL)) (a,v) = ((partialU (IR ×ˢ J))^[n] (bn08LogSource Λ (IR ×ˢ J) ΩR φR)) (a,v) := by
  rw [gt20_log_hierarchy hIL hILn hL hn ⟨haL,hv⟩,
    gt20_log_hierarchy hIR hIRn hR hn ⟨haR,hv⟩]
  dsimp only
  rw [heΩ]
  congr 2
  apply gt20_normalJetProduct_congr
  · intro i hi
    simpa only [← Function.iterate_succ_apply] using heφ (i+1) (by omega) v hv
  · exact gt20_tangential_normalJets hIL hIR hJ hILn hIRn hJn haL haR hv
      (hL.2.2.2.2.1.of_le (by exact_mod_cast hn))
      (hR.2.2.2.2.1.of_le (by exact_mod_cast hn))
      (fun i hi w hw => heφ i (by omega) w hw)
/-- Graph node GT-20: an interior seam patch can be confined to the full matching segment without losing its two-sided tangential neighbourhood. -/
theorem gt20_patch_truncate {DL DR : Set (ℝ × ℝ)} {rL rR : ℝ × ℝ → ℝ} {a b v : ℝ} (hv : v ∈ Ioo a b) (P : InterfacePatch DL DR rL rR a v) :
    ∃ Q : InterfacePatch DL DR rL rR a v, Q.J ⊆ Icc a b := by
  let J := P.J ∩ Icc a b
  have hJn : J ∈ nhds v := Filter.inter_mem P.nhdsJ (Icc_mem_nhds hv.1 hv.2)
  have hnon : J.Nontrivial := by
    obtain ⟨l, r, hvr, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp hJn
    exact ⟨v, mem_of_mem_nhds hJn, (v+r)/2,
      hsub ⟨by linarith [hvr.1,hvr.2], by linarith [hvr.2]⟩, by linarith [hvr.2]⟩
  exact ⟨⟨P.IL, P.IR, J, P.ordL, P.ordR, P.ordJ.inter ordConnected_Icc,
    P.nontrivL, P.nontrivR, hnon, P.memL, P.memR, hJn,
    (fun p hp => P.subsetL ⟨hp.1,hp.2.1⟩),
    (fun p hp => P.subsetR ⟨hp.1,hp.2.1⟩),
    (fun p hp => P.positiveL p ⟨hp.1,hp.2.1⟩),
    (fun p hp => P.positiveR p ⟨hp.1,hp.2.1⟩)⟩, inter_subset_right⟩
/-- Graph node GT-20 (GENERAL-THEORY L.676): propagation of the next log-lapse jet on the original sides. Its initial value is precisely a vertex jet from the node; the source equality is deduced from the lower induction data. -/
theorem gt20_log_next_on_domain {DL DR : Set (ℝ × ℝ)} {a b Λ : ℝ} {k n : ℕ} {ΩL rL φL ΩR rR φR : ℝ × ℝ → ℝ} (_hab : a < b)
    (hL : IsDoubleNullSolution k Λ DL ΩL rL φL) (hR : IsDoubleNullSolution k Λ DR ΩR rR φR)
    (htraceL : ∀ v ∈ Icc a b, (a,v) ∈ DL) (htraceR : ∀ v ∈ Icc a b, (a,v) ∈ DR) (hpatch : ∀ v ∈ Ioo a b, Nonempty (InterfacePatch DL DR rL rR a v))
    (hn : n+1 ≤ k) (heΩ : ∀ v ∈ Icc a b, ((partialU DL)^[n] ΩL) (a,v) = ((partialU DR)^[n] ΩR) (a,v))
    (heφ : ∀ i ≤ n+1, ∀ v ∈ Icc a b, ((partialU DL)^[i] φL) (a,v) = ((partialU DR)^[i] φR) (a,v))
    (hinit : ((partialU DL)^[n+1] (fun p => Real.log (ΩL p))) (a,a) = ((partialU DR)^[n+1] (fun p => Real.log (ΩR p))) (a,a)) :
    ∀ v ∈ Icc a b, ((partialU DL)^[n+1] (fun p => Real.log (ΩL p))) (a,v) = ((partialU DR)^[n+1] (fun p => Real.log (ΩR p))) (a,v) := by
  let ωL := fun p => Real.log (ΩL p)
  let ωR := fun p => Real.log (ΩR p)
  let ZL := fun v => ((partialU DL)^[n+1] ωL) (a,v)
  let ZR := fun v => ((partialU DR)^[n+1] ωR) (a,v)
  have hωL : ContDiffOn ℝ (n+1 : ℕ) ωL DL :=
    (hL.2.2.1.log (fun p hp => (hL.2.2.2.2.2.1 p hp).ne')).of_le (by exact_mod_cast hn)
  have hωR : ContDiffOn ℝ (n+1 : ℕ) ωR DR :=
    (hR.2.2.1.log (fun p hp => (hR.2.2.2.2.2.1 p hp).ne')).of_le (by exact_mod_cast hn)
  have hZL : ContinuousOn ZL (Icc a b) :=
    (GGGou2.contDiffOn_iterate_partialU hL.2.1 (n+1) 0 (by simpa using hωL)).continuousOn.comp
      (continuous_const.prodMk continuous_id).continuousOn htraceL
  have hZR : ContinuousOn ZR (Icc a b) :=
    (GGGou2.contDiffOn_iterate_partialU hR.2.1 (n+1) 0 (by simpa using hωR)).continuousOn.comp
      (continuous_const.prodMk continuous_id).continuousOn htraceR
  have hstep : ∀ v ∈ Ioo a b, HasDerivAt ZL (deriv ZL v) v ∧ HasDerivAt ZR (deriv ZL v) v := by
    intro v hv
    obtain ⟨P₀⟩ := hpatch v hv
    obtain ⟨P, hPJ⟩ := gt20_patch_truncate hv P₀
    have hvJ := mem_of_mem_nhds P.nhdsJ
    have hQL := (bn08_rectangle_calculus P.ordL P.ordJ P.nontrivL P.nontrivJ).1
    have hQR := (bn08_rectangle_calculus P.ordR P.ordJ P.nontrivR P.nontrivJ).1
    have hsL := Model2.isDoubleNullSolution_mono hL P.subsetL hQL
    have hsR := Model2.isDoubleNullSolution_mono hR P.subsetR hQR
    have eΩL := gt20_iterate_partialU_subset P.subsetL hQL hL.2.1 n
      (hL.2.2.1.of_le (by norm_cast; omega))
    have eΩR := gt20_iterate_partialU_subset P.subsetR hQR hR.2.1 n
      (hR.2.2.1.of_le (by norm_cast; omega))
    have eφL {i : ℕ} (hi : i ≤ n+1) := gt20_iterate_partialU_subset P.subsetL hQL hL.2.1 i
      (hL.2.2.2.2.1.of_le (by norm_cast; omega))
    have eφR {i : ℕ} (hi : i ≤ n+1) := gt20_iterate_partialU_subset P.subsetR hQR hR.2.1 i
      (hR.2.2.2.2.1.of_le (by norm_cast; omega))
    have hsource := gt20_log_sources_eq P.ordL P.ordR P.ordJ P.nontrivL P.nontrivR
      P.nontrivJ P.memL P.memR hvJ hsL hsR hn
      (by rw [eΩL ⟨P.memL,hvJ⟩, eΩR ⟨P.memR,hvJ⟩]; exact heΩ v (hPJ hvJ))
      (by intro i hi w hw; rw [eφL hi ⟨P.memL,hw⟩, eφR hi ⟨P.memR,hw⟩]; exact heφ i hi w (hPJ hw))
    have hdL := ((gt20_transport_on_patch P.ordL P.ordJ P.nontrivL P.nontrivJ
      hL P.subsetL P.positiveL).1 n hn (a,v) ⟨P.memL,hvJ⟩).2.hasDerivAt P.nhdsJ
    have hdR := ((gt20_transport_on_patch P.ordR P.ordJ P.nontrivR P.nontrivJ
      hR P.subsetR P.positiveR).1 n hn (a,v) ⟨P.memR,hvJ⟩).2.hasDerivAt P.nhdsJ
    exact ⟨hdL.differentiableAt.hasDerivAt, by rw [hdL.deriv, hsource]; exact hdR⟩
  exact gt20_regularTransport_unique hZL hZR (fun v hv => (hstep v hv).1)
    (fun v hv => (hstep v hv).2) hinit
/-- Graph node GT-20 (GENERAL-THEORY L.676): all-order constraint step. After the next scalar and log-lapse jets match, Ray-u fixes the next radius jet algebraically, including the extra radius order k+1. -/
theorem gt20_radius_next_on_rectangle {IL IR J : Set ℝ} {a v : ℝ} {k n : ℕ} {Λ : ℝ} {ΩL rL φL ΩR rR φR : ℝ × ℝ → ℝ}
    (hIL : IL.OrdConnected) (hIR : IR.OrdConnected) (hILn : IL.Nontrivial) (hIRn : IR.Nontrivial)
    (hL : IsDoubleNullSolution k Λ (IL ×ˢ J) ΩL rL φL) (hR : IsDoubleNullSolution k Λ (IR ×ˢ J) ΩR rR φR)
    (hpL : (a,v) ∈ IL ×ˢ J) (hpR : (a,v) ∈ IR ×ˢ J) (hn : n+1 ≤ k) (her : ∀ i ≤ n+1, ((partialU (IL ×ˢ J))^[i] rL) (a,v) = ((partialU (IR ×ˢ J))^[i] rR) (a,v))
    (heφ : ∀ i ≤ n+1, ((partialU (IL ×ˢ J))^[i] φL) (a,v) = ((partialU (IR ×ˢ J))^[i] φR) (a,v)) (heω : ∀ i ≤ n+1, ((partialU (IL ×ˢ J))^[i] (fun p => Real.log (ΩL p))) (a,v) =
    ((partialU (IR ×ˢ J))^[i] (fun p => Real.log (ΩR p))) (a,v)) : ((partialU (IL ×ˢ J))^[n+2] rL) (a,v) = ((partialU (IR ×ˢ J))^[n+2] rR) (a,v) := by
  let DL := IL ×ˢ J
  let DR := IR ×ˢ J
  let UL := partialU DL
  let UR := partialU DR
  let ωL := fun p => Real.log (ΩL p)
  let ωR := fun p => Real.log (ΩR p)
  have hrL : ContDiffOn ℝ (n+1 : ℕ) rL DL := hL.2.2.2.1.of_le (by norm_cast; omega)
  have hrR : ContDiffOn ℝ (n+1 : ℕ) rR DR := hR.2.2.2.1.of_le (by norm_cast; omega)
  have hφL : ContDiffOn ℝ (n+1 : ℕ) φL DL := hL.2.2.2.2.1.of_le (by exact_mod_cast hn)
  have hφR : ContDiffOn ℝ (n+1 : ℕ) φR DR := hR.2.2.2.2.1.of_le (by exact_mod_cast hn)
  have hωL : ContDiffOn ℝ (n+1 : ℕ) ωL DL :=
    (hL.2.2.1.log (fun p hp => (hL.2.2.2.2.2.1 p hp).ne')).of_le (by exact_mod_cast hn)
  have hωR : ContDiffOn ℝ (n+1 : ℕ) ωR DR :=
    (hR.2.2.1.log (fun p hp => (hR.2.2.2.2.2.1 p hp).ne')).of_le (by exact_mod_cast hn)
  have product {f g f' g' : ℝ × ℝ → ℝ} {j : ℕ}
      (hf : ContDiffOn ℝ j f DL) (hg : ContDiffOn ℝ j g DL)
      (hf' : ContDiffOn ℝ j f' DR) (hg' : ContDiffOn ℝ j g' DR)
      (hef : ∀ i ≤ j, (UL^[i] f) (a,v) = (UR^[i] f') (a,v))
      (heg : ∀ i ≤ j, (UL^[i] g) (a,v) = (UR^[i] g') (a,v)) :
      (UL^[j] (fun p => f p*g p)) (a,v) = (UR^[j] (fun p => f' p*g' p)) (a,v) := by
    rw [gt20_normalJet_product hIL hILn hL.2.1 hf hg hpL,
      gt20_normalJet_product hIR hIRn hR.2.1 hf' hg' hpR]
    exact gt20_normalJetProduct_congr hef heg
  have hφsq : ∀ j ≤ n, (UL^[j] (fun p => UL φL p * UL φL p)) (a,v) =
      (UR^[j] (fun p => UR φR p * UR φR p)) (a,v) := by
    intro j hj
    apply product ((contDiffOn_partialU hL.2.1 hφL).of_le (by exact_mod_cast hj))
      ((contDiffOn_partialU hL.2.1 hφL).of_le (by exact_mod_cast hj))
      ((contDiffOn_partialU hR.2.1 hφR).of_le (by exact_mod_cast hj))
      ((contDiffOn_partialU hR.2.1 hφR).of_le (by exact_mod_cast hj))
    all_goals intro i hi; simpa only [UL, UR, DL, DR, ωL, ωR, ← Function.iterate_succ_apply] using heφ (i+1) (by omega)
  have hA := product (contDiffOn_partialU hL.2.1 hωL) (contDiffOn_partialU hL.2.1 hrL)
    (contDiffOn_partialU hR.2.1 hωR) (contDiffOn_partialU hR.2.1 hrR)
    (fun i hi => by simpa only [UL, UR, DL, DR, ωL, ωR, ← Function.iterate_succ_apply] using heω (i+1) (by omega))
    (fun i hi => by simpa only [UL, UR, DL, DR, ωL, ωR, ← Function.iterate_succ_apply] using her (i+1) (by omega))
  have hB := product (hrL.of_le (by norm_cast; omega))
    ((contDiffOn_partialU hL.2.1 hφL).mul (contDiffOn_partialU hL.2.1 hφL))
    (hrR.of_le (by norm_cast; omega))
    ((contDiffOn_partialU hR.2.1 hφR).mul (contDiffOn_partialU hR.2.1 hφR))
    (fun i hi => her i (by omega)) hφsq
  have recL : EqOn (UL (UL rL))
      (fun p => UL ωL p * UL rL p + -1 * (rL p * (UL φL p * UL φL p))) DL := by
    intro p hp
    dsimp only [UL]
    rw [gt20_radius_constraint hL hp]
    dsimp only [ωL]; ring
  have recR : EqOn (UR (UR rR))
      (fun p => UR ωR p * UR rR p + -1 * (rR p * (UR φR p * UR φR p))) DR := by
    intro p hp
    dsimp only [UR]
    rw [gt20_radius_constraint hR hp]
    dsimp only [ωR]; ring
  rw [show n+2 = (n+1)+1 by omega, Function.iterate_succ_apply, Function.iterate_succ_apply,
    Function.iterate_succ_apply, Function.iterate_succ_apply,
    GGGou2.iterate_partialU_congr n recL hpL, GGGou2.iterate_partialU_congr n recR hpR,
    gt20_normalJet_add hL.2.1 n ((contDiffOn_partialU hL.2.1 hωL).mul (contDiffOn_partialU hL.2.1 hrL))
      (contDiffOn_const.mul ((hrL.of_le (by norm_cast; omega)).mul
        ((contDiffOn_partialU hL.2.1 hφL).mul (contDiffOn_partialU hL.2.1 hφL)))) (a,v) hpL,
    gt20_normalJet_add hR.2.1 n ((contDiffOn_partialU hR.2.1 hωR).mul (contDiffOn_partialU hR.2.1 hrR))
      (contDiffOn_const.mul ((hrR.of_le (by norm_cast; omega)).mul
        ((contDiffOn_partialU hR.2.1 hφR).mul (contDiffOn_partialU hR.2.1 hφR)))) (a,v) hpR,
    gt20_normalJet_const_mul hL.2.1 n (-1) ((hrL.of_le (by norm_cast; omega)).mul
      ((contDiffOn_partialU hL.2.1 hφL).mul (contDiffOn_partialU hL.2.1 hφL))) (a,v) hpL,
    gt20_normalJet_const_mul hR.2.1 n (-1) ((hrR.of_le (by norm_cast; omega)).mul
      ((contDiffOn_partialU hR.2.1 hφR).mul (contDiffOn_partialU hR.2.1 hφR))) (a,v) hpR,
    hA, hB]
/-- Graph node GT-20 (GENERAL-THEORY L.676–678): the algebraic induction step on the original side domains. Local rectangle calculus proves equality on the punctured seam; continuity fills both retained endpoints. -/
theorem gt20_algebraic_next_on_domain {DL DR : Set (ℝ × ℝ)} {a b Λ : ℝ} {k n : ℕ} {ΩL rL φL ΩR rR φR : ℝ × ℝ → ℝ} (hab : a < b)
    (hL : IsDoubleNullSolution k Λ DL ΩL rL φL) (hR : IsDoubleNullSolution k Λ DR ΩR rR φR)
    (htraceL : ∀ v ∈ Icc a b, (a,v) ∈ DL) (htraceR : ∀ v ∈ Icc a b, (a,v) ∈ DR) (hpatch : ∀ v ∈ Ioo a b, Nonempty (InterfacePatch DL DR rL rR a v)) (hn : n+1 ≤ k)
    (her : ∀ i ≤ n+1, ∀ v ∈ Icc a b, ((partialU DL)^[i] rL) (a,v) = ((partialU DR)^[i] rR) (a,v)) (heφ : ∀ i ≤ n+1, ∀ v ∈ Icc a b, ((partialU DL)^[i] φL) (a,v) = ((partialU DR)^[i] φR) (a,v))
    (heω : ∀ i ≤ n+1, ∀ v ∈ Icc a b, ((partialU DL)^[i] (fun p => Real.log (ΩL p))) (a,v) = ((partialU DR)^[i] (fun p => Real.log (ΩR p))) (a,v)) :
    (∀ v ∈ Icc a b, ((partialU DL)^[n+1] ΩL) (a,v) = ((partialU DR)^[n+1] ΩR) (a,v)) ∧ (∀ v ∈ Icc a b, ((partialU DL)^[n+2] rL) (a,v) = ((partialU DR)^[n+2] rR) (a,v)) := by
  have traceC {D : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ} {j : ℕ}
      (hD : UniqueDiffOn ℝ D) (hf : ContDiffOn ℝ j f D)
      (htr : ∀ v ∈ Icc a b, (a,v) ∈ D) :
      ContinuousOn (fun v => ((partialU D)^[j] f) (a,v)) (Icc a b) :=
    (GGGou2.contDiffOn_iterate_partialU hD j 0 (by simpa using hf)).continuousOn.comp
      (continuous_const.prodMk continuous_id).continuousOn htr
  have hΩL := hL.2.2.1.of_le (by exact_mod_cast hn : (n+1 : WithTop ℕ∞) ≤ k)
  have hΩR := hR.2.2.1.of_le (by exact_mod_cast hn : (n+1 : WithTop ℕ∞) ≤ k)
  have hrL : ContDiffOn ℝ (n+2 : ℕ) rL DL := hL.2.2.2.1.of_le (by norm_cast; omega)
  have hrR : ContDiffOn ℝ (n+2 : ℕ) rR DR := hR.2.2.2.1.of_le (by norm_cast; omega)
  have heint : ∀ v ∈ Ioo a b,
      ((partialU DL)^[n+1] ΩL) (a,v) = ((partialU DR)^[n+1] ΩR) (a,v) ∧
      ((partialU DL)^[n+2] rL) (a,v) = ((partialU DR)^[n+2] rR) (a,v) := by
    intro v hv
    obtain ⟨P⟩ := hpatch v hv
    have hvJ := mem_of_mem_nhds P.nhdsJ
    have hQL := (bn08_rectangle_calculus P.ordL P.ordJ P.nontrivL P.nontrivJ).1
    have hQR := (bn08_rectangle_calculus P.ordR P.ordJ P.nontrivR P.nontrivJ).1
    have hsL := Model2.isDoubleNullSolution_mono hL P.subsetL hQL
    have hsR := Model2.isDoubleNullSolution_mono hR P.subsetR hQR
    have localize {f g : ℝ × ℝ → ℝ} {j : ℕ}
        (hf : ContDiffOn ℝ j f DL) (hg : ContDiffOn ℝ j g DR)
        (he : ((partialU DL)^[j] f) (a,v) = ((partialU DR)^[j] g) (a,v)) :
        ((partialU (P.IL ×ˢ P.J))^[j] f) (a,v) = ((partialU (P.IR ×ˢ P.J))^[j] g) (a,v) := by
      rw [gt20_iterate_partialU_subset P.subsetL hQL hL.2.1 j hf ⟨P.memL,hvJ⟩,
        gt20_iterate_partialU_subset P.subsetR hQR hR.2.1 j hg ⟨P.memR,hvJ⟩, he]
    have eω : ∀ i ≤ n+1,
        ((partialU (P.IL ×ˢ P.J))^[i] (fun p => Real.log (ΩL p))) (a,v) =
          ((partialU (P.IR ×ˢ P.J))^[i] (fun p => Real.log (ΩR p))) (a,v) := by
      intro i hi
      exact localize ((hL.2.2.1.log (fun p hp => (hL.2.2.2.2.2.1 p hp).ne')).of_le (by norm_cast; omega))
        ((hR.2.2.1.log (fun p hp => (hR.2.2.2.2.2.1 p hp).ne')).of_le (by norm_cast; omega))
        (heω i hi v (Ioo_subset_Icc_self hv))
    have er : ∀ i ≤ n+1, ((partialU (P.IL ×ˢ P.J))^[i] rL) (a,v) =
        ((partialU (P.IR ×ˢ P.J))^[i] rR) (a,v) := fun i hi =>
      localize (hrL.of_le (by norm_cast; omega)) (hrR.of_le (by norm_cast; omega)) (her i hi v (Ioo_subset_Icc_self hv))
    have eφ : ∀ i ≤ n+1, ((partialU (P.IL ×ˢ P.J))^[i] φL) (a,v) =
        ((partialU (P.IR ×ˢ P.J))^[i] φR) (a,v) := fun i hi =>
      localize (hL.2.2.2.2.1.of_le (by norm_cast; omega)) (hR.2.2.2.2.1.of_le (by norm_cast; omega))
        (heφ i hi v (Ioo_subset_Icc_self hv))
    have eΩ := gt20_lapseJets_of_logJets P.ordL P.ordR P.nontrivL P.nontrivR hsL hsR
      ⟨P.memL,hvJ⟩ ⟨P.memR,hvJ⟩ hn eω
    have err := gt20_radius_next_on_rectangle P.ordL P.ordR P.nontrivL P.nontrivR hsL hsR
      ⟨P.memL,hvJ⟩ ⟨P.memR,hvJ⟩ hn er eφ eω
    rw [gt20_iterate_partialU_subset P.subsetL hQL hL.2.1 (n+1) hΩL ⟨P.memL,hvJ⟩,
      gt20_iterate_partialU_subset P.subsetR hQR hR.2.1 (n+1) hΩR ⟨P.memR,hvJ⟩] at eΩ
    rw [gt20_iterate_partialU_subset P.subsetL hQL hL.2.1 (n+2) hrL ⟨P.memL,hvJ⟩,
      gt20_iterate_partialU_subset P.subsetR hQR hR.2.1 (n+2) hrR ⟨P.memR,hvJ⟩] at err
    exact ⟨eΩ,err⟩
  exact ⟨(show EqOn _ _ (Ioo a b) from fun v hv => (heint v hv).1).of_subset_closure
      (traceC hL.2.1 hΩL htraceL) (traceC hR.2.1 hΩR htraceR) Ioo_subset_Icc_self (by rw [closure_Ioo hab.ne]),
    (show EqOn _ _ (Ioo a b) from fun v hv => (heint v hv).2).of_subset_closure
      (traceC hL.2.1 hrL htraceL) (traceC hR.2.1 hrR htraceR) Ioo_subset_Icc_self (by rw [closure_Ioo hab.ne])⟩
/-- Graph node GT-20 (GENERAL-THEORY L.676): first radius-jet transport
needs only the punctured half-rectangle geometry. No density-of-interior
hypothesis is imposed on portions of the sides away from the seam. -/
theorem gt20_radius_first_on_domain {DL DR : Set (ℝ × ℝ)} {a b Λ : ℝ} {k : ℕ}
    {ΩL rL φL ΩR rR φR : ℝ × ℝ → ℝ}
    (hL : IsDoubleNullSolution k Λ DL ΩL rL φL) (hR : IsDoubleNullSolution k Λ DR ΩR rR φR)
    (htraceL : ∀ v ∈ Icc a b, (a,v) ∈ DL) (htraceR : ∀ v ∈ Icc a b, (a,v) ∈ DR)
    (hpatch : ∀ v ∈ Ioo a b, Nonempty (InterfacePatch DL DR rL rR a v))
    (hΩ : ∀ v ∈ Icc a b, ΩL (a,v) = ΩR (a,v))
    (hr : ∀ v ∈ Icc a b, rL (a,v) = rR (a,v))
    (hinit : partialU DL rL (a,a) = partialU DR rR (a,a)) :
    ∀ v ∈ Icc a b, partialU DL rL (a,v) = partialU DR rR (a,v) := by
  have hrL : ContDiffOn ℝ 2 rL DL := hL.2.2.2.1.of_le (by have := hL.1; norm_cast; omega)
  have hrR : ContDiffOn ℝ 2 rR DR := hR.2.2.2.1.of_le (by have := hR.1; norm_cast; omega)
  have hcL := (contDiffOn_partialU hL.2.1 hrL).continuousOn.comp
    (continuous_const.prodMk continuous_id).continuousOn htraceL
  have hcR := (contDiffOn_partialU hR.2.1 hrR).continuousOn.comp
    (continuous_const.prodMk continuous_id).continuousOn htraceR
  apply gt20_regularTransport_unique hcL hcR
    (F := fun v => bn08RadiusSource Λ ΩL rL (a,v)) _ _ hinit
  · intro v hv
    obtain ⟨P⟩ := hpatch v hv
    have hd := ((gt20_transport_on_patch P.ordL P.ordJ P.nontrivL P.nontrivJ
      hL P.subsetL P.positiveL).2 0 (by omega) (a,v) ⟨P.memL,mem_of_mem_nhds P.nhdsJ⟩).hasDerivAt P.nhdsJ
    exact hd
  · intro v hv
    obtain ⟨P⟩ := hpatch v hv
    have hd := ((gt20_transport_on_patch P.ordR P.ordJ P.nontrivR P.nontrivJ
      hR P.subsetR P.positiveR).2 0 (by omega) (a,v) ⟨P.memR,mem_of_mem_nhds P.nhdsJ⟩).hasDerivAt P.nhdsJ
    have he : bn08RadiusSource Λ ΩL rL (a,v) = bn08RadiusSource Λ ΩR rR (a,v) := by
      dsimp [bn08RadiusSource]
      rw [hΩ v (Ioo_subset_Icc_self hv),hr v (Ioo_subset_Icc_self hv)]
    rw [he]
    exact hd
/-- Graph node GT-20 (GENERAL-THEORY L.676–678): simultaneous all-order transversal matching. The hypotheses prescribe only radius and log-lapse VERTEX jets; the equations and bounded selection propagate all scalar, lapse, log-lapse and radius jets along the full seam. The patch inputs are geometric helper inputs to be discharged on the qualified sides, and no seam-jet equality is assumed. -/
theorem gt20_all_normalJets {DL DR : Set (ℝ × ℝ)} {a b Λ : ℝ} {k : ℕ} {ΩL rL φL ΩR rR φR : ℝ × ℝ → ℝ} (hab : a < b)
    (hL : IsDoubleNullSolution k Λ DL ΩL rL φL) (hR : IsDoubleNullSolution k Λ DR ΩR rR φR)
    (htraceL : ∀ v ∈ Icc a b, (a,v) ∈ DL) (htraceR : ∀ v ∈ Icc a b, (a,v) ∈ DR)
    (hpatch : ∀ v ∈ Ioo a b, Nonempty (InterfacePatch DL DR rL rR a v)) (hΩ : ∀ v ∈ Icc a b, ΩL (a,v) = ΩR (a,v))
    (hr : ∀ v ∈ Icc a b, rL (a,v) = rR (a,v)) (hφ : ∀ v ∈ Icc a b, φL (a,v) = φR (a,v))
    (hrzero : rL (a,a) = 0) (hrpos : ∀ v ∈ Ioc a b, 0 < rL (a,v)) (hinitr : ∀ j ≤ k+1, ((partialU DL)^[j] rL) (a,a) = ((partialU DR)^[j] rR) (a,a))
    (hinitω : ∀ j ≤ k, ((partialU DL)^[j] (fun p => Real.log (ΩL p))) (a,a) = ((partialU DR)^[j] (fun p => Real.log (ΩR p))) (a,a)) :
    (∀ j ≤ k, ∀ v ∈ Icc a b, ((partialU DL)^[j] φL) (a,v) = ((partialU DR)^[j] φR) (a,v) ∧
    ((partialU DL)^[j] (fun p => Real.log (ΩL p))) (a,v) = ((partialU DR)^[j] (fun p => Real.log (ΩR p))) (a,v) ∧
    ((partialU DL)^[j] ΩL) (a,v) = ((partialU DR)^[j] ΩR) (a,v)) ∧ (∀ j ≤ k+1, ∀ v ∈ Icc a b,
    ((partialU DL)^[j] rL) (a,v) = ((partialU DR)^[j] rR) (a,v)) := by
  have hfirst := gt20_radius_first_on_domain hL hR htraceL htraceR hpatch hΩ hr (hinitr 1 (by omega))
  have induction_step : ∀ n : ℕ, n ≤ k →
      (∀ j ≤ n, ∀ v ∈ Icc a b,
        ((partialU DL)^[j] φL) (a,v) = ((partialU DR)^[j] φR) (a,v) ∧
        ((partialU DL)^[j] (fun p => Real.log (ΩL p))) (a,v) =
          ((partialU DR)^[j] (fun p => Real.log (ΩR p))) (a,v) ∧
        ((partialU DL)^[j] ΩL) (a,v) = ((partialU DR)^[j] ΩR) (a,v)) ∧
      (∀ j ≤ n+1, ∀ v ∈ Icc a b,
        ((partialU DL)^[j] rL) (a,v) = ((partialU DR)^[j] rR) (a,v)) := by
    intro n
    induction n with
    | zero =>
      intro _
      constructor
      · intro j hj v hv
        have hj0 : j = 0 := by omega
        subst j
        exact ⟨hφ v hv, congrArg Real.log (hΩ v hv), hΩ v hv⟩
      · intro j hj v hv
        rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
        · exact hr v hv
        · exact hfirst v hv
    | succ n ih =>
      intro hn
      obtain ⟨hold, hrall⟩ := ih (by omega)
      have hφnext := gt20_scalar_next_on_domain hab hL hR htraceL htraceR hpatch hn hrzero hrpos
        hrall (fun i hi v hv => (hold i hi v hv).1)
      have hφall : ∀ i ≤ n+1, ∀ v ∈ Icc a b,
          ((partialU DL)^[i] φL) (a,v) = ((partialU DR)^[i] φR) (a,v) := by
        intro i hi v hv
        by_cases hin : i ≤ n
        · exact (hold i hin v hv).1
        · have he : i = n+1 := by omega
          subst i; exact hφnext v hv
      have hωnext := gt20_log_next_on_domain hab hL hR htraceL htraceR hpatch hn
        (fun v hv => (hold n le_rfl v hv).2.2) hφall (hinitω (n+1) hn)
      have hωall : ∀ i ≤ n+1, ∀ v ∈ Icc a b,
          ((partialU DL)^[i] (fun p => Real.log (ΩL p))) (a,v) =
            ((partialU DR)^[i] (fun p => Real.log (ΩR p))) (a,v) := by
        intro i hi v hv
        by_cases hin : i ≤ n
        · exact (hold i hin v hv).2.1
        · have he : i = n+1 := by omega
          subst i; exact hωnext v hv
      obtain ⟨hΩnext, hrnext⟩ := gt20_algebraic_next_on_domain hab hL hR htraceL htraceR hpatch hn hrall hφall hωall
      constructor
      · intro i hi v hv
        refine ⟨hφall i hi v hv, hωall i hi v hv, ?_⟩
        by_cases hin : i ≤ n
        · exact (hold i hin v hv).2.2
        · have he : i = n+1 := by omega
          subst i; exact hΩnext v hv
      · intro i hi v hv
        by_cases hin : i ≤ n+1
        · exact hrall i hin v hv
        · have he : i = n+2 := by omega
          subst i; exact hrnext v hv
  exact induction_step k le_rfl
open Set Calc
/-- Graph node GT-20, first-order pasting step: a field C1 on each of two closed side pieces is C1 on their union if its two frozen first partials agree on the interface. The pieces need not be rectangular, so the lemma includes the centre vertex. -/
theorem gt20_c1_union {s t : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ} (hs : IsClosed s) (ht : IsClosed t) (hsU : UniqueDiffOn ℝ s) (htU : UniqueDiffOn ℝ t)
    (hfs : ContDiffOn ℝ 1 f s) (hft : ContDiffOn ℝ 1 f t) (hjets : ∀ p ∈ s, p ∈ t →
    partialU s f p = partialU t f p ∧ partialV s f p = partialV t f p) : ContDiffOn ℝ 1 f (s ∪ t) := by
  have hU : UniqueDiffOn ℝ (s ∪ t) := by
    intro p hp
    rcases hp with hps | hpt
    · exact (hsU p hps).mono subset_union_left
    · exact (htU p hpt).mono subset_union_right
  have hDs := hfs.differentiableOn one_ne_zero
  have hDt := hft.differentiableOn one_ne_zero
  have heq : ∀ p ∈ s, p ∈ t → fderivWithin ℝ f s p = fderivWithin ℝ f t p := by
    intro p hps hpt
    apply clm_prod_ext
    · exact (hjets p hps hpt).1
    · exact (hjets p hps hpt).2
  have hderS : ∀ p ∈ s, HasFDerivWithinAt f (fderivWithin ℝ f s p) (s ∪ t) p := by
    intro p hps
    apply (hDs p hps).hasFDerivWithinAt.union
    by_cases hpt : p ∈ t
    · rw [heq p hps hpt]
      exact (hDt p hpt).hasFDerivWithinAt
    · exact HasFDerivWithinAt.of_notMem_closure (by simpa only [ht.closure_eq] using hpt)
  have hderT : ∀ p ∈ t, HasFDerivWithinAt f (fderivWithin ℝ f t p) (s ∪ t) p := by
    intro p hpt
    apply HasFDerivWithinAt.union _ (hDt p hpt).hasFDerivWithinAt
    by_cases hps : p ∈ s
    · rw [← heq p hps hpt]
      exact (hDs p hps).hasFDerivWithinAt
    · exact HasFDerivWithinAt.of_notMem_closure (by simpa only [hs.closure_eq] using hps)
  have hD : DifferentiableOn ℝ f (s ∪ t) := by
    intro p hp
    rcases hp with hps | hpt
    · exact (hderS p hps).differentiableWithinAt
    · exact (hderT p hpt).differentiableWithinAt
  have hfdS : EqOn (fderivWithin ℝ f (s ∪ t)) (fderivWithin ℝ f s) s :=
    fun p hp => (hderS p hp).fderivWithin (hU p (Or.inl hp))
  have hfdT : EqOn (fderivWithin ℝ f (s ∪ t)) (fderivWithin ℝ f t) t :=
    fun p hp => (hderT p hp).fderivWithin (hU p (Or.inr hp))
  have hCs : ContinuousOn (fderivWithin ℝ f (s ∪ t)) s :=
    ((hfs.fderivWithin hsU (m := 0) (by norm_num)).continuousOn).congr hfdS
  have hCt : ContinuousOn (fderivWithin ℝ f (s ∪ t)) t :=
    ((hft.fderivWithin htU (m := 0) (by norm_num)).continuousOn).congr hfdT
  rw [show (1 : WithTop ℕ∞) = 0 + 1 by norm_num, contDiffOn_succ_iff_fderivWithin hU]
  exact ⟨hD, by simp, by simpa only [contDiffOn_zero] using hCs.union_of_isClosed hCt hs ht⟩
open Set Calc
/-- Graph node GT-20, full C^k pasting after normal-jet matching. The two closed pieces may be triangular; their common interface is the outgoing segment from the centre. Pure normal jets suffice at every finite order: mixed jets follow by trace differentiation and Schwarz, with no extra mixed-jet hypothesis. -/
theorem gt20_paste_of_normalJets {s t : Set (ℝ × ℝ)} {a c b : ℝ} (hab : c < b) (hs : IsClosed s) (ht : IsClosed t)
    (hsU : UniqueDiffOn ℝ s) (htU : UniqueDiffOn ℝ t) (hscl : s ⊆ closure (interior s)) (htcl : t ⊆ closure (interior t))
    (hinterface : s ∩ t = {p : ℝ × ℝ | p.1 = a ∧ p.2 ∈ Icc c b}) (k : ℕ) : ∀ {f : ℝ × ℝ → ℝ}, ContDiffOn ℝ k f s → ContDiffOn ℝ k f t →
    (∀ j ≤ k, ∀ v ∈ Icc c b, ((partialU s)^[j] f) (a, v) = ((partialU t)^[j] f) (a, v)) → ContDiffOn ℝ k f (s ∪ t) := by
  have hL : ∀ v ∈ Icc c b, (a, v) ∈ s := by
    intro v hv
    exact ((show (a, v) ∈ s ∩ t by rw [hinterface]; exact ⟨rfl, hv⟩)).1
  have hR : ∀ v ∈ Icc c b, (a, v) ∈ t := by
    intro v hv
    exact ((show (a, v) ∈ s ∩ t by rw [hinterface]; exact ⟨rfl, hv⟩)).2
  have hU : UniqueDiffOn ℝ (s ∪ t) := by
    intro p hp
    rcases hp with hps | hpt
    · exact (hsU p hps).mono subset_union_left
    · exact (htU p hpt).mono subset_union_right
  induction k with
  | zero =>
    intro f hfs hft _
    change ContDiffOn ℝ 0 f (s ∪ t)
    exact contDiffOn_zero.mpr (hfs.continuousOn.union_of_isClosed hft.continuousOn hs ht)
  | succ k ih =>
    intro f hfs hft htr
    have hDs := hfs.differentiableOn (by exact_mod_cast (show k + 1 ≠ 0 by omega))
    have hDt := hft.differentiableOn (by exact_mod_cast (show k + 1 ≠ 0 by omega))
    have hfirst : ∀ p ∈ s, p ∈ t → partialU s f p = partialU t f p ∧
        partialV s f p = partialV t f p := by
      rintro ⟨u, v⟩ hps hpt
      have hm : u = a ∧ v ∈ Icc c b := by
        change (u, v) ∈ {p : ℝ × ℝ | p.1 = a ∧ p.2 ∈ Icc c b}
        rw [← hinterface]
        exact ⟨hps, hpt⟩
      obtain ⟨rfl, hv⟩ := hm
      exact ⟨htr 1 (by omega) v hv,
        gt20_tangential_eq hab hL hR hDs hDt (fun _ _ => rfl) v hv⟩
    have hf1 := gt20_c1_union hs ht hsU htU
      (hfs.of_le (by exact_mod_cast (show 1 ≤ k + 1 by omega)))
      (hft.of_le (by exact_mod_cast (show 1 ≤ k + 1 by omega))) hfirst
    have hDU := hf1.differentiableOn one_ne_zero
    have hfdS : EqOn (fderivWithin ℝ f (s ∪ t)) (fderivWithin ℝ f s) s := fun p hp =>
      (fderivWithin_subset subset_union_left (hsU p hp) (hDU p (Or.inl hp))).symm
    have hfdT : EqOn (fderivWithin ℝ f (s ∪ t)) (fderivWithin ℝ f t) t := fun p hp =>
      (fderivWithin_subset subset_union_right (htU p hp) (hDU p (Or.inr hp))).symm
    have hUs : EqOn (partialU (s ∪ t) f) (partialU s f) s := fun p hp => by
      unfold partialU; rw [hfdS hp]
    have hUt : EqOn (partialU (s ∪ t) f) (partialU t f) t := fun p hp => by
      unfold partialU; rw [hfdT hp]
    have hVs : EqOn (partialV (s ∪ t) f) (partialV s f) s := fun p hp => by
      unfold partialV; rw [hfdS hp]
    have hVt : EqOn (partialV (s ∪ t) f) (partialV t f) t := fun p hp => by
      unfold partialV; rw [hfdT hp]
    have hgU : ContDiffOn ℝ k (partialU (s ∪ t) f) (s ∪ t) := by
      apply ih ((contDiffOn_partialU hsU hfs).congr hUs) ((contDiffOn_partialU htU hft).congr hUt)
      intro j hj v hv
      rw [GGGou2.iterate_partialU_congr j hUs (hL v hv), GGGou2.iterate_partialU_congr j hUt (hR v hv),
        ← Function.iterate_succ_apply (partialU s), ← Function.iterate_succ_apply (partialU t)]
      exact htr (j + 1) (by omega) v hv
    have hgV : ContDiffOn ℝ k (partialV (s ∪ t) f) (s ∪ t) := by
      apply ih ((contDiffOn_partialV hsU hfs).congr hVs) ((contDiffOn_partialV htU hft).congr hVt)
      intro j hj v hv
      rw [GGGou2.iterate_partialU_congr j hVs (hL v hv), GGGou2.iterate_partialU_congr j hVt (hR v hv),
        GGGou2.iterate_partialU_partialV_comm hsU hscl j (hfs.of_le (by norm_cast; omega)) (hL v hv),
        GGGou2.iterate_partialU_partialV_comm htU htcl j (hft.of_le (by norm_cast; omega)) (hR v hv)]
      exact gt20_tangential_eq hab hL hR
        ((GGGou2.contDiffOn_iterate_partialU hsU j 1 (hfs.of_le (by norm_cast; omega))).differentiableOn one_ne_zero)
        ((GGGou2.contDiffOn_iterate_partialU htU j 1 (hft.of_le (by norm_cast; omega))).differentiableOn one_ne_zero)
        (fun w hw => htr j (by omega) w hw) v hv
    rw [show ((k + 1 : ℕ) : WithTop ℕ∞) = (k : WithTop ℕ∞) + 1 by norm_cast,
      contDiffOn_succ_iff_fderivWithin hU]
    refine ⟨hDU, by simp, ?_⟩
    have heqD : EqOn (fderivWithin ℝ f (s ∪ t))
        (fun p => partialU (s ∪ t) f p • ContinuousLinearMap.fst ℝ ℝ ℝ +
          partialV (s ∪ t) f p • ContinuousLinearMap.snd ℝ ℝ ℝ) (s ∪ t) :=
      fun p _ => fderivWithin_eq_partials (s ∪ t) f p
    exact ((hgU.smul contDiffOn_const).add (hgV.smul contDiffOn_const)).congr heqD
/-- Graph node GT-20, pasting two distinct field representatives. Equality of pure normal jets gives the C^k piecewise field on both closed sides, including the centre endpoint. -/
theorem gt20_piecewise_of_normalJets {s t : Set (ℝ × ℝ)} {a c b : ℝ} {f g : ℝ × ℝ → ℝ} {k : ℕ}
    (hab : c < b) (hs : IsClosed s) (ht : IsClosed t) (hsU : UniqueDiffOn ℝ s) (htU : UniqueDiffOn ℝ t)
    (hscl : s ⊆ closure (interior s)) (htcl : t ⊆ closure (interior t)) (hinterface : s ∩ t = {p : ℝ × ℝ | p.1 = a ∧ p.2 ∈ Icc c b})
    (hf : ContDiffOn ℝ k f s) (hg : ContDiffOn ℝ k g t) (hjets : ∀ j ≤ k, ∀ v ∈ Icc c b,
    ((partialU s)^[j] f) (a, v) = ((partialU t)^[j] g) (a, v)) : ∃ h : ℝ × ℝ → ℝ, EqOn h f s ∧ EqOn h g t ∧ ContDiffOn ℝ k h (s ∪ t) := by
  classical
  let h : ℝ × ℝ → ℝ := s.piecewise f g
  have heS : EqOn h f s := fun p hp => Set.piecewise_eq_of_mem s f g hp
  have heT : EqOn h g t := by
    intro p hp
    by_cases hps : p ∈ s
    · have hi : p.1 = a ∧ p.2 ∈ Icc c b := by
        change p ∈ {q : ℝ × ℝ | q.1 = a ∧ q.2 ∈ Icc c b}
        rw [← hinterface]
        exact ⟨hps, hp⟩
      rw [heS hps]
      have he := hjets 0 (Nat.zero_le k) p.2 hi.2
      simpa only [Function.iterate_zero, id_eq, ← hi.1, Prod.mk.eta] using he
    · exact Set.piecewise_eq_of_notMem s f g hps
  refine ⟨h, heS, heT, gt20_paste_of_normalJets hab hs ht hsU htU hscl htcl hinterface k
    (hf.congr heS) (hg.congr heT) ?_⟩
  intro j hj v hv
  have hp : (a, v) ∈ s ∩ t := by rw [hinterface]; exact ⟨rfl, hv⟩
  rw [GGGou2.iterate_partialU_congr j heS hp.1,
    GGGou2.iterate_partialU_congr j heT hp.2]
  exact hjets j hj v hv
/-- The left closed centre-domain piece in GT-20: cut the closed centre triangle at the outgoing line u=c. -/
def centreLeftPiece (a c b : ℝ) : Set (ℝ × ℝ) :=
  CentreExt.centreTriangle a b ∩ {p | p.1 ≤ c}
/-- Graph node GT-20, centre-domain geometry: the left piece has unique within-domain derivatives and all its boundary points are limits of interior points. This includes the centre vertex. -/
theorem gt20_centreLeft_geometry {a c b : ℝ} (hac : a < c) (hcb : c < b) : IsClosed (centreLeftPiece a c b) ∧
    UniqueDiffOn ℝ (centreLeftPiece a c b) ∧ (centreLeftPiece a c b ⊆ closure (interior (centreLeftPiece a c b))) ∧
    Convex ℝ (centreLeftPiece a c b) ∧ (interior (centreLeftPiece a c b)).Nonempty := by
  have hclosed : IsClosed (CentreExt.centreTriangle a b) :=
    (isClosed_le continuous_const continuous_fst).inter
      ((isClosed_le continuous_fst continuous_snd).inter
        (isClosed_le continuous_snd continuous_const))
  have hconv : Convex ℝ (centreLeftPiece a c b) :=
    (CentreExt.convex_centreTriangle a b).inter (convex_halfSpace_le ⟨fun _ _ => rfl, fun _ _ => rfl⟩ c)
  have hnon : (interior (centreLeftPiece a c b)).Nonempty := by
    let O : Set (ℝ × ℝ) := {p | a < p.1 ∧ p.1 < p.2 ∧ p.2 < b ∧ p.1 < c}
    have hO : IsOpen O :=
      (isOpen_lt continuous_const continuous_fst).inter
        ((isOpen_lt continuous_fst continuous_snd).inter
          ((isOpen_lt continuous_snd continuous_const).inter
            (isOpen_lt continuous_fst continuous_const)))
    have hsub : O ⊆ centreLeftPiece a c b := by
      intro p hp
      exact ⟨⟨hp.1.le, hp.2.1.le, hp.2.2.1.le⟩, hp.2.2.2.le⟩
    refine ⟨((a+c)/2, (c+b)/2), interior_maximal hsub hO ?_⟩
    dsimp only [O, mem_ofPred_eq]
    constructor
    · linarith
    constructor
    · linarith
    constructor <;> linarith
  exact ⟨hclosed.inter (isClosed_le continuous_fst continuous_const),
    uniqueDiffOn_convex hconv hnon,
    (fun _ hp => GT03.mem_closure_interior_of_convex hconv hnon hp),hconv,hnon⟩
/-- Regular centre for GT-20, exactly GENERAL-THEORY section 0 L.73: radius zero on Gamma, strictly positive off Gamma, and zero centre mass. The solution equations and differentiability remain in the frozen carrier. -/
structure GluingRegularCentre (Λ : ℝ) (D : Set (ℝ × ℝ)) (Ω r : ℝ × ℝ → ℝ) : Prop where
  radiusZero : ∀ t : ℝ, (t,t) ∈ D → r (t,t) = 0
  radiusPositive : ∀ p ∈ D, p.1 < p.2 → 0 < r p
  massZero : ∀ t : ℝ, (t,t) ∈ D → hawkingMass Λ D Ω r (t,t) = 0
/-- Pure rectangular part of 's side-domain geometry (GENERAL-THEORY
L.669–678, review): nondegenerate half-rectangles around an
interior seam point, entirely off the diagonal. Positivity is supplied by RC. -/
structure OutgoingRectPatch (DL DR : Set (ℝ × ℝ)) (a v : ℝ) where
  IL : Set ℝ
  IR : Set ℝ
  J : Set ℝ
  ordL : IL.OrdConnected
  ordR : IR.OrdConnected
  ordJ : J.OrdConnected
  nontrivL : IL.Nontrivial
  nontrivR : IR.Nontrivial
  nontrivJ : J.Nontrivial
  memL : a ∈ IL
  memR : a ∈ IR
  nhdsJ : J ∈ nhds v
  subsetL : IL ×ˢ J ⊆ DL
  subsetR : IR ×ˢ J ⊆ DR
  awayL : ∀ p ∈ IL ×ˢ J, p.1 < p.2
  awayR : ∀ p ∈ IR ×ˢ J, p.1 < p.2
/-- The local closed-side patches in. Closed nondegenerate rectangles,
centre triangles and their cuts are convex and have nonempty interior; common
relative neighbourhood restrictions have smaller such closed patches. The
neighbourhood field refers to the union, so retained endpoints are one-sided. -/
structure ClosedSidePatch (DL DR : Set (ℝ × ℝ)) (a b : ℝ) (p : ℝ × ℝ) where
  left : Set (ℝ × ℝ)
  right : Set (ℝ × ℝ)
  lo : ℝ
  hi : ℝ
  nondegenerate : lo < hi
  closedL : IsClosed left
  closedR : IsClosed right
  convexL : Convex ℝ left
  convexR : Convex ℝ right
  interiorL : (interior left).Nonempty
  interiorR : (interior right).Nonempty
  subsetL : left ⊆ DL
  subsetR : right ⊆ DR
  interface : left ∩ right = {q : ℝ × ℝ | q.1 = a ∧ q.2 ∈ Icc lo hi}
  range : Icc lo hi ⊆ Icc a b
  point : p ∈ left ∪ right
  neighbourhood : left ∪ right ∈ 𝓝[DL ∪ DR] p
/-- Minimal unfrozen geometry carrier for GT-20 AS: full seam,
relative closed cover, off-centre half-rectangles and local closed patches.
Every field is geometric. There is no jet, differential equation, inverse,
transport solution or regularity conclusion among its fields. -/
structure OutgoingGluingGeometry (DL DR : Set (ℝ × ℝ)) (a b : ℝ) where
  nondegenerate : a < b
  sideL : DL ⊆ {p | p.1 ≤ a}
  sideR : DR ⊆ {p | a ≤ p.1}
  interface : DL ∩ DR = {p : ℝ × ℝ | p.1 = a ∧ p.2 ∈ Icc a b}
  closedL : closure DL ∩ (DL ∪ DR) ⊆ DL
  closedR : closure DR ∩ (DL ∪ DR) ⊆ DR
  rectangles : ∀ v ∈ Ioo a b, Nonempty (OutgoingRectPatch DL DR a v)
  patches : ∀ p ∈ DL ∩ DR, Nonempty (ClosedSidePatch DL DR a b p)
/-- Graph node GT-20: RC supplies the positivity in every geometric
punctured patch; it is not an added premise of the transport induction. -/
theorem gt20_positive_patches {DL DR : Set (ℝ × ℝ)} {a b Λ : ℝ}
    {ΩL rL ΩR rR : ℝ × ℝ → ℝ} (G : OutgoingGluingGeometry DL DR a b)
    (hL : GluingRegularCentre Λ DL ΩL rL) (hR : GluingRegularCentre Λ DR ΩR rR) :
    ∀ v ∈ Ioo a b, Nonempty (InterfacePatch DL DR rL rR a v) := by
  intro v hv
  obtain ⟨P⟩ := G.rectangles v hv
  exact ⟨⟨P.IL,P.IR,P.J,P.ordL,P.ordR,P.ordJ,P.nontrivL,P.nontrivR,P.nontrivJ,
    P.memL,P.memR,P.nhdsJ,P.subsetL,P.subsetR,
    (fun p hp => hL.radiusPositive p (P.subsetL hp) (P.awayL p hp)),
    (fun p hp => hR.radiusPositive p (P.subsetR hp) (P.awayR p hp))⟩⟩
/-- Graph node GT-20 (GENERAL-THEORY L.678): normal jets suffice
for C^k pasting on the whole qualified relative closed cover. All mixed jets
are derived on local closed patches. Off the seam relative closedness makes
the existing side regularity a relative neighbourhood statement. -/
theorem gt20_qualified_paste {DL DR : Set (ℝ × ℝ)} {a b : ℝ} {k : ℕ}
    {f g : ℝ × ℝ → ℝ} (G : OutgoingGluingGeometry DL DR a b)
    (hDL : UniqueDiffOn ℝ DL) (hDR : UniqueDiffOn ℝ DR)
    (hf : ContDiffOn ℝ k f DL) (hg : ContDiffOn ℝ k g DR)
    (hjets : ∀ j ≤ k, ∀ v ∈ Icc a b,
      ((partialU DL)^[j] f) (a,v) = ((partialU DR)^[j] g) (a,v)) :
    ∃ h : ℝ × ℝ → ℝ, EqOn h f DL ∧ EqOn h g DR ∧ ContDiffOn ℝ k h (DL ∪ DR) := by
  classical
  let h := DL.piecewise f g
  have heL : EqOn h f DL := fun p hp => Set.piecewise_eq_of_mem DL f g hp
  have heR : EqOn h g DR := by
    intro p hp
    by_cases hpL : p ∈ DL
    · have hs : p.1 = a ∧ p.2 ∈ Icc a b := by
        change p ∈ {q : ℝ × ℝ | q.1 = a ∧ q.2 ∈ Icc a b}
        rw [← G.interface]; exact ⟨hpL,hp⟩
      rw [heL hpL]
      have he := hjets 0 (Nat.zero_le k) p.2 hs.2
      simpa only [Function.iterate_zero,id_eq,← hs.1,Prod.mk.eta] using he
    · exact Set.piecewise_eq_of_notMem DL f g hpL
  have hregL := hf.congr heL
  have hregR := hg.congr heR
  refine ⟨h,heL,heR,?_⟩
  intro p hp
  by_cases hpL : p ∈ DL
  · by_cases hpR : p ∈ DR
    · obtain ⟨P⟩ := G.patches p ⟨hpL,hpR⟩
      have hSU := uniqueDiffOn_convex P.convexL P.interiorL
      have hTU := uniqueDiffOn_convex P.convexR P.interiorR
      have hlocal := gt20_paste_of_normalJets P.nondegenerate P.closedL P.closedR hSU hTU
        (fun _ hq => GT03.mem_closure_interior_of_convex P.convexL P.interiorL hq)
        (fun _ hq => GT03.mem_closure_interior_of_convex P.convexR P.interiorR hq) P.interface k
        (hregL.mono P.subsetL) (hregR.mono P.subsetR) (by
          intro j hj v hv
          have hs : (a,v) ∈ P.left ∩ P.right := by rw [P.interface]; exact ⟨rfl,hv⟩
          rw [gt20_iterate_partialU_subset P.subsetL hSU hDL j (hregL.of_le (by exact_mod_cast hj)) hs.1,
            gt20_iterate_partialU_subset P.subsetR hTU hDR j (hregR.of_le (by exact_mod_cast hj)) hs.2,
            GGGou2.iterate_partialU_congr j heL (P.subsetL hs.1),
            GGGou2.iterate_partialU_congr j heR (P.subsetR hs.2)]
          exact hjets j hj v (P.range hv))
      exact (hlocal p P.point).mono_of_mem_nhdsWithin P.neighbourhood
    · have hnot : p ∉ closure DR := fun hc => hpR (G.closedR ⟨hc,hp⟩)
      have hnear : DL ∈ 𝓝[DL ∪ DR] p := by
        apply Filter.mem_of_superset (inter_mem_nhdsWithin (DL ∪ DR)
          (isClosed_closure.isOpen_compl.mem_nhds hnot))
        intro q hq
        exact hq.1.resolve_right (fun hqr => hq.2 (subset_closure hqr))
      exact (hregL p hpL).mono_of_mem_nhdsWithin hnear
  · have hpR : p ∈ DR := hp.resolve_left hpL
    have hnot : p ∉ closure DL := fun hc => hpL (G.closedL ⟨hc,hp⟩)
    have hnear : DR ∈ 𝓝[DL ∪ DR] p := by
      apply Filter.mem_of_superset (inter_mem_nhdsWithin (DL ∪ DR)
        (isClosed_closure.isOpen_compl.mem_nhds hnot))
      intro q hq
      exact hq.1.resolve_left (fun hql => hq.2 (subset_closure hql))
    exact (hregR p hpR).mono_of_mem_nhdsWithin hnear


/-- Graph node GT-20 AS (GENERAL-THEORY L.666–678): on the qualified
relative closed side domains, agreement on the full seam and the prescribed
centre radius/log-lapse jets give glued C^k lapse/scalar and C^(k+1) radius.
The all-order transversal hierarchy, singular bounded selection and mixed
jet pasting are proved here; the domain carrier contains geometry only. -/
theorem gt20_qualified_gluing {DL DR : Set (ℝ × ℝ)} {a b Λ : ℝ} {k : ℕ}
    {ΩL rL φL ΩR rR φR : ℝ × ℝ → ℝ} (G : OutgoingGluingGeometry DL DR a b)
    (hL : IsDoubleNullSolution k Λ DL ΩL rL φL) (hR : IsDoubleNullSolution k Λ DR ΩR rR φR)
    (hRCL : GluingRegularCentre Λ DL ΩL rL) (hRCR : GluingRegularCentre Λ DR ΩR rR)
    (hΩ : ∀ v ∈ Icc a b, ΩL (a,v) = ΩR (a,v))
    (hr : ∀ v ∈ Icc a b, rL (a,v) = rR (a,v))
    (hφ : ∀ v ∈ Icc a b, φL (a,v) = φR (a,v))
    (hinitr : ∀ j ≤ k+1, ((partialU DL)^[j] rL) (a,a) = ((partialU DR)^[j] rR) (a,a))
    (hinitω : ∀ j ≤ k, ((partialU DL)^[j] (fun p => Real.log (ΩL p))) (a,a) =
      ((partialU DR)^[j] (fun p => Real.log (ΩR p))) (a,a)) :
    ∃ Ω r φ : ℝ × ℝ → ℝ,
      EqOn Ω ΩL DL ∧ EqOn Ω ΩR DR ∧ EqOn r rL DL ∧ EqOn r rR DR ∧ EqOn φ φL DL ∧ EqOn φ φR DR ∧
      ContDiffOn ℝ k Ω (DL ∪ DR) ∧ ContDiffOn ℝ (k+1 : ℕ) r (DL ∪ DR) ∧ ContDiffOn ℝ k φ (DL ∪ DR) := by
  have trace (v : ℝ) (hv : v ∈ Icc a b) : (a,v) ∈ DL ∩ DR := by
    rw [G.interface]; exact ⟨rfl,hv⟩
  obtain ⟨hjets,hrjets⟩ := gt20_all_normalJets G.nondegenerate hL hR
    (fun v hv => (trace v hv).1) (fun v hv => (trace v hv).2) (gt20_positive_patches G hRCL hRCR)
    hΩ hr hφ (hRCL.radiusZero a (trace a ⟨le_rfl,G.nondegenerate.le⟩).1)
    (fun v hv => hRCL.radiusPositive _ (trace v (Ioc_subset_Icc_self hv)).1 hv.1) hinitr hinitω
  obtain ⟨Ω,hΩL,hΩR,hΩc⟩ := gt20_qualified_paste G hL.2.1 hR.2.1 hL.2.2.1 hR.2.2.1
    (fun j hj v hv => (hjets j hj v hv).2.2)
  obtain ⟨r,hrL,hrR,hrc⟩ := gt20_qualified_paste G hL.2.1 hR.2.1 hL.2.2.2.1 hR.2.2.2.1 hrjets
  obtain ⟨φ,hφL,hφR,hφc⟩ := gt20_qualified_paste G hL.2.1 hR.2.1 hL.2.2.2.2.1 hR.2.2.2.2.1
    (fun j hj v hv => (hjets j hj v hv).1)
  exact ⟨Ω,r,φ,hΩL,hΩR,hrL,hrR,hφL,hφR,hΩc,hrc,hφc⟩


/-- Graph node GT-20 (BRANCH-NEGATIVE L.344–364): the exact
triangular domains of BN-09 satisfy the geometry-only carrier. All local
patch, full-interface and relative closed-cover fields are discharged. -/
theorem gt20_triangular_geometry {A a b : ℝ} (hAa : A < a) (hab : a < b) :
    Nonempty (OutgoingGluingGeometry (centreLeftPiece A a b) (CentreExt.centreTriangle a b) a b) := by
  obtain ⟨hcL,_,_,hvL,hiL⟩ := gt20_centreLeft_geometry hAa hab
  have hcR : IsClosed (CentreExt.centreTriangle a b) :=
    (isClosed_le continuous_const continuous_fst).inter
      ((isClosed_le continuous_fst continuous_snd).inter (isClosed_le continuous_snd continuous_const))
  have he : centreLeftPiece A a b ∩ CentreExt.centreTriangle a b =
      {p : ℝ × ℝ | p.1 = a ∧ p.2 ∈ Icc a b} := by
    ext p
    simp only [centreLeftPiece,CentreExt.centreTriangle,mem_inter_iff,mem_ofPred_eq,mem_Icc]
    constructor
    · rintro ⟨⟨h,hu⟩,h'⟩
      exact ⟨le_antisymm hu h'.1,h'.1.trans h'.2.1,h'.2.2⟩
    · rintro ⟨hu,hv⟩
      subst hu
      exact ⟨⟨⟨hAa.le,hv.1,hv.2⟩,le_rfl⟩,le_rfl,hv⟩
  refine ⟨⟨hab,(fun _ hp => hp.2),(fun _ hp => hp.1),he,?_,?_,?_,?_⟩⟩
  · rw [hcL.closure_eq]; exact inter_subset_left
  · rw [hcR.closure_eq]; exact inter_subset_left
  · intro v hv
    let δ := min (a-A) (min (v-a) (b-v))/4
    have hd : 0 < δ := div_pos (lt_min (sub_pos.mpr hAa) (lt_min (sub_pos.mpr hv.1) (sub_pos.mpr hv.2))) (by norm_num)
    have hmA := min_le_left (a-A) (min (v-a) (b-v))
    have hmv := (min_le_right (a-A) (min (v-a) (b-v))).trans (min_le_left _ _)
    have hmb := (min_le_right (a-A) (min (v-a) (b-v))).trans (min_le_right _ _)
    have hdA : δ < a-A := by dsimp [δ]; linarith
    have hdv : 2*δ < v-a := by dsimp [δ]; linarith [hv.1]
    have hdb : δ < b-v := by dsimp [δ]; linarith [hv.2]
    let IL := Icc (a-δ) a
    let IR := Icc a (a+δ)
    let J := Ioo (v-δ) (v+δ)
    have subL : IL ×ˢ J ⊆ centreLeftPiece A a b := by
      intro p hp
      exact ⟨⟨by dsimp [IL] at hp; linarith [hp.1.1],
        by dsimp [IL,J] at hp; linarith [hp.1.2,hp.2.1],
        by dsimp [J] at hp; linarith [hp.2.2]⟩,hp.1.2⟩
    have subR : IR ×ˢ J ⊆ CentreExt.centreTriangle a b := by
      intro p hp
      exact ⟨hp.1.1,by dsimp [IR,J] at hp; linarith [hp.1.2,hp.2.1],
        by dsimp [J] at hp; linarith [hp.2.2]⟩
    refine ⟨⟨IL,IR,J,ordConnected_Icc,ordConnected_Icc,ordConnected_Ioo,?_,?_,?_,?_,?_,?_,subL,subR,?_,?_⟩⟩
    · exact ⟨a-δ,⟨le_rfl,by linarith⟩,a,⟨by linarith,le_rfl⟩,by linarith⟩
    · exact ⟨a,⟨le_rfl,by linarith⟩,a+δ,⟨by linarith,le_rfl⟩,by linarith⟩
    · exact ⟨v,⟨by linarith,by linarith⟩,v+δ/2,⟨by linarith,by linarith⟩,by linarith⟩
    · exact ⟨by linarith,le_rfl⟩
    · exact ⟨le_rfl,by linarith⟩
    · exact Ioo_mem_nhds (by linarith) (by linarith)
    · intro p hp; dsimp [IL,J] at hp; linarith [hp.1.2,hp.2.1]
    · intro p hp; dsimp [IR,J] at hp; linarith [hp.1.2,hp.2.1]
  · intro p hp
    exact ⟨⟨centreLeftPiece A a b,CentreExt.centreTriangle a b,a,b,hab,hcL,hcR,
      hvL,CentreExt.convex_centreTriangle a b,hiL,CentreExt.interior_centreTriangle_nonempty hab,
      Subset.rfl,Subset.rfl,he,Subset.rfl,Or.inl hp.1,self_mem_nhdsWithin⟩⟩


/-- Graph node GT-20 AS, BN-09 specialization (BRANCH-NEGATIVE
L.344–364): the geometry adapter discharges every geometric hypothesis,
leaving exactly the two frozen solutions, RC, seam values and vertex jets. -/
theorem gt20_triangular_gluing {A a b Λ : ℝ} {k : ℕ} {ΩL rL φL ΩR rR φR : ℝ × ℝ → ℝ} (hAa : A < a) (hab : a < b)
    (hL : IsDoubleNullSolution k Λ (centreLeftPiece A a b) ΩL rL φL) (hR : IsDoubleNullSolution k Λ (CentreExt.centreTriangle a b) ΩR rR φR)
    (hRCL : GluingRegularCentre Λ (centreLeftPiece A a b) ΩL rL) (hRCR : GluingRegularCentre Λ (CentreExt.centreTriangle a b) ΩR rR)
    (hΩ : ∀ v ∈ Icc a b, ΩL (a,v) = ΩR (a,v)) (hr : ∀ v ∈ Icc a b, rL (a,v) = rR (a,v))
    (hφ : ∀ v ∈ Icc a b, φL (a,v) = φR (a,v)) (hinitr : ∀ j ≤ k+1, ((partialU (centreLeftPiece A a b))^[j] rL) (a,a) =
    ((partialU (CentreExt.centreTriangle a b))^[j] rR) (a,a)) (hinitω : ∀ j ≤ k, ((partialU (centreLeftPiece A a b))^[j] (fun p => Real.log (ΩL p))) (a,a) =
    ((partialU (CentreExt.centreTriangle a b))^[j] (fun p => Real.log (ΩR p))) (a,a)) : ∃ Ω r φ : ℝ × ℝ → ℝ,
    EqOn Ω ΩL (centreLeftPiece A a b) ∧ EqOn Ω ΩR (CentreExt.centreTriangle a b) ∧ EqOn r rL (centreLeftPiece A a b) ∧ EqOn r rR (CentreExt.centreTriangle a b) ∧
    EqOn φ φL (centreLeftPiece A a b) ∧ EqOn φ φR (CentreExt.centreTriangle a b) ∧ ContDiffOn ℝ k Ω (CentreExt.centreTriangle A b) ∧
    ContDiffOn ℝ (k+1 : ℕ) r (CentreExt.centreTriangle A b) ∧ ContDiffOn ℝ k φ (CentreExt.centreTriangle A b) := by
  obtain ⟨G⟩ := gt20_triangular_geometry hAa hab
  have hu : centreLeftPiece A a b ∪ CentreExt.centreTriangle a b = CentreExt.centreTriangle A b := by
    ext p
    constructor
    · rintro (hp | hp)
      · exact hp.1
      · exact ⟨hAa.le.trans hp.1,hp.2⟩
    · intro hp
      by_cases hpa : p.1 ≤ a
      · exact Or.inl ⟨hp,hpa⟩
      · exact Or.inr ⟨(lt_of_not_ge hpa).le,hp.2⟩
  simpa only [hu] using gt20_qualified_gluing G hL hR hRCL hRCR hΩ hr hφ hinitr hinitω

end CriticalCollapse.Gt36Q.Gluing
