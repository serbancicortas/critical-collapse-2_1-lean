module

public import CriticalCollapse.Proofs.MiscBGB.PhysicalSolution
public import CriticalCollapse.Proofs.MiscBGB.SourceGammaWeight
public import CriticalCollapse.Proofs.MiscBGB.PowerChart
public import CriticalCollapse.Proofs.DoubleNull.GT32

@[expose] public section
namespace CriticalCollapse.MiscBGB
open Set B0 Elem DoubleNull

/-- IIF-BG source chart (arXiv v1 L.1301,L2565): the negative real-power
chart and its literal inverse are smooth at every finite order. -/
theorem negative_power_chart_order (m : ℕ) {s : ℝ} (hs : 0 < s) :
    IsIncrDiffeoOn m (fun v : ℝ => -|v| ^ s)
      (fun V : ℝ => -|V| ^ (1 / s)) (Iio 0) (Iio 0) := by
  have hpos : ∀ t : ℝ, 0 < t → MapsTo (fun v : ℝ => -|v| ^ t) (Iio 0) (Iio 0) := by
    intro t ht v hv
    exact neg_neg_of_pos (Real.rpow_pos_of_pos (abs_pos.mpr hv.ne) t)
  have hinv : ∀ t : ℝ, 0 < t → LeftInvOn (fun V : ℝ => -|V| ^ (1 / t))
      (fun v : ℝ => -|v| ^ t) (Iio 0) := by
    intro t ht v hv
    dsimp only
    rw [abs_neg, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg v) t),
      ← Real.rpow_mul (abs_nonneg v), mul_one_div_cancel ht.ne', Real.rpow_one,
      abs_of_neg hv, neg_neg]
  have hcd : ∀ t : ℝ, ContDiffOn ℝ m (fun v : ℝ => -|v| ^ t) (Iio 0) := by
    intro t
    have hh : ContDiffOn ℝ m (fun v : ℝ => -(-v) ^ t) (Iio 0) :=
      ((contDiffOn_id.neg).rpow_const_of_ne (fun v hv => (neg_pos.mpr hv).ne')).neg
    exact hh.congr (fun v hv => by rw [abs_of_neg hv])
  refine ⟨ordConnected_Iio, ordConnected_Iio,
    ⟨-1, by norm_num, -2, by norm_num, by norm_num⟩,
    hpos s hs, hpos (1 / s) (by positivity), hinv s hs, ?_, hcd s, hcd (1 / s), ?_⟩
  · intro v hv
    have hi := hinv (1 / s) (by positivity) hv
    simpa only [one_div_one_div] using hi
  · intro v hv w hw hvw
    apply neg_lt_neg
    exact Real.rpow_lt_rpow (abs_nonneg w)
      (by rw [abs_of_neg hv, abs_of_neg hw]; linarith) hs


/-- IIF-BG source chart (arXiv v1 L.1301): the concrete background power
coordinate and its source inverse form a diffeomorphism of any finite order. -/
theorem background_power_chart (m : ℕ) {n : ℕ} (hn : 4 ≤ n) :
    IsIncrDiffeoOn m (B0.b0Vchart n) (B0.b0vOfV n) (Iio 0) (Iio 0) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  change IsIncrDiffeoOn m (fun v : ℝ => -|v| ^ (1/(2*(n:ℝ))))
    (fun V : ℝ => -|V| ^ (2*(n:ℝ))) (Iio 0) (Iio 0)
  simpa only [one_div_one_div] using negative_power_chart_order m
    (div_pos one_pos (mul_pos (by norm_num) hnR))

/-- IIF-BG source Jacobian (arXiv v1 L.1301): dv/dV is the printed
2n|V|^(2n-1) at every negative outgoing coordinate. -/
theorem background_inverse_power_jacobian (n : ℕ) {V : ℝ} (hV : V < 0) :
    derivWithin (B0.b0vOfV n) (Iio 0) V =
      2 * (n : ℝ) * |V| ^ (2 * (n : ℝ) - 1) := by
  have hh := (((hasDerivAt_id V).neg).rpow_const
    (p := 2*(n:ℝ)) (Or.inl (neg_ne_zero.mpr hV.ne))).neg
  have he : ∀ t ∈ Iio (0 : ℝ), B0.b0vOfV n t = -(-t) ^ (2*(n:ℝ)) := by
    intro t ht
    simp only [B0.b0vOfV,abs_of_neg ht]
  have hd := hh.hasDerivWithinAt.congr_of_mem he hV
  have hv := hd.derivWithin (isOpen_Iio.uniqueDiffOn V hV)
  rw [hv,abs_of_neg hV]
  change -(-1 * (2*(n:ℝ)) * (-V) ^ (2*(n:ℝ)-1)) =
    2*(n:ℝ) * (-V) ^ (2*(n:ℝ)-1)
  ring

/-- IIF-BG/IIF-R common-chart radius (II-F-CLOSE section 1.1): the
selected physical radius pulled back by v=-|V|^(2n). -/
noncomputable def bgCommonRadius {n : ℕ} {Λ : ℝ} (hn : 4 ≤ n) (hΛ : Λ < 0)
    (uIn : ℝ) (p : ℝ × ℝ) : ℝ :=
  bgSourceRadius hn hΛ uIn (p.1,B0.b0vOfV n p.2)

/-- IIF-BG/IIF-PHI common-chart scalar (II-F-CLOSE section 1.1): the
same source scalar evaluated at the inverse power coordinate. -/
noncomputable def bgCommonScalar {n : ℕ} {Λ : ℝ} (hn : 4 ≤ n) (hΛ : Λ < 0)
    (uIn : ℝ) (p : ℝ × ℝ) : ℝ :=
  bgSourceScalar hn hΛ uIn (p.1,B0.b0vOfV n p.2)

/-- IIF-BG common-chart squared lapse (arXiv v1 L.1301): the source lapse
times dv/dV. The derivative is within the negative coordinate interval. -/
noncomputable def bgCommonLapse {n : ℕ} {Λ : ℝ} (hn : 4 ≤ n) (hΛ : Λ < 0)
    (uIn : ℝ) (p : ℝ × ℝ) : ℝ :=
  bgSourceLapse hn hΛ uIn (p.1,B0.b0vOfV n p.2) *
    derivWithin (B0.b0vOfV n) (Iio 0) p.2

/-- IIF-BG/IIF-R source setup (II-F-CLOSE sections 1.1,3): the actual
selected background solves every finite-order frozen double-null system
on the whole common outgoing-chart domain, across the matching curve.
Covariance and the actual physical solution supply this internally. -/
theorem bgSource_common_chart_solution {n : ℕ} (hn : 4 ≤ n)
    {Λ : ℝ} (hΛ : Λ < 0) (uIn : ℝ)
    (hu : uIn ∈ Ico (-bgSourceCutoff hn hΛ) 0) (k : ℕ) (hk : 2 ≤ k) :
    IsDoubleNullSolution k Λ (B0.toUV n '' B0.b0D uIn)
      (bgCommonLapse hn hΛ uIn) (bgCommonRadius hn hΛ uIn)
      (bgCommonScalar hn hΛ uIn) := by
  have hc := background_power_chart (k+1) hn
  have hid : IsIncrDiffeoOn (k+1) (id : ℝ → ℝ) id univ univ :=
    ⟨ordConnected_univ,ordConnected_univ,
      ⟨0,mem_univ _,1,mem_univ _,by norm_num⟩,
      fun _ _ => mem_univ _,fun _ _ => mem_univ _,fun _ _ => rfl,fun _ _ => rfl,
      contDiffOn_id,contDiffOn_id,fun _ _ _ _ h => h⟩
  let R : IsNullReparam (k+1) id id (B0.b0Vchart n) (B0.b0vOfV n)
      univ univ (Iio 0) (Iio 0) (B0.b0D uIn) (B0.toUV n '' B0.b0D uIn) :=
    ⟨hid,hc,fun _ hp => ⟨mem_univ _,hp.2.2⟩,rfl⟩
  apply (isDoubleNullSolution_reparam_iff R ?_ ?_ ?_).2
    ((bgSource_solution hn hΛ uIn hu).1 k hk)
  · intro p hp
    change bgSourceRadius hn hΛ uIn (p.1,B0.b0vOfV n (B0.b0Vchart n p.2)) = _
    rw [hc.leftInvOn hp.2.2]
  · intro p hp
    change bgSourceScalar hn hΛ uIn (p.1,B0.b0vOfV n (B0.b0Vchart n p.2)) = _
    rw [hc.leftInvOn hp.2.2]
  · intro p hp
    change bgSourceLapse hn hΛ uIn (p.1,B0.b0vOfV n (B0.b0Vchart n p.2)) *
      derivWithin (B0.b0vOfV n) (Iio 0) (B0.b0Vchart n p.2) = _
    rw [hc.derivWithin_inv_eq (by omega) (hc.mapsTo hp.2.2),hc.leftInvOn hp.2.2]
    simp only [derivWithin_univ,deriv_id',one_mul,div_eq_mul_inv,Prod.mk.eta]

/-- IIF-BG common-chart lapse (arXiv v1 L.1301): the coordinate-derivative
representation is exactly the prescribed 2n|V|^(2n-1) lapse multiplier. -/
theorem bgCommon_lapse_eq {n : ℕ} {Λ : ℝ} (hn : 4 ≤ n) (hΛ : Λ < 0)
    (uIn : ℝ) (p : ℝ × ℝ) (hp : p.2 < 0) :
    bgCommonLapse hn hΛ uIn p =
      (2 * (n : ℝ) * |p.2| ^ (2 * (n : ℝ) - 1)) *
        bgSourceLapse hn hΛ uIn (p.1,B0.b0vOfV n p.2) := by
  rw [bgCommonLapse,background_inverse_power_jacobian n hp,mul_comm]

/-- IIF-BG common-chart restrictions (II-F-CLOSE section 2.1): on
Region II the common background is the outgoing physical source triple.
Every field and lapse multiplier is identified internally from the full
selected source. The common-domain restriction itself is separate. -/
theorem bgCommon_regionII_eq {n : ℕ} (hn : 4 ≤ n) {Λ : ℝ} (hΛ : Λ < 0)
    (uIn : ℝ) (hu : uIn ∈ Ico (-bgSourceCutoff hn hΛ) 0) :
    EqOn (bgCommonLapse hn hΛ uIn) (bgSourceOutgoingLapse hn hΛ uIn)
      (B0.toUV n '' B0.regionII n Λ uIn) ∧
    EqOn (bgCommonRadius hn hΛ uIn) (bgSourceOutgoingRadius hn hΛ uIn)
      (B0.toUV n '' B0.regionII n Λ uIn) ∧
    EqOn (bgCommonScalar hn hΛ uIn) (bgSourceOutgoingScalar hn hΛ uIn)
      (B0.toUV n '' B0.regionII n Λ uIn) := by
  have hchart := (bgSource_spec hn hΛ uIn hu).2.1.2.2.1
  have hi := (background_power_chart 3 hn).leftInvOn
  have hr : ∀ p ∈ B0.regionII n Λ uIn,
      (B0.toUV n p).1 = p.1 ∧ B0.b0vOfV n (B0.toUV n p).2 = p.2 := by
    intro p hp
    exact ⟨rfl,hi hp.2.2.2⟩
  refine ⟨?_,?_,?_⟩
  · rintro _ ⟨p,hp,rfl⟩
    rw [bgCommon_lapse_eq hn hΛ uIn _ (B0.b0Vchart_neg hp.2.2.2)]
    rw [(hr p hp).1,(hr p hp).2]
    exact (hchart p hp).1.symm
  · rintro _ ⟨p,hp,rfl⟩
    unfold bgCommonRadius
    rw [(hr p hp).1,(hr p hp).2]
    exact (hchart p hp).2.1.symm
  · rintro _ ⟨p,hp,rfl⟩
    unfold bgCommonScalar
    rw [(hr p hp).1,(hr p hp).2]
    exact (hchart p hp).2.2.symm

/-- IIF-BG source-domain inclusion (BRANCH-ZERO L114-144): the actual
IN31 centre segment puts the Region II matching boundary above the centre.
Thus its raw domain lies in the complete source domain without an extra
geometric premise or a new cutoff. -/
theorem bgSource_regionII_subset {n : ℕ} (hn : 4 ≤ n) {Λ : ℝ} (hΛ : Λ < 0)
    (uIn : ℝ) (hu : uIn ∈ Ico (-bgSourceCutoff hn hΛ) 0) :
    B0.regionII n Λ uIn ⊆ B0.b0D uIn := by
  intro p hp
  have hcentre := (bgSource_spec hn hΛ uIn hu).1.2.2.2.2.2.1 p.1 ⟨hp.1,hp.2.1⟩
  exact ⟨hp.1,hcentre.2.2.2.trans hp.2.2.1,hp.2.2.2⟩

/-- IIF-BG/IIF-R common-chart derivative restrictions (II-F-CLOSE
sections 1.1,2.1): the selected background's first partials agree with
the Region II source partials even on initial and matching boundaries.
The full-domain solution, inclusion and field restrictions are derived
internally; all partials use the frozen within-domain convention. -/
theorem bgCommon_regionII_partials {n : ℕ} (hn : 4 ≤ n) {Λ : ℝ} (hΛ : Λ < 0)
    (uIn : ℝ) (hu : uIn ∈ Ico (-bgSourceCutoff hn hΛ) 0) :
    let D := B0.toUV n '' B0.b0D uIn
    let R := B0.toUV n '' B0.regionII n Λ uIn
    ∀ p ∈ R,
      partialU D (bgCommonRadius hn hΛ uIn) p = partialU R (bgSourceOutgoingRadius hn hΛ uIn) p ∧
      partialV D (bgCommonRadius hn hΛ uIn) p = partialV R (bgSourceOutgoingRadius hn hΛ uIn) p ∧
      partialU D (bgCommonScalar hn hΛ uIn) p = partialU R (bgSourceOutgoingScalar hn hΛ uIn) p ∧
      partialV D (bgCommonScalar hn hΛ uIn) p = partialV R (bgSourceOutgoingScalar hn hΛ uIn) p := by
  intro D R
  have hsub : R ⊆ D := Set.image_mono (bgSource_regionII_subset hn hΛ uIn hu)
  have hsol := bgSource_common_chart_solution hn hΛ uIn hu 3 (by norm_num)
  have hsrc := (bgSource_spec hn hΛ uIn hu).2.1.2.1 3 (by norm_num)
  have hfields := bgCommon_regionII_eq hn hΛ uIn hu
  have transfer {f g : ℝ × ℝ → ℝ} (hfg : EqOn f g R) (hf : ContDiffOn ℝ 1 f D)
      {p : ℝ × ℝ} (hp : p ∈ R) :
      partialU D f p = partialU R g p ∧ partialV D f p = partialV R g p := by
    have hd := hf.differentiableOn (by norm_num) p (hsub hp)
    exact ⟨(Model2.partialU_subset hsub hsrc.2.1 hp hd).symm.trans (Calc.partialU_congr hfg hp),
      (Model2.partialV_subset hsub hsrc.2.1 hp hd).symm.trans (Calc.partialV_congr hfg hp)⟩
  intro p hp
  have hr := transfer hfields.2.1 (hsol.2.2.2.1.of_le (by norm_num)) hp
  have hphi := transfer hfields.2.2 (hsol.2.2.2.2.1.of_le (by norm_num)) hp
  exact ⟨hr.1,hr.2,hphi.1,hphi.2⟩

/-- S2-K20/IIF-BG common-chart jets (arXiv v1 L.1301,L1685-1788): all
finite within-domain Frechet jets of the actual common-chart fields
restrict to the same physical Region II jets, including the initial and
matching boundaries.
No jet equality is assumed as a root premise. -/
theorem bgCommon_regionII_jets {n : ℕ} (hn : 4 ≤ n) {Λ : ℝ} (hΛ : Λ < 0)
    (uIn : ℝ) (hu : uIn ∈ Ico (-bgSourceCutoff hn hΛ) 0) (j : ℕ) :
    let D := B0.toUV n '' B0.b0D uIn
    let R := B0.toUV n '' B0.regionII n Λ uIn
    ∀ p ∈ R,
      iteratedFDerivWithin ℝ j (bgCommonLapse hn hΛ uIn) D p =
        iteratedFDerivWithin ℝ j (bgSourceOutgoingLapse hn hΛ uIn) R p ∧
      iteratedFDerivWithin ℝ j (bgCommonRadius hn hΛ uIn) D p =
        iteratedFDerivWithin ℝ j (bgSourceOutgoingRadius hn hΛ uIn) R p ∧
      iteratedFDerivWithin ℝ j (bgCommonScalar hn hΛ uIn) D p =
        iteratedFDerivWithin ℝ j (bgSourceOutgoingScalar hn hΛ uIn) R p := by
  intro D R
  have hsub : R ⊆ D := Set.image_mono (bgSource_regionII_subset hn hΛ uIn hu)
  have hsol := bgSource_common_chart_solution hn hΛ uIn hu (max 2 j) (le_max_left _ _)
  have hsrc := (bgSource_spec hn hΛ uIn hu).2.1.2.1 2 le_rfl
  have hfields := bgCommon_regionII_eq hn hΛ uIn hu
  have transfer {f g : ℝ × ℝ → ℝ} (hfg : EqOn f g R) (hf : ContDiffOn ℝ j f D)
      {p : ℝ × ℝ} (hp : p ∈ R) :
      iteratedFDerivWithin ℝ j f D p = iteratedFDerivWithin ℝ j g R p := by
    rw [← iteratedFDerivWithin_subset hsub hsrc.2.1 hsol.2.1 hf hp]
    exact iteratedFDerivWithin_congr hfg hp j
  intro p hp
  exact ⟨transfer hfields.1 (hsol.2.2.1.of_le (by exact_mod_cast (le_max_right 2 j))) hp,
    transfer hfields.2.1 (hsol.2.2.2.1.of_le (by exact_mod_cast (show j ≤ max 2 j + 1 by omega))) hp,
    transfer hfields.2.2 (hsol.2.2.2.2.1.of_le (by exact_mod_cast (le_max_right 2 j))) hp⟩

/-- IIF-GAM actual common-chart Region II W bound (II-F-CLOSE
section 5): the physical lower-Jacobian estimate transfers to the complete
background chart, including both source boundary edges. -/
theorem bgCommon_regionII_W_bound {n : ℕ} (hn : 4 ≤ n) {Λ : ℝ} (hΛ : Λ < 0)
    (uIn : ℝ) (hu : uIn ∈ Ico (-bgSourceCutoff hn hΛ) 0)
    (p : ℝ × ℝ) (hp : p ∈ B0.toUV n '' B0.regionII n Λ uIn) :
    let D := B0.toUV n '' B0.b0D uIn
    let O := bgCommonLapse hn hΛ uIn
    let r := bgCommonRadius hn hΛ uIn
    0 < partialV D r p ∧
      0 ≤ O p / partialV D r p * r p / partialV D r p ∧
      O p / partialV D r p * r p / partialV D r p ≤
        bgSourceCoefficient hn hΛ ^ 4 * |p.1| ^ (b0c n ^ 2 + 1) /
          (|p.1| ^ (b0c n ^ 2 + 2) + |p.2| ^ (2 * (n : ℝ) - 1)) ^ 2 := by
  intro D O r
  have hfields := bgCommon_regionII_eq hn hΛ uIn hu
  have hpartial := (bgCommon_regionII_partials hn hΛ uIn hu p hp).2.1
  change partialV D r p = _ at hpartial
  have hO := hfields.1 hp
  have hr := hfields.2.1 hp
  change O p = _ at hO
  change r p = _ at hr
  rw [hpartial,hO,hr]
  exact bgSource_W_bound hn hΛ uIn hu p hp

/-- IIF-BG/IIF-GAM source pullback calculus (II-F-CLOSE section 1.1):
a raw C1 field has the same incoming derivative and the exact prescribed
outgoing Jacobian on the complete background chart, also at its boundary. -/
theorem bgCommon_pullback_partials {n : ℕ} (hn : 4 ≤ n) {Λ : ℝ} (hΛ : Λ < 0)
    (uIn : ℝ) (hu : uIn ∈ Ico (-bgSourceCutoff hn hΛ) 0)
    {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 1 f (B0.b0D uIn))
    (p : ℝ × ℝ) (hp : p ∈ B0.b0D uIn) :
    let D := B0.toUV n '' B0.b0D uIn
    let F : ℝ × ℝ → ℝ := fun q => f (q.1,B0.b0vOfV n q.2)
    partialU D F (B0.toUV n p) = partialU (B0.b0D uIn) f p ∧
      partialV D F (B0.toUV n p) =
        (2*(n:ℝ)*|(B0.toUV n p).2|^(2*(n:ℝ)-1)) * partialV (B0.b0D uIn) f p := by
  intro D F
  have hc := background_power_chart 2 hn
  have hid : IsIncrDiffeoOn 2 (id : ℝ → ℝ) id univ univ :=
    ⟨ordConnected_univ,ordConnected_univ,
      ⟨0,mem_univ _,1,mem_univ _,by norm_num⟩,
      fun _ _ => mem_univ _,fun _ _ => mem_univ _,fun _ _ => rfl,fun _ _ => rfl,
      contDiffOn_id,contDiffOn_id,fun _ _ _ _ h => h⟩
  let R : IsNullReparam 2 id id (B0.b0Vchart n) (B0.b0vOfV n)
      univ univ (Iio 0) (Iio 0) (B0.b0D uIn) D :=
    ⟨hid,hc,fun _ hp => ⟨mem_univ _,hp.2.2⟩,rfl⟩
  have he : ∀ q ∈ B0.b0D uIn, F (id q.1,B0.b0Vchart n q.2) = f q := by
    intro q hq
    change f (q.1,B0.b0vOfV n (B0.b0Vchart n q.2)) = f q
    rw [hc.leftInvOn hq.2.2]
  have H := partials_r_of_reparam (k := 1) R (by norm_num)
    ((bgSource_solution hn hΛ uIn hu).1 2 le_rfl).2.1 hf he hp
  have hj := background_inverse_power_jacobian n (B0.b0Vchart_neg (n := n) hp.2.2)
  change partialU D F (p.1,B0.b0Vchart n p.2) = partialU (B0.b0D uIn) f p ∧
    partialV D F (p.1,B0.b0Vchart n p.2) =
      (2*(n:ℝ)*|B0.b0Vchart n p.2|^(2*(n:ℝ)-1)) * partialV (B0.b0D uIn) f p
  simpa only [id_eq,derivWithin_univ,deriv_id',one_mul,hj] using H

/-- IIF-BG/IIF-GAM source Jacobian weight (II-F-CLOSE section 2.1):
|V|^(2n-1) is exactly |v|^(c^2) in the actual background power coordinate. -/
theorem background_chart_power_weight {n : ℕ} (hn : 4 ≤ n) (v : ℝ) :
    |B0.b0Vchart n v| ^ (2*(n:ℝ)-1) = |v| ^ (b0c n ^ 2) := by
  rw [B0.b0Vchart,abs_neg,abs_of_nonneg (Real.rpow_nonneg (abs_nonneg v) _),
    ← Real.rpow_mul (abs_nonneg v),b0Par_c_sq n hn]
  congr 1
  have hnR : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  field_simp

end CriticalCollapse.MiscBGB
