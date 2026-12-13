module

public import CriticalCollapse.Proofs.SideS3.S0Main
public import CriticalCollapse.Proofs.Loc4D3.Main

@[expose] public section
namespace CriticalCollapse.SmallSet2
open Set Abel Loc4 Loc4b SideS SideS2 SideS3 Loc4D3

/-- Graph node LOC4-S: every admissible iterated
time derivative commutes with the sideways EPD operator on the closed domain. -/
theorem loc4S_tCommute_iterate {t₀ δ : ℝ} (hδ : 0 < δ) (b : ℕ) :
    ∀ (n : ℕ) {g : ℝ × ℝ → ℝ},
      ContDiffOn ℝ (n + b : ℕ) g (sideTriangle t₀ δ) →
      EqOn ((partialV (sideTriangle t₀ δ))^[b] (sideS g))
        (sideS ((partialV (sideTriangle t₀ δ))^[b] g)) (sideTriangle t₀ δ) := by
  induction b with
  | zero => intro n g hg p hp; rfl
  | succ b ih =>
    intro n g hg
    have hg1 : ContDiffOn ℝ 1 g (sideTriangle t₀ δ) :=
      hg.of_le (by exact_mod_cast (show 1 ≤ n + (b + 1) by omega))
    have hgV : ContDiffOn ℝ (n + b : ℕ)
        (partialV (sideTriangle t₀ δ) g) (sideTriangle t₀ δ) :=
      contDiffOn_dirD (e := (0,1)) (uniqueDiffOn_sideTriangle hδ)
        (by simpa [Nat.add_assoc] using hg)
    have he : EqOn ((partialV (sideTriangle t₀ δ))^[b] (partialV (sideTriangle t₀ δ) (sideS g)))
        ((partialV (sideTriangle t₀ δ))^[b] (sideS (partialV (sideTriangle t₀ δ) g)))
        (sideTriangle t₀ δ) :=
      iterate_dirD_congr (e := (0,1)) b (gtCtS0_timeCommutation hδ hg1)
    intro p hp
    rw [Function.iterate_succ_apply, he hp, ih n hgV hp, Function.iterate_succ_apply]

/-- Graph node LOC4-S: identify the explicit time
kernel with the frozen temporal partial, including the centre. -/
theorem loc4S_timeKernel {t₀ δ : ℝ} {g : ℝ × ℝ → ℝ}
    (hg : ContinuousOn g (sideTriangle t₀ δ)) :
    EqOn (sideST g) (partialV (sideTriangle t₀ δ) (sideS g)) (sideTriangle t₀ δ) := by
  intro p hp
  by_cases hρ : p.1 = 0
  · have ep : p = (0,p.2) := Prod.ext hρ rfl
    rw [ep]
    simp [partialV, fderivWithin_sideS_center hg, sideST]
  · exact ((sideS_partials hg hp (lt_of_le_of_ne hp.1 (Ne.symm hρ))).2).symm

/-- Graph node LOC4-S: the radial recovery formulas
on the whole closed triangle. The radial quotient at zero is its continuous
extension, expressed by the first identity without division. -/
theorem loc4S_radialRecovery {t₀ δ : ℝ} (hδ : 0 < δ) {g : ℝ × ℝ → ℝ}
    (hg : ContDiffOn ℝ 1 g (sideTriangle t₀ δ)) :
    let D := sideTriangle t₀ δ
    let ψ := sideS g
    let h := fun p => g p + partialV D (partialV D ψ) p
    EqOn (partialU D ψ) (fun p => p.1 * avgI 1 h p) D ∧
      EqOn (partialU D (partialU D ψ)) (fun p => h p - avgI 1 h p) D := by
  let D := sideTriangle t₀ δ
  have hgt : ContinuousOn (partialV D g) D :=
    (contDiffOn_dirD (uniqueDiffOn_sideTriangle hδ) hg).continuousOn
  have he : EqOn (sideST (partialV D g)) (partialV D (partialV D (sideS g))) D := by
    intro p hp
    rw [loc4S_timeKernel hgt hp, partialV_congr (gtCtS0_timeCommutation hδ hg) hp]
  have ha := avgI_congr_on (rhoStar_deltaJ t₀ δ) 1
    (show EqOn (fun p => g p + sideST (partialV D g) p)
      (fun p => g p + partialV D (partialV D (sideS g)) p) D from
        fun p hp => congrArg (g p + ·) (he hp))
  constructor
  · intro p hp
    rw [gtCtS0_radialTrace hδ hg hp]
    exact congrArg (p.1 * ·) (ha hp)
  · intro p hp
    rw [gtCtS0_radialSecond_eq hδ hg hp]
    dsimp only [s0RadialSecond, s0RadialTrace]
    rw [he hp, ha hp]

/-- Graph node LOC4-S: a function with C^n coordinate
partials and a within-domain differential is C^(n+1). -/
theorem loc4S_contDiffOn_of_partials {D : Set (ℝ × ℝ)} (_hu : UniqueDiffOn ℝ D)
    {f : ℝ × ℝ → ℝ} (hf : DifferentiableOn ℝ f D) (n : ℕ)
    (hU : ContDiffOn ℝ n (partialU D f) D)
    (hV : ContDiffOn ℝ n (partialV D f) D) : ContDiffOn ℝ (n+1 : ℕ) f D := by
  let A : (ℝ × ℝ) → (ℝ × ℝ) →L[ℝ] ℝ := fun p =>
    partialU D f p • ContinuousLinearMap.fst ℝ ℝ ℝ +
      partialV D f p • ContinuousLinearMap.snd ℝ ℝ ℝ
  have hA : ContDiffOn ℝ n A D :=
    (hU.smul contDiffOn_const).add (hV.smul contDiffOn_const)
  have hd : ∀ p ∈ D, HasFDerivWithinAt f (A p) D p := by
    intro p hp
    apply (hf p hp).hasFDerivWithinAt.congr_fderiv
    apply ContinuousLinearMap.ext
    intro z
    rw [fderivWithin_apply_eq]
    simp only [A,add_apply,smul_apply,smul_eq_mul,
      ContinuousLinearMap.coe_fst',ContinuousLinearMap.coe_snd']
    ring
  have hcast : ((n+1 : ℕ) : WithTop ℕ∞) = (n : WithTop ℕ∞) + 1 := by norm_cast
  rw [hcast]
  apply (contDiffOn_succ_iff_hasFDerivWithinAt (n := (n : WithTop ℕ∞)) (by simp)).2
  intro p hp
  refine ⟨D, ?_, by simp, A, hd, hA⟩
  rw [insert_eq_of_mem hp]
  exact self_mem_nhdsWithin

/-- Graph node LOC4-S(a): the sideways operator
gains one full derivative at every finite order on the closed triangle. -/
theorem loc4S_regularity_succ {t₀ δ : ℝ} (hδ : 0 < δ) (n : ℕ)
    {g : ℝ × ℝ → ℝ} (hg : ContDiffOn ℝ (n+1 : ℕ) g (sideTriangle t₀ δ)) :
    ContDiffOn ℝ (n+2 : ℕ) (sideS g) (sideTriangle t₀ δ) := by
  induction n generalizing g with
  | zero => exact gtCtS0_C2 hδ hg
  | succ n ih =>
    let D := sideTriangle t₀ δ
    have hu := uniqueDiffOn_sideTriangle (t₀ := t₀) hδ
    have hg1 : ContDiffOn ℝ 1 g D := hg.of_le (by exact_mod_cast (show 1 ≤ n+1+1 by omega))
    have hψ2 := gtCtS0_C2 hδ hg1
    have hgt : ContDiffOn ℝ (n+1 : ℕ) (partialV D g) D := contDiffOn_dirD hu hg
    have hψt : ContDiffOn ℝ (n+2 : ℕ) (partialV D (sideS g)) D :=
      (ih hgt).congr (gtCtS0_timeCommutation hδ hg1)
    have hψtt : ContDiffOn ℝ (n+1 : ℕ) (partialV D (partialV D (sideS g))) D :=
      contDiffOn_dirD hu hψt
    have hh : ContDiffOn ℝ (n+1 : ℕ)
        (fun p => g p + partialV D (partialV D (sideS g)) p) D :=
      (hg.of_le (by exact_mod_cast Nat.le_succ (n+1))).add hψtt
    have hψrr : ContDiffOn ℝ (n+1 : ℕ) (partialU D (partialU D (sideS g))) D :=
      (hh.sub (contDiffOn_avgI (isCompact_sideTriangle t₀ δ) (convex_sideTriangle t₀ δ)
        (rhoStar_deltaJ t₀ δ) hu (n+1) 1 hh)).congr (loc4S_radialRecovery hδ hg1).2
    have hψrt : ContDiffOn ℝ (n+1 : ℕ) (partialV D (partialU D (sideS g))) D :=
      (show ContDiffOn ℝ (n+1 : ℕ) (partialU D (partialV D (sideS g))) D from
        contDiffOn_dirD hu hψt).congr
          (fun p hp => partialV_partialU_comm hu (subset_closure_interior_deltaJ t₀ hδ) hψ2 hp)
    have hψr : ContDiffOn ℝ (n+2 : ℕ) (partialU D (sideS g)) D :=
      loc4S_contDiffOn_of_partials hu
        ((gtCtS0_radialPartial_C1 hδ hg1).differentiableOn one_ne_zero) (n+1) hψrr hψrt
    exact loc4S_contDiffOn_of_partials hu (hψ2.differentiableOn two_ne_zero) (n+2) hψr hψt

/-- Graph node LOC4-S(a): C^m regularity
under precisely C^(m-1) source regularity, for every m at least two. -/
theorem loc4S_regularity {t₀ δ : ℝ} (hδ : 0 < δ) {m : ℕ} (hm : 2 ≤ m)
    {g : ℝ × ℝ → ℝ} (hg : ContDiffOn ℝ (m-1 : ℕ) g (sideTriangle t₀ δ)) :
    ContDiffOn ℝ m (sideS g) (sideTriangle t₀ δ) := by
  have he : m-2+1 = m-1 := by omega
  have hh := loc4S_regularity_succ hδ (m-2) (he ▸ hg)
  simpa only [Nat.sub_add_cancel hm] using hh


/-- Graph node LOC4-S: within-domain iterated directional
derivatives respect subtraction through the available regularity order. -/
theorem loc4S_iterSub {D : Set (ℝ × ℝ)} (hu : UniqueDiffOn ℝ D)
    (e : ℝ × ℝ) (n : ℕ) : ∀ {f g : ℝ × ℝ → ℝ},
    ContDiffOn ℝ n f D → ContDiffOn ℝ n g D →
    EqOn ((dirD D e)^[n] (fun p => f p-g p))
      (fun p => (dirD D e)^[n] f p-(dirD D e)^[n] g p) D := by
  induction n with
  | zero => intro f g hf hg p hp; rfl
  | succ n ih =>
    intro f g hf hg
    have he : EqOn (dirD D e (fun p => f p-g p))
        (fun p => dirD D e f p-dirD D e g p) D := by
      intro p hp
      simp only [dirD, fderivWithin_fun_sub (hu p hp)
        (hf.differentiableOn (by simp) p hp) (hg.differentiableOn (by simp) p hp),
        sub_apply]
    intro p hp
    rw [Function.iterate_succ_apply, iterate_dirD_congr n he hp,
      ih (contDiffOn_dirD hu hf) (contDiffOn_dirD hu hg) hp,
      Function.iterate_succ_apply, Function.iterate_succ_apply]

/-- Graph node LOC4-S: arbitrary pure blocks of frozen
coordinate derivatives commute on the closed triangle. -/
theorem loc4S_iterVU {D : Set (ℝ × ℝ)} (hu : UniqueDiffOn ℝ D)
    (hcl : D ⊆ closure (interior D)) (a b : ℕ) {f : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ (a+b : ℕ) f D) :
    EqOn ((partialV D)^[b] ((partialU D)^[a] f))
      ((partialU D)^[a] ((partialV D)^[b] f)) D := by
  induction a with
  | zero => intro p hp; rfl
  | succ a ih =>
    have hUf : ContDiffOn ℝ (b+1 : ℕ) ((partialU D)^[a] f) D :=
      contDiffOn_iterate_dirD (e := (1,0)) hu a (b+1)
        (by simpa only [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using hf)
    have hi := ih (hf.of_le (by exact_mod_cast (show a+b ≤ a+1+b by omega)))
    intro p hp
    rw [Function.iterate_succ_apply', iterV_partialU_comm hu hcl b hUf hp,
      Function.iterate_succ_apply']
    exact partialU_congr hi hp

/-- Graph node LOC4-S(b): recovery identity RR for
all admissible mixed derivatives; the two removed radial derivatives are
written as a+2, so the weight is exactly s^(a+1). -/
theorem loc4S_RR {t₀ δ : ℝ} (hδ : 0 < δ) {m : ℕ} (hm : 2 ≤ m)
    {g : ℝ × ℝ → ℝ} (hg : ContDiffOn ℝ (m-1 : ℕ) g (sideTriangle t₀ δ))
    (a b : ℕ) (hab : a+b+2 ≤ m) :
    let D := sideTriangle t₀ δ
    let h := fun p => g p + partialV D (partialV D (sideS g)) p
    EqOn ((partialU D)^[a+2] ((partialV D)^[b] (sideS g)))
      (fun p => (partialU D)^[a] ((partialV D)^[b] h) p -
        avgI (a+1) ((partialU D)^[a] ((partialV D)^[b] h)) p) D := by
  dsimp only
  let D := sideTriangle t₀ δ
  let h := fun p => g p + partialV D (partialV D (sideS g)) p
  have hu := uniqueDiffOn_sideTriangle (t₀ := t₀) hδ
  have hψ := loc4S_regularity hδ hm hg
  have hg1 : ContDiffOn ℝ 1 g D := hg.of_le (by exact_mod_cast (show 1 ≤ m-1 by omega))
  have hh : ContDiffOn ℝ (a+b : ℕ) h D := by
    have hψt : ContDiffOn ℝ (a+b+1 : ℕ) (partialV D (sideS g)) D :=
      contDiffOn_dirD hu (hψ.of_le (by exact_mod_cast hab))
    exact (hg.of_le (by exact_mod_cast (show a+b ≤ m-1 by omega))).add
      (contDiffOn_dirD hu hψt)
  have hhV : ContDiffOn ℝ a ((partialV D)^[b] h) D :=
    contDiffOn_iterate_dirD (e := (0,1)) hu b a hh
  have hI : ContDiffOn ℝ (a+b : ℕ) (avgI 1 h) D :=
    contDiffOn_avgI (isCompact_sideTriangle t₀ δ) (convex_sideTriangle t₀ δ)
      (rhoStar_deltaJ t₀ δ) hu (a+b) 1 hh
  have hIV : ContDiffOn ℝ a ((partialV D)^[b] (avgI 1 h)) D :=
    contDiffOn_iterate_dirD (e := (0,1)) hu b a hI
  have hvsub := loc4S_iterSub hu (0,1) b
    (hh.of_le (by exact_mod_cast (show b ≤ a+b by omega)))
    (hI.of_le (by exact_mod_cast (show b ≤ a+b by omega)))
  simp only [← partialV_eq_dirD] at hvsub
  have husub := loc4S_iterSub hu (1,0) a hhV hIV
  simp only [← partialU_eq_dirD] at husub
  have hvavg := iterV_avgI (isCompact_sideTriangle t₀ δ) (convex_sideTriangle t₀ δ)
    (rhoStar_deltaJ t₀ δ) hu 1 b a hh
  have huavg := iterU_avgI (isCompact_sideTriangle t₀ δ) (convex_sideTriangle t₀ δ)
    (rhoStar_deltaJ t₀ δ) hu a 0 1 (by simpa using hhV)
  have hcomm := loc4S_iterVU hu (subset_closure_interior_deltaJ t₀ hδ) 2 b
    (hψ.of_le (by exact_mod_cast (show 2+b ≤ m by omega)))
  have hr := (loc4S_radialRecovery hδ hg1).2
  have hVrec : EqOn ((partialV D)^[b] (partialU D (partialU D (sideS g))))
      ((partialV D)^[b] (fun p => h p-avgI 1 h p)) D :=
    iterate_dirD_congr (e := (0,1)) b hr
  intro p hp
  change (partialU D)^[a+2] ((partialV D)^[b] (sideS g)) p =
    (partialU D)^[a] ((partialV D)^[b] h) p - avgI (a+1) ((partialU D)^[a] ((partialV D)^[b] h)) p
  rw [Function.iterate_add_apply]
  have he : EqOn ((partialU D)^[2] ((partialV D)^[b] (sideS g)))
      ((partialV D)^[b] (fun p => h p-avgI 1 h p)) D :=
    fun p hp => (hcomm hp).symm.trans (hVrec hp)
  rw [iterU_congr a he hp]
  have hs1 : (partialU D)^[a] ((partialV D)^[b] (fun p => h p-avgI 1 h p)) p =
      (partialU D)^[a] ((partialV D)^[b] h) p -
        (partialU D)^[a] ((partialV D)^[b] (avgI 1 h)) p :=
    (iterU_congr a hvsub hp).trans (husub hp)
  rw [hs1]
  have hav : (partialU D)^[a] ((partialV D)^[b] (avgI 1 h)) p =
      avgI (1+a) ((partialU D)^[a] ((partialV D)^[b] h)) p :=
    (iterU_congr a hvavg hp).trans (huavg hp)
  rw [hav]
  simp only [Nat.add_comm]


open _root_.CriticalCollapse.Inv

/-- Graph node LOC4-S(c): an admissible canonical
mixed derivative is bounded by the exact-order source seminorm. -/
theorem loc4S_absMixed_le {D : Set (ℝ × ℝ)} (hD : IsCompact D)
    (hu : UniqueDiffOn ℝ D) (a b : ℕ) {f : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ (a+b : ℕ) f D) {p : ℝ × ℝ} (hp : p ∈ D) :
    |(partialU D)^[a] ((partialV D)^[b] f) p| ≤ fieldOrderNorm (a+b) D f := by
  obtain ⟨d,_hd,he⟩ := mixed_word hu a b hf
  rw [← he hp]
  exact abs_fieldPartial_le_orderNorm hD hu hf hp d

/-- Graph node LOC4-S(c): the C⁰ norm of an iterated
time source is bounded by the corresponding exact-order source seminorm. -/
theorem loc4S_timeSourceNorm {t₀ δ : ℝ} (hδ : 0 < δ) (k : ℕ)
    {g : ℝ × ℝ → ℝ} (hg : ContDiffOn ℝ k g (sideTriangle t₀ δ)) :
    sideC0Norm t₀ δ ((partialV (sideTriangle t₀ δ))^[k] g) ≤
      fieldOrderNorm k (sideTriangle t₀ δ) g := by
  apply Real.sSup_le
  · rintro z ⟨p,hp,rfl⟩
    simpa only [Nat.zero_add, Function.iterate_zero_apply] using loc4S_absMixed_le (isCompact_sideTriangle t₀ δ)
      (uniqueDiffOn_sideTriangle hδ) 0 k (by simpa only [Nat.zero_add] using hg) hp
  · exact fieldOrderNorm_nonneg _ _ _

/-- Graph node LOC4-S(c): the two base cases, with
no radial derivative or one radial derivative, obey the sharp 4/3 bound. -/
theorem loc4S_timeBase {t₀ δ : ℝ} (hδ : 0 < δ) {m : ℕ} (hm : 2 ≤ m)
    {g : ℝ × ℝ → ℝ} (hg : ContDiffOn ℝ (m-1 : ℕ) g (sideTriangle t₀ δ))
    {p : ℝ × ℝ} (hp : p ∈ sideTriangle t₀ δ) :
    |(partialV (sideTriangle t₀ δ))^[m] (sideS g) p| ≤
      (4/3)*p.1*fieldOrderNorm (m-1) (sideTriangle t₀ δ) g ∧
    |partialU (sideTriangle t₀ δ) ((partialV (sideTriangle t₀ δ))^[m-1] (sideS g)) p| ≤
      (4/3)*p.1*fieldOrderNorm (m-1) (sideTriangle t₀ δ) g := by
  let D := sideTriangle t₀ δ
  have hi : ContDiffOn ℝ 0 ((partialV D)^[m-1] g) D :=
    contDiffOn_iterate_dirD (e := (0,1)) (uniqueDiffOn_sideTriangle hδ) (m-1) 0 (by simpa only [Nat.zero_add] using hg)
  have he := loc4S_tCommute_iterate hδ (m-1) 0 (by simpa only [Nat.zero_add] using hg)
  have hb := (gtCtS3a_oneDerivative hi.continuousOn).2 p hp
  have hn := loc4S_timeSourceNorm hδ (m-1) hg
  have ht : (4/3)*p.1*sideC0Norm t₀ δ ((partialV D)^[m-1] g) ≤
      (4/3)*p.1*fieldOrderNorm (m-1) D g :=
    mul_le_mul_of_nonneg_left hn (mul_nonneg (by norm_num) hp.1)
  constructor
  · have hm' : m = (m-1)+1 := by omega
    rw [hm',Function.iterate_succ_apply']
    change |partialV D ((partialV D)^[m-1] (sideS g)) p| ≤ _
    rw [partialV_congr he hp]
    exact hb.1.trans ht
  · change |partialU D ((partialV D)^[m-1] (sideS g)) p| ≤ _
    rw [partialU_congr he hp]
    have hnorm : 0 ≤ sideC0Norm t₀ δ ((partialV D)^[m-1] g) :=
      (abs_nonneg _).trans (abs_le_sideC0Norm hi.continuousOn hp)
    exact hb.2.trans ((by nlinarith [mul_nonneg hp.1 hnorm] :
      (5/4)*p.1*sideC0Norm t₀ δ ((partialV D)^[m-1] g) ≤
        (4/3)*p.1*sideC0Norm t₀ δ ((partialV D)^[m-1] g)).trans ht)

/-- Graph node LOC4-S(c): the positive-weight radial
average is bounded by one half of a bound on the entire radial segment. -/
theorem loc4S_avgHalf {t₀ δ B : ℝ} (a : ℕ) (hB0 : 0 ≤ B)
    {f : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hp : p ∈ sideTriangle t₀ δ)
    (hB : ∀ q ∈ sideTriangle t₀ δ, q.1 ≤ p.1 → |f q| ≤ B) :
    |avgI (a+1) f p| ≤ B/2 := by
  have hi : IntervalIntegrable (fun s : ℝ => s*B) MeasureTheory.volume 0 1 :=
    (by fun_prop : Continuous (fun s : ℝ => s*B)).intervalIntegrable 0 1
  have hb := intervalIntegral.norm_integral_le_of_norm_le (f := fun s : ℝ => s^(a+1)*f (scaleRho s p))
    zero_le_one (Filter.Eventually.of_forall fun s hs => by
      have hs' : s ∈ Icc (0:ℝ) 1 := ⟨hs.1.le,hs.2⟩
      have hb' := hB (scaleRho s p) (rhoStar_deltaJ t₀ δ p hp s hs')
        (mul_le_of_le_one_left hp.1 hs'.2)
      rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (pow_nonneg hs'.1 _)]
      calc s^(a+1)*|f (scaleRho s p)| ≤ s^(a+1)*B :=
            mul_le_mul_of_nonneg_left hb' (pow_nonneg hs'.1 _)
        _ ≤ s*B := mul_le_mul_of_nonneg_right (by
          rw [pow_succ]
          exact mul_le_of_le_one_left hs'.1 (pow_le_one₀ hs'.1 hs'.2)) hB0) hi
  have he : (∫ s in (0:ℝ)..1, s*B) = B/2 := by
    rw [intervalIntegral.integral_mul_const,integral_id]
    ring
  simpa only [Real.norm_eq_abs,he,avgI] using hb

/-- Graph node LOC4-S(c): canonical mixed derivatives
respect addition under exactly the needed within-domain regularity. -/
theorem loc4S_mixedAdd {D : Set (ℝ × ℝ)} (hu : UniqueDiffOn ℝ D) (a b : ℕ)
    {f g : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ (a+b : ℕ) f D)
    (hg : ContDiffOn ℝ (a+b : ℕ) g D) :
    EqOn ((partialU D)^[a] ((partialV D)^[b] (fun p => f p+g p)))
      (fun p => (partialU D)^[a] ((partialV D)^[b] f) p+
        (partialU D)^[a] ((partialV D)^[b] g) p) D := by
  have he : EqOn ((partialV D)^[b] (fun p => f p+g p))
      (fun p => (partialV D)^[b] f p+(partialV D)^[b] g p) D :=
    iterate_dirD_add (e := (0,1)) hu b
      (hf.of_le (by exact_mod_cast (show b ≤ a+b by omega)))
      (hg.of_le (by exact_mod_cast (show b ≤ a+b by omega)))
  have hfV : ContDiffOn ℝ a ((partialV D)^[b] f) D :=
    contDiffOn_iterate_dirD (e := (0,1)) hu b a hf
  have hgV : ContDiffOn ℝ a ((partialV D)^[b] g) D :=
    contDiffOn_iterate_dirD (e := (0,1)) hu b a hg
  intro p hp
  exact (iterU_congr a he hp).trans (iterate_dirD_add (e := (1,0)) hu a hfV hgV hp)


/-- Graph node LOC4-S(c): the exact
mixed-partial estimate, with p=floor(a/2) and the source's factor (3/2)^p. -/
theorem loc4S_mixedBound {t₀ δ : ℝ} (hδ : 0 < δ) {m : ℕ} (hm : 2 ≤ m)
    {g : ℝ × ℝ → ℝ} (hg : ContDiffOn ℝ (m-1 : ℕ) g (sideTriangle t₀ δ))
    (a b : ℕ) (hab : a+b=m) {p : ℝ × ℝ} (hp : p ∈ sideTriangle t₀ δ) :
    |(partialU (sideTriangle t₀ δ))^[a] ((partialV (sideTriangle t₀ δ))^[b] (sideS g)) p| ≤
      (3/2:ℝ)^(a/2) * (((a/2 : ℕ):ℝ) * fieldOrderNorm (m-2) (sideTriangle t₀ δ) g +
        (4/3)*p.1*fieldOrderNorm (m-1) (sideTriangle t₀ δ) g) := by
  let D := sideTriangle t₀ δ
  have hu := uniqueDiffOn_sideTriangle (t₀ := t₀) hδ
  have hψ := loc4S_regularity hδ hm hg
  have hM0 := fieldOrderNorm_nonneg (m-2) D g
  have hM1 := fieldOrderNorm_nonneg (m-1) D g
  induction a using Nat.twoStepInduction generalizing b p with
  | zero =>
    have hb : b=m := by omega
    subst b
    simpa using (loc4S_timeBase hδ hm hg hp).1
  | one =>
    have hb : b=m-1 := by omega
    subst b
    simpa using (loc4S_timeBase hδ hm hg hp).2
  | more a ih _ih1 =>
    have hab0 : a+b=m-2 := by omega
    let h := fun q => g q+partialV D (partialV D (sideS g)) q
    let F := (partialU D)^[a] ((partialV D)^[b] h)
    let P := (3/2:ℝ)^(a/2)
    let K := fieldOrderNorm (m-2) D g + P *
      (((a/2 : ℕ):ℝ)*fieldOrderNorm (m-2) D g+(4/3)*p.1*fieldOrderNorm (m-1) D g)
    have hP : 1 ≤ P := one_le_pow₀ (by norm_num)
    have hp0 : 0 ≤ p.1 := hp.1
    have hK : 0 ≤ K := by dsimp only [K]; positivity
    have hgAB : ContDiffOn ℝ (a+b : ℕ) g D :=
      hg.of_le (by exact_mod_cast (show a+b ≤ m-1 by omega))
    have hψtt : ContDiffOn ℝ (a+b : ℕ) (partialV D (partialV D (sideS g))) D :=
      contDiffOn_dirD hu (contDiffOn_dirD hu
        (hψ.of_le (by exact_mod_cast (show a+b+1+1 ≤ m by omega))))
    have heF : EqOn F (fun q => (partialU D)^[a] ((partialV D)^[b] g) q +
        (partialU D)^[a] ((partialV D)^[b+2] (sideS g)) q) D := by
      simpa only [F,h,Function.iterate_add_apply,Function.iterate_succ_apply,
        Function.iterate_zero_apply] using loc4S_mixedAdd hu a b hgAB hψtt
    have hF : ∀ q ∈ D, q.1 ≤ p.1 → |F q| ≤ K := by
      intro q hq hqp
      have hgq : |(partialU D)^[a] ((partialV D)^[b] g) q| ≤ fieldOrderNorm (m-2) D g := by
        simpa only [hab0] using loc4S_absMixed_le (isCompact_sideTriangle t₀ δ) hu a b hgAB hq
      have hψq := ih (b+2) (by omega) hq
      change |(partialU D)^[a] ((partialV D)^[b+2] (sideS g)) q| ≤ _ at hψq
      rw [heF hq]
      calc _ ≤ |(partialU D)^[a] ((partialV D)^[b] g) q| +
          |(partialU D)^[a] ((partialV D)^[b+2] (sideS g)) q| := abs_add_le _ _
        _ ≤ fieldOrderNorm (m-2) D g + P *
            (((a/2 : ℕ):ℝ)*fieldOrderNorm (m-2) D g+(4/3)*q.1*fieldOrderNorm (m-1) D g) :=
          add_le_add hgq hψq
        _ ≤ K := by dsimp only [K]; gcongr
    have hbF := hF p hp le_rfl
    have hbI := loc4S_avgHalf a hK hp hF
    have hr := loc4S_RR hδ hm hg a b (by omega) hp
    change (partialU D)^[a+2] ((partialV D)^[b] (sideS g)) p = F p-avgI (a+1) F p at hr
    rw [hr]
    calc _ ≤ |F p|+|avgI (a+1) F p| := abs_sub _ _
      _ ≤ K+K/2 := add_le_add hbF hbI
      _ ≤ _ := by
        have hdiv : (a+2)/2=a/2+1 := by omega
        rw [hdiv,pow_succ,Nat.cast_add,Nat.cast_one]
        dsimp only [K,P] at *
        nlinarith [mul_nonneg (sub_nonneg.mpr hP) hM0]

/-- Graph node LOC4-S(d): every exact-order
coordinate word equals a canonical mixed partial on a domain with dense interior. -/
theorem loc4S_wordCanonical {D : Set (ℝ × ℝ)} (hu : UniqueDiffOn ℝ D)
    (hcl : D ⊆ closure (interior D)) (n : ℕ) {f : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ n f D) (d : Fin n → Fin 2) :
    ∃ a b : ℕ, a+b=n ∧ a=rhoCount d ∧
      EqOn (fun p => fieldPartial n D f p d) ((partialU D)^[a] ((partialV D)^[b] f)) D := by
  induction n generalizing f with
  | zero => exact ⟨0,0,rfl,by simp [rhoCount],fun p hp => by simp [fieldPartial]⟩
  | succ n ih =>
    by_cases hi : d (Fin.last n)=0
    · obtain ⟨a,b,hab,ha,he⟩ := ih (contDiffOn_dirD hu hf : ContDiffOn ℝ n (partialU D f) D) (Fin.init d)
      refine ⟨a+1,b,by omega,by simp [rhoCount_succ,hi,← ha],?_⟩
      have hfb : ContDiffOn ℝ (b+1 : ℕ) f D := hf.of_le (by exact_mod_cast (show b+1 ≤ n+1 by omega))
      have hc := iterV_partialU_comm hu hcl b hfb
      intro p hp
      dsimp only
      rw [fieldPartial_succ_right hu hf hp d]
      simp only [coordDir,hi,ite_true]
      change fieldPartial n D (partialU D f) p (Fin.init d) = _
      have he' := he hp
      dsimp only at he'
      rw [show fieldPartial n D (partialU D f) p (Fin.init d) =
        (partialU D)^[a] ((partialV D)^[b] (partialU D f)) p from he',
        iterU_congr a hc hp,Function.iterate_succ_apply]
    · have hi' : d (Fin.last n)=1 := by omega
      obtain ⟨a,b,hab,ha,he⟩ := ih (contDiffOn_dirD hu hf : ContDiffOn ℝ n (partialV D f) D) (Fin.init d)
      refine ⟨a,b+1,by omega,by simp [rhoCount_succ,hi,← ha],?_⟩
      intro p hp
      dsimp only
      rw [fieldPartial_succ_right hu hf hp d]
      simp only [coordDir,hi']
      change fieldPartial n D (partialV D f) p (Fin.init d) = _
      have he' := he hp
      dsimp only at he'
      rw [show fieldPartial n D (partialV D f) p (Fin.init d) =
        (partialU D)^[a] ((partialV D)^[b] (partialV D f)) p from he',Function.iterate_succ_apply]

/-- Graph node LOC4-S(d): the exact-order
top seminorm satisfies the source's stated bound, with floor(m/2). -/
theorem loc4S_topNorm {t₀ δ : ℝ} (hδ : 0 < δ) {m : ℕ} (hm : 2 ≤ m)
    {g : ℝ × ℝ → ℝ} (hg : ContDiffOn ℝ (m-1 : ℕ) g (sideTriangle t₀ δ)) :
    fieldOrderNorm m (sideTriangle t₀ δ) (sideS g) ≤
      (3/2:ℝ)^(m/2) * (((m/2 : ℕ):ℝ) * fieldOrderNorm (m-2) (sideTriangle t₀ δ) g +
        (2/3)*δ*fieldOrderNorm (m-1) (sideTriangle t₀ δ) g) := by
  have h0 := fieldOrderNorm_nonneg (m-2) (sideTriangle t₀ δ) g
  have h1 := fieldOrderNorm_nonneg (m-1) (sideTriangle t₀ δ) g
  apply Loc4D2.fieldOrderNorm_le_of_pointwise
  · positivity
  · intro d p hp
    obtain ⟨a,b,hab,_ha,he⟩ := loc4S_wordCanonical (uniqueDiffOn_sideTriangle hδ)
      (subset_closure_interior_deltaJ t₀ hδ) m (loc4S_regularity hδ hm hg) d
    have he' := he hp
    dsimp only at he'
    rw [he']
    refine (loc4S_mixedBound hδ hm hg a b hab hp).trans ?_
    have hp0 : 0 ≤ p.1 := hp.1
    have hap : a/2 ≤ m/2 := Nat.div_le_div_right (by omega : a ≤ m)
    have hpow : (3/2:ℝ)^(a/2) ≤ (3/2:ℝ)^(m/2) := pow_le_pow_right₀ (by norm_num) hap
    apply mul_le_mul hpow ?_ (by positivity) (by positivity)
    have hr : (4/3)*p.1 ≤ (2/3)*δ := by linarith [hp.2.1]
    exact add_le_add (mul_le_mul_of_nonneg_right (by exact_mod_cast hap) h0)
      (mul_le_mul_of_nonneg_right hr h1)


/-- Graph node LOC4-S(b): the continuous
radial quotient is exactly the h-average, including the centre. -/
theorem loc4S_quotientExtension {t₀ δ : ℝ} (hδ : 0 < δ) {g : ℝ × ℝ → ℝ}
    (hg : ContDiffOn ℝ 1 g (sideTriangle t₀ δ)) :
    EqOn (s0RadialTrace t₀ δ g)
      (avgI 1 (fun p => g p+partialV (sideTriangle t₀ δ)
        (partialV (sideTriangle t₀ δ) (sideS g)) p)) (sideTriangle t₀ δ) := by
  apply avgI_congr_on (rhoStar_deltaJ t₀ δ) 1
  intro p hp
  change g p+sideST (partialV (sideTriangle t₀ δ) g) p = _
  have hgt : ContinuousOn (partialV (sideTriangle t₀ δ) g) (sideTriangle t₀ δ) :=
    (contDiffOn_dirD (uniqueDiffOn_sideTriangle hδ) hg).continuousOn
  exact congrArg (g p + ·) ((loc4S_timeKernel hgt hp).trans
    (partialV_congr (gtCtS0_timeCommutation hδ hg) hp).symm)

/-- Graph node LOC4-S, all clauses: C^m regularity,
every time commutation, both radial identities including the continuous
centre quotient, RR, the sharp mixed bounds and the exact top seminorm bound.
All derivatives are the frozen within-triangle derivatives. -/
theorem loc4S {t₀ δ : ℝ} (hδ : 0 < δ) {m : ℕ} (hm : 2 ≤ m)
    {g : ℝ × ℝ → ℝ} (hg : ContDiffOn ℝ (m-1 : ℕ) g (sideTriangle t₀ δ)) :
    let D := sideTriangle t₀ δ
    let ψ := sideS g
    let h := fun p => g p+partialV D (partialV D ψ) p
    ContDiffOn ℝ m ψ D ∧
    (∀ b ≤ m-1, EqOn ((partialV D)^[b] ψ) (sideS ((partialV D)^[b] g)) D) ∧
    ContDiffOn ℝ (m-2 : ℕ) h D ∧
    EqOn (s0RadialTrace t₀ δ g) (avgI 1 h) D ∧
    (∀ p ∈ D, 0 < p.1 → partialU D ψ p/p.1=avgI 1 h p) ∧
    EqOn (partialU D (partialU D ψ)) (fun p => h p-avgI 1 h p) D ∧
    (∀ a b : ℕ, a+b=m → 2 ≤ a →
      EqOn ((partialU D)^[a] ((partialV D)^[b] ψ))
        (fun p => (partialU D)^[a-2] ((partialV D)^[b] h) p -
          avgI (a-1) ((partialU D)^[a-2] ((partialV D)^[b] h)) p) D) ∧
    (∀ a b : ℕ, a+b=m → ∀ p ∈ D,
      |(partialU D)^[a] ((partialV D)^[b] ψ) p| ≤
        (3/2:ℝ)^(a/2) * (((a/2 : ℕ):ℝ) * fieldOrderNorm (m-2) D g +
          (4/3)*p.1*fieldOrderNorm (m-1) D g)) ∧
    fieldOrderNorm m D ψ ≤ (3/2:ℝ)^(m/2) *
      (((m/2 : ℕ):ℝ)*fieldOrderNorm (m-2) D g+(2/3)*δ*fieldOrderNorm (m-1) D g) := by
  dsimp only
  let D := sideTriangle t₀ δ
  have hu := uniqueDiffOn_sideTriangle (t₀ := t₀) hδ
  have hψ := loc4S_regularity hδ hm hg
  have hg1 : ContDiffOn ℝ 1 g D := hg.of_le (by exact_mod_cast (show 1 ≤ m-1 by omega))
  have hψtt : ContDiffOn ℝ (m-2 : ℕ) (partialV D (partialV D (sideS g))) D :=
    contDiffOn_dirD hu (contDiffOn_dirD hu
      (hψ.of_le (by exact_mod_cast (show m-2+1+1 ≤ m by omega))))
  refine ⟨hψ,?_,(hg.of_le (by exact_mod_cast (show m-2 ≤ m-1 by omega))).add hψtt,
    loc4S_quotientExtension hδ hg1,?_,(loc4S_radialRecovery hδ hg1).2,?_,
    fun a b hab p hp => loc4S_mixedBound hδ hm hg a b hab hp,loc4S_topNorm hδ hm hg⟩
  · intro b hb
    exact loc4S_tCommute_iterate hδ b (m-1-b) (by simpa only [Nat.sub_add_cancel hb] using hg)
  · intro p hp hρ
    have he := (loc4S_radialRecovery hδ hg1).1 hp
    change partialU D (sideS g) p = p.1*avgI 1
      (fun p => g p+partialV D (partialV D (sideS g)) p) p at he
    change partialU D (sideS g) p/p.1 = _
    rw [he,mul_div_cancel_left₀ _ hρ.ne']
  · intro a b hab ha
    have he := loc4S_RR hδ hm hg (a-2) b (by omega)
    have he1 : a-2+2=a := by omega
    have he2 : a-2+1=a-1 := by omega
    simpa only [he1,he2] using he

end CriticalCollapse.SmallSet2
