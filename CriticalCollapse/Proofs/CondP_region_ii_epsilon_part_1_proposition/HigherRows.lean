module

public import CriticalCollapse.Proofs.CondP_region_ii_epsilon_part_1_proposition.SeamChart
public import CriticalCollapse.Proofs.CondP_region_ii_epsilon_part_1_proposition.CorrectedStatement
import CriticalCollapse.Proofs.CextO.Locality
import CriticalCollapse.Proofs.DoubleNull.Calculus

@[expose] public section

namespace CriticalCollapse.Cond

open Set Filter DoubleNull RrChainB FirstStripCorrected
open scoped Topology

set_option autoImplicit false

/-- A strict outgoing side can be used for all the partial readings on
its intersection with the strip. This allows mixed derivatives to be
transferred by successive applications of the first-order chain rule. -/
theorem firstStrip_frozenHigherReadings {a b : ℝ} {H H₀ : ℝ → ℝ}
    {T : Set (ℝ × ℝ)} {O : Set ℝ}
    (hab : a < b) (hH : ContDiffOn ℝ 1 H (Icc a b))
    (hT : UniqueDiffOn ℝ T) (hJ : MapsTo Prod.snd T (Icc a b))
    (hEq : EqOn H₀ H (Icc a b)) (hOpen : IsOpen O) (hSmooth : ContDiffOn ℝ 3 H₀ O)
    {f fHat : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 3 f (T ∩ Prod.snd ⁻¹' O)) :
    let F := fun q : ℝ × ℝ => (q.1, renormalizedV H b q.2)
    let S := T ∩ Prod.snd ⁻¹' O
    let SHat := F '' S
    EqOn (fHat ∘ F) f S →
    ∀ q ∈ S,
      let p := F q
      let du := partialU SHat
      let dv := partialV SHat
      dVh2 T H₀ f q = dv (dv fHat) p ∧
      dVh3 T H₀ f q = dv (dv (dv fHat)) p ∧
      dVh4 T H₀ f q = dv (dv (dv (dv fHat))) p ∧
      partialU T (dVh1 T H₀ f) q = du (dv fHat) p ∧
      partialU T (partialU T (dVh1 T H₀ f)) q = du (du (dv fHat)) p ∧
      partialU T (dVh2 T H₀ f) q = du (dv (dv fHat)) p := by
  intro F S SHat hData q hq p du dv
  have hOpen₂ := hOpen.preimage (continuous_snd : Continuous (Prod.snd : ℝ × ℝ → ℝ))
  have hS : UniqueDiffOn ℝ S := hT.inter hOpen₂
  have hSJ : MapsTo Prod.snd S (Icc a b) := fun _ hz => hJ hz.1
  have hNear : T =ᶠ[𝓝 q] S := by
    filter_upwards [hOpen₂.mem_nhds hq.2] with z hz
    exact propext ⟨fun h => ⟨h,hz⟩,fun h => h.1⟩
  have hU {g k : ℝ × ℝ → ℝ} (hg : g =ᶠ[𝓝[T] q] k) :
      partialU T g =ᶠ[𝓝[T] q] partialU S k :=
    CextO.partialU_germ_eventuallyEq hNear hg
  have hV {g k : ℝ × ℝ → ℝ} (hg : g =ᶠ[𝓝[T] q] k) :
      partialV T g =ᶠ[𝓝[T] q] partialV S k :=
    CextO.partialV_germ_eventuallyEq hNear hg
  obtain ⟨_, hRead⟩ := firstStrip_correctedChartPartials hab hH hS hSJ
  have hOne : EqOn ((dv fHat) ∘ F) (dVh1 S H₀ f) S := by
    intro z hz
    change dv fHat (F z) = _
    simpa only [dVh1, hEq (hSJ hz)] using (hRead hData z hz).2
  have hIter (j : ℕ) : EqOn (((dv^[j]) fHat) ∘ F) ((dVh1 S H₀)^[j] f) S :=
    fun z hz => firstStrip_correctedChartOutgoingIterates hab hH hS hSJ hEq hData j z hz
  have hTwo : EqOn ((dv (dv fHat)) ∘ F) (dVh2 S H₀ f) S := by
    intro z hz
    have he := (firstStrip_frozenOutgoingIterates hS hOpen hSmooth hf hz hz.2).1
    calc
      dv (dv fHat) (F z) = ((dVh1 S H₀)^[2]) f z := hIter 2 hz
      _ = dVh2 S H₀ f z := he.symm
  have hOneU : EqOn ((du (dv fHat)) ∘ F) (partialU S (dVh1 S H₀ f)) S :=
    fun z hz => (hRead hOne z hz).1
  have hV₁ := hV (Filter.EventuallyEq.rfl : f =ᶠ[𝓝[T] q] f)
  have hV₂ := hV hV₁
  have hEqOne : dVh1 T H₀ f =ᶠ[𝓝[T] q] dVh1 S H₀ f := by
    filter_upwards [hV₁] with z hz
    simp only [dVh1, hz]
  have hEqTwo : dVh2 T H₀ f =ᶠ[𝓝[T] q] dVh2 S H₀ f := by
    filter_upwards [hV₁,hV₂] with z hz hz'
    simp only [dVh2, hz, hz']
  have hV₃ := hV hV₂
  have hEqThree : dVh3 T H₀ f =ᶠ[𝓝[T] q] dVh3 S H₀ f := by
    filter_upwards [hV₁,hV₂,hV₃] with z h₁ h₂ h₃
    simp only [dVh3, h₁,h₂,h₃]
  have hEqFour : dVh4 T H₀ f =ᶠ[𝓝[T] q] dVh4 S H₀ f := by
    filter_upwards [hV hEqThree] with z hz
    simp only [dVh4, hz]
  obtain ⟨h2,h3,h4⟩ := firstStrip_frozenOutgoingIterates hS hOpen hSmooth hf hq hq.2
  exact ⟨(hEqTwo.self_of_nhdsWithin hq.1).trans (h2.trans (hIter 2 hq).symm),
    (hEqThree.self_of_nhdsWithin hq.1).trans (h3.trans (hIter 3 hq).symm),
    (hEqFour.self_of_nhdsWithin hq.1).trans (h4.trans (hIter 4 hq).symm),
    ((hU hEqOne).self_of_nhdsWithin hq.1).trans (hOneU hq).symm,
    ((hU (hU hEqOne)).self_of_nhdsWithin hq.1).trans ((hRead hOneU q hq).1).symm,
    ((hU hEqTwo).self_of_nhdsWithin hq.1).trans ((hRead hTwo q hq).1).symm⟩

/-- At a point strictly to either side, the corresponding open and closed
side have the same local derivatives. This applies at strip endpoints too. -/
theorem firstStrip_closedSideReadings {A : Set (ℝ × ℝ)} {σ : ℝ}
    {p : ℝ × ℝ} (hp : p ∈ A) (h : p.2 ≠ σ) (f : ℝ × ℝ → ℝ) :
    let O := if p.2 < σ then Iio σ else Ioi σ
    let K := if p.2 < σ then Iic σ else Ici σ
    ∀ j : ℕ, ((partialV (A ∩ Prod.snd ⁻¹' K))^[j]) f p =
      ((partialV (A ∩ Prod.snd ⁻¹' O))^[j]) f p := by
  intro O K
  let B := A ∩ Prod.snd ⁻¹' K
  have hO : Prod.snd ⁻¹' O ∈ 𝓝 p := by
    rcases lt_or_gt_of_ne h with hlt | hgt
    · simpa [O, hlt] using continuous_snd.continuousAt.preimage_mem_nhds (Iio_mem_nhds hlt)
    · simpa [O, not_lt_of_gt hgt] using
        continuous_snd.continuousAt.preimage_mem_nhds (Ioi_mem_nhds hgt)
  have hSub : O ⊆ K := by
    by_cases hlt : p.2 < σ
    · simp [O,K,hlt]
    · simp [O,K,hlt]
  have hNear : B =ᶠ[𝓝 p] A ∩ Prod.snd ⁻¹' O := by
    filter_upwards [hO] with z hz
    exact propext ⟨fun hz' => ⟨hz'.1,hz⟩,fun hz' => ⟨hz'.1,hSub hz⟩⟩
  have hIter (j : ℕ) : ((partialV B)^[j]) f =ᶠ[𝓝[B] p]
      ((partialV (A ∩ Prod.snd ⁻¹' O))^[j]) f := by
    induction j with
    | zero => exact Filter.EventuallyEq.rfl
    | succ j ih =>
      simpa only [Function.iterate_succ_apply'] using CextO.partialV_germ_eventuallyEq hNear ih
  have hpO : p.2 ∈ O := by
    rcases lt_or_gt_of_ne h with hlt | hgt
    · simp [O,hlt]
    · simpa [O,not_lt_of_gt hgt] using hgt
  intro j
  exact (hIter j).self_of_nhdsWithin ⟨hp,hSub hpO⟩

/-- The strict- and closed-side image sets in the corrected outgoing chart
are cut out by the corresponding comparisons with the corrected seam label. -/
theorem firstStrip_correctedSideImages {a b : ℝ} {H : ℝ → ℝ}
    {T : Set (ℝ × ℝ)} {σ : ℝ} (hab : a < b)
    (hH : ContDiffOn ℝ 1 H (Icc a b)) (hJ : MapsTo Prod.snd T (Icc a b))
    (hσ : σ ∈ Icc a b) :
    let χ := renormalizedV H b
    let F := fun q : ℝ × ℝ => (q.1, χ q.2)
    let A := F '' T
    F '' (T ∩ Prod.snd ⁻¹' Iio σ) = A ∩ Prod.snd ⁻¹' Iio (χ σ) ∧
    F '' (T ∩ Prod.snd ⁻¹' Ioi σ) = A ∩ Prod.snd ⁻¹' Ioi (χ σ) ∧
    F '' (T ∩ Prod.snd ⁻¹' Iic σ) = A ∩ Prod.snd ⁻¹' Iic (χ σ) ∧
    F '' (T ∩ Prod.snd ⁻¹' Ici σ) = A ∩ Prod.snd ⁻¹' Ici (χ σ) := by
  intro χ F A
  have hMono : StrictMonoOn χ (Icc a b) :=
    (rrF1ChDef_diffeomorphism hab 1 hH).strictMonoOn
  have hImage (O O' : Set ℝ) (h : ∀ q ∈ T, χ q.2 ∈ O' ↔ q.2 ∈ O) :
      F '' (T ∩ Prod.snd ⁻¹' O) = A ∩ Prod.snd ⁻¹' O' := by
    ext p
    constructor
    · rintro ⟨q, ⟨hq,hqO⟩, rfl⟩
      exact ⟨mem_image_of_mem F hq,(h q hq).2 hqO⟩
    · rintro ⟨⟨q,hq,rfl⟩, hqO⟩
      exact ⟨q,⟨hq,(h q hq).1 hqO⟩,rfl⟩
  exact ⟨hImage _ _ (fun q hq => hMono.lt_iff_lt (hJ hq) hσ),
    hImage _ _ (fun q hq => hMono.lt_iff_lt hσ (hJ hq)),
    hImage _ _ (fun q hq => hMono.le_iff_le (hJ hq) hσ),
    hImage _ _ (fun q hq => hMono.le_iff_le hσ (hJ hq))⟩

/-- Convert the higher corrected-chart estimates at an off-seam point.
The mixed readings use the open side, and each closed-side reading is
identified with the open-side derivative at this point. -/
theorem firstStrip_frozenHigherFromRows {z b σ a m : ℝ} {N C : ℝ}
    {T : Set (ℝ × ℝ)} {H H₀ : ℝ → ℝ} (hzb : z < b) (hb : b ≤ 0)
    (hH : ContDiffOn ℝ 1 H (Icc z b)) (hEq : EqOn H₀ H (Icc z b))
    (hSmall : ∀ x ∈ Icc z b, |H x| ≤ Real.log 2)
    (hT : UniqueDiffOn ℝ T) (hJ : MapsTo Prod.snd T (Icc z b))
    (hNeg : MapsTo Prod.snd T (Iio 0)) (hσ : σ ∈ Icc z b)
    (hSmooth : ∀ V < 0, V ≠ σ → ContDiffAt ℝ 3 H₀ V)
    (hm : 3 ≤ m) (hmN : m ≤ N) (hC : 0 ≤ C)
    {R Φ L : ℝ × ℝ → ℝ}
    (hR : ContDiffOn ℝ 3 R T) (hΦ : ContDiffOn ℝ 3 Φ T)
    (hL : ContDiffOn ℝ 3 L T) (hLpos : ∀ q ∈ T, 0 < L q)
    {q : ℝ × ℝ} (hq : q ∈ T) (hqσ : q.2 ≠ σ) (uc : ℝ) :
    let χ := renormalizedV H b
    let F := fun q : ℝ × ℝ => (q.1, χ q.2)
    let p := F q
    let openSide := F '' (T ∩ Prod.snd ⁻¹' (if q.2 < σ then Iio σ else Ioi σ))
    let closedSide := F '' (T ∩ Prod.snd ⁻¹' (if q.2 < σ then Iic σ else Ici σ))
    let w := fun p : ℝ × ℝ => (p.1, Function.invFunOn χ (Icc z b) p.2)
    let Rhat := R ∘ w
    let Φhat := Φ ∘ w
    let ellHat := fun p => Real.log (L (w p) * Real.exp (-H (w p).2))
    let ell := fun q => Real.log (L q) - H₀ q.2
    let v := partialV openSide
    let s := partialV closedSide
    let u := partialU openSide
    let X := |q.1|
    let Uc := |uc|
    let W := |p.2|
    |v (v Rhat) p| ≤ C * (X^(2*a+3) + X^(a+2)*W^(m-1)*Uc^(-(1/2):ℝ) + W^(2*m-2)) →
    |Real.sqrt (Rhat p) * v (v Φhat) p| ≤ C * (W^(m-2) + X^(2*a+5/2)) →
    |u (v (v Φhat)) p| ≤ C * (X^(-(3/2):ℝ)*W^(m-2) + X^(2*a+1)) →
    |u (v ellHat) p| ≤ C * (X^a + W^(m-1)*X^(-(3/2):ℝ)) →
    |s (s ellHat) p| ≤ C * (X^(2*a+2) + W^(m-2)*Uc^(-(1/2):ℝ)) →
    |u (u (v Rhat)) p| ≤ C * X^a →
    |u (v (v Rhat)) p| ≤ C * (X^(2*a+2) + W^(m-1)*Uc^(-(1/2):ℝ)*X^(a+1)) →
    |s (s (s Rhat)) p| ≤ C * (X^(3*a+4) + X^(a+2)*W^(m-2)*Uc^(-(1/2):ℝ) + W^(2*m-3)) →
    |Real.sqrt (Rhat p) * s (s (s Φhat)) p| ≤
      C * (X^(3*a+7/2) + W^(m-3) + W^(m-2)*Uc^(-(1/2):ℝ)*X^(a+3/2)) →
    |v (v (v ellHat)) p| ≤ C * (X^(3*a+3) + W^(m-2)*Uc^(-(1/2):ℝ) + W^(m-3)*X^(-(1/2):ℝ)) →
    |v (v (v (v Rhat))) p| ≤ C * (X^(4*a+5) + X^(a+2)*W^(m-2)*Uc^(-(1/2):ℝ) + W^(m-3)) →
    let V := |q.2|
    let B := C * (2 : ℝ)^(2*N)
    |dVh2 T H₀ R q| ≤ B * (X^(2*a+3) + X^(a+2)*V^(m-1)*Uc^(-(1/2):ℝ) + V^(2*m-2)) ∧
    |Real.sqrt (R q) * dVh2 T H₀ Φ q| ≤ B * (V^(m-2) + X^(2*a+5/2)) ∧
    |partialU T (dVh2 T H₀ Φ) q| ≤ B * (X^(-(3/2):ℝ)*V^(m-2) + X^(2*a+1)) ∧
    |partialU T (dVh1 T H₀ ell) q| ≤ B * (X^a + V^(m-1)*X^(-(3/2):ℝ)) ∧
    |dVh2 T H₀ ell q| ≤ B * (X^(2*a+2) + V^(m-2)*Uc^(-(1/2):ℝ)) ∧
    |partialU T (partialU T (dVh1 T H₀ R)) q| ≤ B * X^a ∧
    |partialU T (dVh2 T H₀ R) q| ≤ B * (X^(2*a+2) + V^(m-1)*Uc^(-(1/2):ℝ)*X^(a+1)) ∧
    |dVh3 T H₀ R q| ≤ B * (X^(3*a+4) + X^(a+2)*V^(m-2)*Uc^(-(1/2):ℝ) + V^(2*m-3)) ∧
    |Real.sqrt (R q) * dVh3 T H₀ Φ q| ≤
      B * (X^(3*a+7/2) + V^(m-3) + V^(m-2)*Uc^(-(1/2):ℝ)*X^(a+3/2)) ∧
    |dVh3 T H₀ ell q| ≤ B * (X^(3*a+3) + V^(m-2)*Uc^(-(1/2):ℝ) + V^(m-3)*X^(-(1/2):ℝ)) ∧
    |dVh4 T H₀ R q| ≤ B * (X^(4*a+5) + X^(a+2)*V^(m-2)*Uc^(-(1/2):ℝ) + V^(m-3)) := by
  intro χ F p openSide closedSide w Rhat Φhat ellHat ell v s u X Uc W
    hR₂ hΦ₂ hΦu₂ hEllu hEll₂ hRuu hRu₂ hR₃ hΦ₃ hEll₃ hR₄ V B
  let O := (if q.2 < σ then Iio σ else Ioi σ) ∩ Iio 0
  let S := T ∩ Prod.snd ⁻¹' O
  have hO : IsOpen O := by
    apply IsOpen.inter _ isOpen_Iio
    split_ifs
    · exact isOpen_Iio
    · exact isOpen_Ioi
  have hcut {V : ℝ} (hV : V ∈ O) : V ≠ σ := by
    rcases lt_or_gt_of_ne hqσ with h | h
    · exact (show V < σ by simpa only [ite_eq_left h, mem_Iio] using hV.1).ne
    · exact (show σ < V by simpa only [ite_eq_right (not_lt_of_gt h), mem_Ioi] using hV.1).ne'
  have hSmoothO : ContDiffOn ℝ 3 H₀ O :=
    fun _ hV => (hSmooth _ hV.2 (hcut hV)).contDiffWithinAt
  have hqS : q ∈ S := by
    refine ⟨hq,?_,hNeg hq⟩
    rcases lt_or_gt_of_ne hqσ with h | h
    · simpa only [ite_eq_left h, mem_Iio] using h
    · simpa only [ite_eq_right (not_lt_of_gt h), mem_Ioi] using h
  have hSide : F '' S = openSide := by
    congr 1
    ext y
    exact ⟨fun hy => ⟨hy.1,hy.2.1⟩, fun hy => ⟨hy.1,hy.2,hNeg hy.1⟩⟩
  have hSub : S ⊆ T := inter_subset_left
  have hBack : ∀ y ∈ T, w (F y) = y := (firstStrip_correctedChartPartials hzb hH hT hJ).1
  have hLog : ContDiffOn ℝ 3 ell S := by
    have hHS : MapsTo Prod.snd S O := fun _ hy => hy.2
    exact ((hL.log (fun y hy => (hLpos y hy).ne')).mono hSub).sub
      (hSmoothO.comp contDiff_snd.contDiffOn hHS)
  have hRread := firstStrip_frozenHigherReadings hzb hH hT hJ hEq hO hSmoothO (hR.mono hSub)
    (fHat := Rhat) (fun y hy => congrArg R (hBack y hy.1)) q hqS
  have hΦread := firstStrip_frozenHigherReadings hzb hH hT hJ hEq hO hSmoothO (hΦ.mono hSub)
    (fHat := Φhat) (fun y hy => congrArg Φ (hBack y hy.1)) q hqS
  have hEllread := firstStrip_frozenHigherReadings hzb hH hT hJ hEq hO hSmoothO hLog
    (fHat := ellHat) (by
      intro y hy
      change Real.log (L (w (F y)) * Real.exp (-H (w (F y)).2)) = _
      rw [hBack y hy.1, Real.log_mul (hLpos y hy.1).ne' (Real.exp_ne_zero _), Real.log_exp,
        ← hEq (hJ hy.1)]
      rfl) q hqS
  dsimp only at hRread hΦread hEllread
  change _ = partialV (F '' S) _ p ∧ _ at hRread hΦread hEllread
  rw [hSide] at hRread hΦread hEllread
  have hMono : StrictMonoOn χ (Icc z b) := (rrF1ChDef_diffeomorphism hzb 1 hH).strictMonoOn
  have hpσ : p.2 ≠ χ σ := fun h => hqσ (hMono.injOn (hJ hq) hσ h)
  have hlt : p.2 < χ σ ↔ q.2 < σ := hMono.lt_iff_lt (hJ hq) hσ
  obtain ⟨hleft,hright,hleft',hright'⟩ := firstStrip_correctedSideImages hzb hH hJ hσ
  change F '' (T ∩ Prod.snd ⁻¹' Iio σ) = (F '' T) ∩ Prod.snd ⁻¹' Iio (χ σ) at hleft
  change F '' (T ∩ Prod.snd ⁻¹' Ioi σ) = (F '' T) ∩ Prod.snd ⁻¹' Ioi (χ σ) at hright
  change F '' (T ∩ Prod.snd ⁻¹' Iic σ) = (F '' T) ∩ Prod.snd ⁻¹' Iic (χ σ) at hleft'
  change F '' (T ∩ Prod.snd ⁻¹' Ici σ) = (F '' T) ∩ Prod.snd ⁻¹' Ici (χ σ) at hright'
  have hSides (f : ℝ × ℝ → ℝ) (j : ℕ) : (s^[j]) f p = (v^[j]) f p := by
    have ht := firstStrip_closedSideReadings (mem_image_of_mem F hq) hpσ f j
    change ((partialV ((F '' T) ∩ Prod.snd ⁻¹' (if p.2 < χ σ then Iic (χ σ) else Ici (χ σ))))^[j]) f p =
      ((partialV ((F '' T) ∩ Prod.snd ⁻¹' (if p.2 < χ σ then Iio (χ σ) else Ioi (χ σ))))^[j]) f p at ht
    by_cases h : q.2 < σ
    · have h' := hlt.mpr h
      simp only [s, v, closedSide, openSide, ite_eq_left h, hleft, hleft']
      simpa only [ite_eq_left h'] using ht
    · have h' := mt hlt.mp h
      simp only [s, v, closedSide, openSide, ite_eq_right h, hright, hright']
      simpa only [ite_eq_right h'] using ht
  obtain ⟨er₂,er₃,er₄,_,eruu,eru₂⟩ := hRread
  obtain ⟨eφ₂,eφ₃,_,_,_,eφu₂⟩ := hΦread
  obtain ⟨eℓ₂,eℓ₃,_,eℓu,_,_⟩ := hEllread
  have hRadius : Rhat p = R q := congrArg R (hBack q hq)
  have hClosed₂ : s (s ellHat) p = v (v ellHat) p := hSides ellHat 2
  have hClosed₃ (f : ℝ × ℝ → ℝ) : s (s (s f)) p = v (v (v f)) p := hSides f 3
  rw [hClosed₂] at hEll₂
  rw [hClosed₃] at hR₃ hΦ₃
  rw [hRadius] at hΦ₂ hΦ₃
  let K : ℝ := (2 : ℝ)^(2*N)
  have hK : 1 ≤ K := Real.one_le_rpow (by norm_num) (by linarith)
  have hPow (j : ℝ) (hj : 0 ≤ j) (hjN : j ≤ 2*N) : W^j ≤ K*V^j :=
    firstStrip_correctedChartWeight hb (hJ hq) hH.continuousOn hSmall hj hjN
  have e0 (x : ℝ) (hx : 0 ≤ x) : x ≤ K*x := le_mul_of_one_le_left hx hK
  have e1 := hPow (m-1) (by linarith) (by linarith)
  have e2 := hPow (m-2) (by linarith) (by linarith)
  have e3 := hPow (m-3) (by linarith) (by linarith)
  have e4 := hPow (2*m-2) (by linarith) (by linarith)
  have e5 := hPow (2*m-3) (by linarith) (by linarith)
  have scale {l A A' : ℝ} (h : l ≤ C*A) (h' : A ≤ K*A') : l ≤ B*A' := by
    change l ≤ (C*K)*A'
    rw [mul_assoc]
    exact h.trans (mul_le_mul_of_nonneg_left h' hC)
  change dVh2 T H₀ R q = v (v Rhat) p at er₂
  change dVh3 T H₀ R q = v (v (v Rhat)) p at er₃
  change dVh4 T H₀ R q = v (v (v (v Rhat))) p at er₄
  change partialU T (partialU T (dVh1 T H₀ R)) q = u (u (v Rhat)) p at eruu
  change partialU T (dVh2 T H₀ R) q = u (v (v Rhat)) p at eru₂
  change dVh2 T H₀ Φ q = v (v Φhat) p at eφ₂
  change dVh3 T H₀ Φ q = v (v (v Φhat)) p at eφ₃
  change partialU T (dVh2 T H₀ Φ) q = u (v (v Φhat)) p at eφu₂
  change dVh2 T H₀ ell q = v (v ellHat) p at eℓ₂
  change dVh3 T H₀ ell q = v (v (v ellHat)) p at eℓ₃
  change partialU T (dVh1 T H₀ ell) q = u (v ellHat) p at eℓu
  rw [er₂,eφ₂,eφu₂,eℓu,eℓ₂,eruu,eru₂,er₃,eφ₃,eℓ₃,er₄]
  have mulL {x y t : ℝ} (h : x ≤ K*y) (ht : 0 ≤ t) : t*x ≤ K*(t*y) := by
    calc
      t*x ≤ t*(K*y) := mul_le_mul_of_nonneg_left h ht
      _ = K*(t*y) := by ring
  have mulR {x y t : ℝ} (h : x ≤ K*y) (ht : 0 ≤ t) : x*t ≤ K*(y*t) := by
    simpa only [mul_comm t] using mulL h ht
  refine ⟨scale hR₂ ?_, scale hΦ₂ ?_, scale hΦu₂ ?_,
    scale hEllu ?_, scale hEll₂ ?_, scale hRuu ?_,
    scale hRu₂ ?_, scale hR₃ ?_, scale hΦ₃ ?_,
    scale hEll₃ ?_, scale hR₄ ?_⟩
  all_goals
    simp (config := { failIfUnchanged := false }) only [mul_add]
    repeat' apply add_le_add
    all_goals first
    | assumption
    | exact e0 _ (by positivity)
    | exact mulL e2 (by positivity)
    | exact mulR e1 (by positivity)
    | exact mulR e2 (by positivity)
    | exact mulR e3 (by positivity)
    | exact mulR (mulL e1 (by positivity)) (by positivity)
    | exact mulR (mulL e2 (by positivity)) (by positivity)
    | exact mulR (mulR e1 (by positivity)) (by positivity)
    | exact mulR (mulR e2 (by positivity)) (by positivity)


/-- The off-seam renormalized derivative block of the refrozen Proposition 6.4. -/
def FirstStripFrozenHigherBounds (c Λ uIn ε C : ℝ) (S1V : Set (ℝ × ℝ))
    (r Ω2Veε rVeε φVeε : ℝ × ℝ → ℝ) : Prop :=
  let cε := (1 - ε) * c
  let nε : ℝ := 1 / (2 * (1 - cε ^ 2))
  let Hhat := hHatFn c Λ uIn ε r
  let uCVε := fun W => uCurve cε Λ (-|W| ^ (2 * nε))
  let lΩVh := fun q => Real.log (Ω2Veε q) - Hhat q.2
  ∀ p ∈ S1V, p.2 ≠ coordVEpsMap c ε (uEpsVal ε) →
    |dVh1 S1V Hhat lΩVh p| + |dVh1 S1V Hhat lΩVh (uCVε p.2, p.2)| ≤
      C * (|p.1| ^ (cε ^ 2 + 1) + |p.2| ^ (nε - 1) * |uCVε p.2| ^ (-(1 / 2) : ℝ)) ∧
    |dVh2 S1V Hhat rVeε p| ≤ C * (|p.1| ^ (2 * cε ^ 2 + 3) +
      |p.1| ^ (cε ^ 2 + 2) * |p.2| ^ (nε - 1) * |uCVε p.2| ^ (-(1 / 2) : ℝ) +
      |p.2| ^ (2 * nε - 2)) ∧
    |Real.sqrt (rVeε p) * dVh2 S1V Hhat φVeε p| ≤
      C * (|p.2| ^ (nε - 2) + |p.1| ^ (2 * cε ^ 2 + (5 / 2 : ℝ))) ∧
    |partialU S1V (dVh2 S1V Hhat φVeε) p| ≤
      C * (|p.1| ^ (-(3 / 2) : ℝ) * |p.2| ^ (nε - 2) + |p.1| ^ (2 * cε ^ 2 + 1)) ∧
    |partialU S1V (dVh1 S1V Hhat lΩVh) p| ≤
      C * (|p.1| ^ (cε ^ 2) + |p.2| ^ (nε - 1) * |p.1| ^ (-(3 / 2) : ℝ)) ∧
    |dVh2 S1V Hhat lΩVh p| ≤
      C * (|p.1| ^ (2 * cε ^ 2 + 2) + |p.2| ^ (nε - 2) * |uCVε p.2| ^ (-(1 / 2) : ℝ)) ∧
    |partialU S1V (partialU S1V (dVh1 S1V Hhat rVeε)) p| ≤ C * |p.1| ^ (cε ^ 2) ∧
    |partialU S1V (dVh2 S1V Hhat rVeε) p| ≤ C * (|p.1| ^ (2 * cε ^ 2 + 2) +
      |p.2| ^ (nε - 1) * |uCVε p.2| ^ (-(1 / 2) : ℝ) * |p.1| ^ (cε ^ 2 + 1)) ∧
    |dVh3 S1V Hhat rVeε p| ≤ C * (|p.1| ^ (3 * cε ^ 2 + 4) +
      |p.1| ^ (cε ^ 2 + 2) * |p.2| ^ (nε - 2) * |uCVε p.2| ^ (-(1 / 2) : ℝ) +
      |p.2| ^ (2 * nε - 3)) ∧
    |Real.sqrt (rVeε p) * dVh3 S1V Hhat φVeε p| ≤
      C * (|p.1| ^ (3 * cε ^ 2 + (7 / 2 : ℝ)) + |p.2| ^ (nε - 3) +
      |p.2| ^ (nε - 2) * |uCVε p.2| ^ (-(1 / 2) : ℝ) *
        |p.1| ^ (cε ^ 2 + (3 / 2 : ℝ))) ∧
    |dVh3 S1V Hhat lΩVh p| ≤ C * (|p.1| ^ (3 * cε ^ 2 + 3) +
      |p.2| ^ (nε - 2) * |uCVε p.2| ^ (-(1 / 2) : ℝ) +
      |p.2| ^ (nε - 3) * |p.1| ^ (-(1 / 2) : ℝ)) ∧
    |dVh4 S1V Hhat rVeε p| ≤ C * (|p.1| ^ (4 * cε ^ 2 + 5) +
      |p.1| ^ (cε ^ 2 + 2) * |p.2| ^ (nε - 2) * |uCVε p.2| ^ (-(1 / 2) : ℝ) +
      |p.2| ^ (nε - 3))

end CriticalCollapse.Cond
