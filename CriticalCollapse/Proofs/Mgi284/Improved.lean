module

public import CriticalCollapse.Proofs.Mgi284.WeightedFinite
public import CriticalCollapse.Proofs.Mgi284.WeightedExhaustion
public import CriticalCollapse.Proofs.Mgi284.WeightedPointwise
public import CriticalCollapse.Proofs.Mgi284.UniformClosing

@[expose] public section
namespace CriticalCollapse.Mgi284
open Set Filter Topology MeasureTheory Mgd230 Mg155 Cont180 Mgv242 Mgp282 Mgh1290

/-- Graph node `MG-H1-IMP`, development form:
with the original MG-H1 cone and its fixed A, and the source weighted initial
bound with fixed Ã, the improved pointwise and whole-cone weighted energy
estimates hold. Finiteness of the weighted bulk is proved by exhaustion. -/
theorem mgH1Imp_dev {k : ℕ} {Λ R : ℝ} {φd : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ} {a ρ₀ : ℝ}
    (hΛ : Λ < 0) (hd : IsDevelopment k Λ R φd D Ω r φ)
    (hf : ContDiffOn ℝ 3 φd (Icc 0 R))
    (hρ₀ : ρ₀ ∈ Ioc 0 R) (hm : Elem.dataMass Λ R φd ρ₀ < 1)
    (hDp : deltaP a ⊆ D) (hv : ∀ q ∈ deltaP a, 0 < partialV D r q) (ha2 : a ≤ 2 * ρ₀)
    {u₀ : ℝ} (hu : u₀ ∈ Ico 0 a)
    {δ : ℝ} (hδ : δ = 1 - Elem.dataMass Λ R φd ρ₀)
    (hS1 : r (u₀,a) ≤ δ ^ 3 / (2000 * (1 + |Λ|)))
    {A At : ℝ} (hA : 0 < A) (hAt : 0 < At)
    (hinit : sSup ((fun y => bondiX D r φ a (uB D r u₀,y) ^ 2) '' Icc 0 (r (u₀,a))) +
      (∫ y in (0 : ℝ)..r (u₀,a), partialV (bondiImage D r a) (bondiPsi D r φ a) (uB D r u₀,y) ^ 2) ≤ A ^ 2 / 1000)
    (hinitw : (∫ y in (0 : ℝ)..r (u₀,a), y ^ (-(1 / 100 : ℝ)) *
      partialV (bondiImage D r a) (bondiPsi D r φ a) (uB D r u₀,y) ^ 2) ≤ At ^ 2 / 1000)
    :
    let ρ : ℝ := 1 / 100
    let U := bondiImage D r a
    let ps := bondiPsi D r φ a
    let X := bondiX D r φ a
    let S := fun t => ∫ y in (0 : ℝ)..r (t,a), y ^ (-ρ) * partialV U ps (uB D r t,y) ^ 2
    let F := fun q : ℝ × ℝ => q.2 ^ (-ρ) * (partialV U ps q ^ 2 / q.2 + ps q ^ 2 / q.2 ^ 3)
    (∀ q ∈ bondiDomain D r u₀ a,
      |q.2 ^ (1 - ρ / 2) * X q| ≤ (A + At) / 30 ∧ (A + At) / 30 ≤ A + At) ∧
    IntegrableOn F (bondiDomain D r u₀ a) volume ∧
    sSup (S '' Ico u₀ a) + (∫ q in bondiDomain D r u₀ a, F q) ≤ (A ^ 2 + At ^ 2) / 50 ∧
    (A ^ 2 + At ^ 2) / 50 ≤ A ^ 2 + At ^ 2 := by
  dsimp only
  let ρ : ℝ := 1 / 100
  let U := bondiImage D r a
  let ps := bondiPsi D r φ a
  let X := bondiX D r φ a
  let S := fun t => ∫ y in (0 : ℝ)..r (t,a), y ^ (-ρ) * partialV U ps (uB D r t,y) ^ 2
  let F := fun q : ℝ × ℝ => q.2 ^ (-ρ) * (partialV U ps q ^ 2 / q.2 + ps q ^ 2 / q.2 ^ 3)
  let G := fun q : ℝ × ℝ => (3 / 2 * X q + q.2 * partialV U X q) ^ 2 + X q ^ 2
  let B := fun u => ∫ s in (uB D r u₀)..(uB D r u),
    ∫ y in (0 : ℝ)..generatorRadius hd hDp hv hu s (r (u₀,a)), F (s,y)
  let C := At ^ 2 / 1000 + (13 / 10000000 : ℝ) * A ^ 2
  have ha : 0 < a := hu.1.trans_lt hu.2
  have hm' := uB_strictMono hd hDp hΛ ha.le
  have hXc : ContinuousOn X U := fun q hq => (bondiX_differentiableWithinAt (φ := φ) hΛ hd ha hDp hv hq).continuousWithinAt
  have hXrc := bondiX_partialV_continuousOn (φ := φ) hΛ hd ha hDp hv
  have hGc : ContinuousOn G U :=
    (((continuousOn_const.mul hXc).add (continuousOn_snd.mul hXrc)).pow 2).add (hXc.pow 2)
  have hUnn : ∀ q ∈ U, 0 ≤ q.2 := by
    rintro _ ⟨p,hp,rfl⟩
    exact (hd.2.2.2.2.2.2.1 p (hDp hp)).1
  have hFG : ∀ q ∈ U, F q = q.2 ^ (-ρ) * G q := by
    intro q hq
    rcases eq_or_lt_of_le (hUnn q hq) with hz | hpos
    · dsimp only [F]
      rw [← hz,Real.zero_rpow (by norm_num [ρ] : -ρ ≠ 0)]
      simp only [zero_mul]
    · dsimp only [F,G]
      rw [psi_deriv_sq_div hΛ hd hDp hv hq hpos,
        bondiPsi_sq (D := D) (r := r) (φ := φ) (a := a) hpos.le]
      field_simp
      rfl
  have hFn : ∀ q, 0 ≤ q.2 → 0 ≤ F q := by
    intro q hq
    dsimp only [F]
    positivity
  have hSnn : ∀ t ∈ Ico u₀ a, 0 ≤ S t := by
    intro t ht
    have hr : 0 ≤ r (t,a) := (hd.2.2.2.2.2.2.1 _
      (slice_mem hDp ⟨hu.1.trans ht.1,ht.2⟩ ⟨ht.2.le,le_rfl⟩)).1
    exact intervalIntegral.integral_nonneg hr (fun y hy =>
      mul_nonneg (Real.rpow_nonneg hy.1 (-ρ)) (sq_nonneg _))
  have hBnn : ∀ t ∈ Ico u₀ a, 0 ≤ B t := by
    intro t ht
    have hs := hm'.monotoneOn ⟨hu.1,hu.2.le⟩ ⟨hu.1.trans ht.1,ht.2.le⟩ ht.1
    exact intervalIntegral.integral_nonneg hs (fun s hs => by
      obtain ⟨t',ht',rfl⟩ := uB_exists_time hd hΛ hDp hv hu ht.1 ht.2 hs
      rw [generatorRadius_outer' hΛ hd hDp hv hu ht.1 ht.2 ht']
      have hr : 0 ≤ r (t',a) := (hd.2.2.2.2.2.2.1 _
        (slice_mem hDp ⟨hu.1.trans ht'.1,ht'.2.trans_lt ht.2⟩ ⟨(ht'.2.trans_lt ht.2).le,le_rfl⟩)).1
      exact intervalIntegral.integral_nonneg hr (fun y hy => hFn _ hy.1))
  have hfinite : ∀ t ∈ Ico u₀ a, S t + B t / 10 ≤ C := fun t ht =>
    mgH1Imp_finite_energy hΛ hd hf hρ₀ hm hDp hv ha2 hu hδ hS1 hA hAt hinit hinitw ht.1 ht.2
  have hSbound : ∀ t ∈ Ico u₀ a, S t ≤ C := by
    intro t ht
    have h := hfinite t ht
    have hn := hBnn t ht
    linarith
  have hBbound : ∀ t ∈ Ico u₀ a, B t ≤ 10 * C := by
    intro t ht
    have h := hfinite t ht
    have hn := hSnn t ht
    linarith
  have hFdom : ∀ q ∈ bondiDomain D r u₀ a, 0 ≤ F q := by
    rintro _ ⟨p,hp,rfl⟩
    exact hFn _ (hd.2.2.2.2.2.2.1 p (hDp (mem_deltaP_iff.mpr
      ⟨hu.1.trans hp.1,hp.2.1,hp.2.2.1,hp.2.2.2⟩))).1
  obtain ⟨hFint,hFbound⟩ := mgH1Imp_bulk_of_truncations hΛ hd hρ₀ hm hDp hv ha2 hu
    (show ρ < 1 by norm_num [ρ]) hGc hFG hFdom hBbound
  have hsup : sSup (S '' Ico u₀ a) ≤ C := csSup_le
    ⟨S u₀,u₀,⟨le_rfl,hu.2⟩,rfl⟩ (by rintro _ ⟨t,ht,rfl⟩; exact hSbound t ht)
  have hpt : ∀ q ∈ bondiDomain D r u₀ a, |q.2 ^ (1 - ρ / 2) * X q| ≤ (A + At) / 30 := by
    rintro _ ⟨⟨t,v⟩,⟨ht0,htv,hva,hta⟩,rfl⟩
    have htI : t ∈ Ico 0 a := ⟨hu.1.trans ht0,hta⟩
    have hp : (t,v) ∈ deltaP a := mem_deltaP_iff.mpr ⟨htI.1,htv,hva,hta⟩
    let q := chartMap (uB D r) r (t,v)
    have hq : q ∈ U := ⟨(t,v),hp,rfl⟩
    have hrad : 0 ≤ q.2 := hUnn q hq
    rcases eq_or_lt_of_le hrad with hz | hpos
    · change |q.2 ^ (1 - ρ / 2) * X q| ≤ _
      rw [← hz,Real.zero_rpow (by norm_num [ρ] : 1 - ρ / 2 ≠ 0),zero_mul,abs_zero]
      positivity
    have hb : q.2 ∈ Ioc 0 (r (t,a)) := ⟨hpos,
      (radius_slice_strictMono hd hDp hv htI).monotoneOn ⟨htv,hva⟩ ⟨hta.le,le_rfl⟩ hva⟩
    have hpoint := (mgH1Imp_pointwise_slice hΛ hd ha hDp hv
      (show 0 ≤ ρ by norm_num [ρ]) (show ρ < 1 by norm_num [ρ]) htI hb).2
    have hsec : MapsTo (fun y : ℝ => (uB D r t,y)) (Icc 0 (r (t,a))) U := by
      intro y hy
      obtain ⟨v',_,hp',he⟩ := section_mem hΛ hd hDp hv hu ⟨ht0,hta⟩ hy
      exact ⟨(t,v'),hp',he⟩
    have hji : IntervalIntegrable (fun y => y ^ (-ρ) * partialV U ps (uB D r t,y) ^ 2) volume 0 (r (t,a)) :=
      ((mgH1Imp_weightedJet_continuousOn hΛ hd ha hDp hv (show ρ < 1 by norm_num [ρ])).comp
        (continuousOn_const.prodMk continuousOn_id) hsec).intervalIntegrable_of_Icc (hpos.le.trans hb.2)
    have hsub := intervalIntegral.integral_mono_interval (a := 0) (b := q.2) le_rfl hpos.le hb.2
      (ae_restrict_of_forall_mem measurableSet_Ioc (fun y hy =>
        mul_nonneg (Real.rpow_nonneg hy.1.le (-ρ)) (sq_nonneg (partialV U ps (uB D r t,y))))) hji
    have hsqrt := (mgH1Imp_closing (hSnn t ⟨ht0,hta⟩) (hBnn t ⟨ht0,hta⟩) hA.le hAt.le
      (hfinite t ⟨ht0,hta⟩)).2.2.1
    have heq : |q.2 ^ (1 - ρ / 2) * X q| = |ps q| * q.2 ^ (-(1 + ρ) / 2) := by
      dsimp only [ps,bondiPsi]
      rw [abs_mul,abs_mul,abs_of_pos (Real.rpow_pos_of_pos hpos (1 - ρ / 2)),
        abs_of_pos (Real.rpow_pos_of_pos hpos (3 / 2)),mul_right_comm,
        ← Real.rpow_add hpos]
      congr 2
      ring
    change |q.2 ^ (1 - ρ / 2) * X q| ≤ _
    rw [heq]
    exact hpoint.trans ((Real.sqrt_le_sqrt hsub).trans hsqrt)
  refine ⟨fun q hq => ⟨hpt q hq,by linarith⟩,hFint,?_,?_⟩
  · dsimp only [C] at hsup hFbound
    nlinarith only [hsup,hFbound,sq_nonneg A,sq_nonneg At]
  · nlinarith only [sq_nonneg A,sq_nonneg At]

end CriticalCollapse.Mgi284
