module

public import CriticalCollapse.Proofs.Mgh2292.EnergyIdentity
public import CriticalCollapse.Proofs.Ext.Hardy
public import CriticalCollapse.Proofs.Mgi284.Algebra

@[expose] public section
namespace CriticalCollapse.Mgapp295
open Set MeasureTheory Mg155 Cont180 Mgv242 Mgh2292 Mgi284

/-- Graph node `MG-H2#h2bc`, H2b on an actual
Bondi radial slice: ξ=w−γ̄X satisfies Hardy with constant one. The identity
∂r(rξ)=−r∂rw, all within-domain derivatives, and integrability follow from
the frozen development and landed full Bondi regularity. -/
theorem mgH2_hardy_slice {k : ℕ} {Λ R : ℝ} {φd : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ} {a t b : ℝ}
    (hΛ : Λ < 0) (hd : IsDevelopment k Λ R φd D Ω r φ)
    (ha : 0 < a) (hDp : deltaP a ⊆ D) (hv : ∀ q ∈ deltaP a, 0 < partialV D r q)
    (ht : t ∈ Ico 0 a) (hb : b ∈ Icc 0 (r (t,a))) :
    let U := bondiImage D r a
    let w := bondiW D r φ a
    let X := bondiX D r φ a
    let gb := bondiGamBar D r a
    let s := uB D r t
    IntervalIntegrable (fun y => (w (s,y) - gb (s,y) * X (s,y)) ^ 2 / y) volume 0 b ∧
    (∫ y in 0..b, (w (s,y) - gb (s,y) * X (s,y)) ^ 2 / y) ≤
      ∫ y in 0..b, y * partialV U w (s,y) ^ 2 := by
  dsimp only
  let U := bondiImage D r a
  let w := bondiW D r φ a
  let X := bondiX D r φ a
  let gb := bondiGamBar D r a
  let s := uB D r t
  let ξ := fun q => w q - gb q * X q
  have hsec : MapsTo (fun y : ℝ => (s,y)) (Icc 0 b) U := by
    intro y hy
    obtain ⟨v, _, hp, he⟩ := section_mem hΛ hd hDp hv ⟨le_rfl,ha⟩ ht ⟨hy.1,hy.2.trans hb.2⟩
    exact ⟨(t,v),hp,he⟩
  have hjet := fullBondi_w_X_C1 hΛ hd ha hDp hv
  have hgeo := fullBondi_gb_C2 hΛ hd ha hDp hv
  have hξd : DifferentiableOn ℝ ξ U :=
    (hjet.1.differentiableOn (by norm_num)).sub
      ((hgeo.differentiableOn (by norm_num)).mul (hjet.2.differentiableOn (by norm_num)))
  have hξc : ContinuousOn (fun y => ξ (s,y)) (Icc 0 b) :=
    hξd.continuousOn.comp (continuousOn_const.prodMk continuousOn_id) hsec
  have hU := bondiImage_uniqueDiffOn_full hΛ hd ha hDp hv
  have hdwc : ContinuousOn (fun y => partialV U w (s,y)) (Icc 0 b) :=
    (DoubleNull.contDiffOn_partialV (n := 0) (by simpa using hjet.1) hU).continuousOn.comp
      (continuousOn_const.prodMk continuousOn_id) hsec
  have hi : IntervalIntegrable (fun y => y * partialV U w (s,y) ^ 2) volume 0 b :=
    (continuousOn_id.mul (hdwc.pow 2)).intervalIntegrable_of_Icc hb.1
  have hprod : DifferentiableOn ℝ (fun q : ℝ × ℝ => q.2 * ξ q) U := differentiableOn_snd.mul hξd
  have hder : ∀ y ∈ Ioo 0 b, HasDerivAt (fun z => z * ξ (s,z)) (-(y * partialV U w (s,y))) y := by
    intro y hy
    have he := MassGap194.line_deriv (hprod (s,y) (hsec ⟨hy.1.le,hy.2.le⟩)) hsec
    have hid := (clause_Bxi hΛ hd ha hDp hv (s,y) (hsec ⟨hy.1.le,hy.2.le⟩)).1
    change partialV U (fun q => q.2 * ξ q) (s,y) = -y * partialV U w (s,y) at hid
    rw [hid] at he
    simpa only [neg_mul] using he.hasDerivAt (Icc_mem_nhds hy.1 hy.2)
  exact Ext.hardy_MGH2 hb.1 hξc (hdwc.mono Ioc_subset_Icc_self) hder hi

/-- Graph node `MG-H2#h2bc`: the H2b supremum
clause follows from the slice part of the H2a energy bound. The displayed
premise is that source slice bound; Hardy is derived in the actual model. -/
theorem mgH2_hardy_sup_of_slice_bound {k : ℕ} {Λ R E : ℝ} {φd : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ} {a u₀ : ℝ}
    (hΛ : Λ < 0) (hd : IsDevelopment k Λ R φd D Ω r φ)
    (ha : 0 < a) (hDp : deltaP a ⊆ D) (hv : ∀ p ∈ deltaP a, 0 < partialV D r p)
    (hu : u₀ ∈ Ico 0 a)
    (hE : ∀ t ∈ Ico u₀ a,
      (∫ y in (0 : ℝ)..r (t,a), y * partialV (bondiImage D r a) (bondiW D r φ a) (uB D r t,y) ^ 2) ≤ E ^ 2) :
    let H := fun t => ∫ y in (0 : ℝ)..r (t,a),
      (bondiW D r φ a (uB D r t,y) - bondiGamBar D r a (uB D r t,y) * bondiX D r φ a (uB D r t,y)) ^ 2 / y
    sSup (H '' Ico u₀ a) ≤ E ^ 2 := by
  dsimp only
  let H := fun t => ∫ y in (0 : ℝ)..r (t,a),
    (bondiW D r φ a (uB D r t,y) - bondiGamBar D r a (uB D r t,y) * bondiX D r φ a (uB D r t,y)) ^ 2 / y
  change sSup (H '' Ico u₀ a) ≤ E ^ 2
  apply csSup_le (show (H '' Ico u₀ a).Nonempty from ⟨H u₀,u₀,⟨le_rfl,hu.2⟩,rfl⟩)
  rintro _ ⟨t,ht,rfl⟩
  have ht0 : t ∈ Ico 0 a := ⟨hu.1.trans ht.1,ht.2⟩
  have hb : 0 ≤ r (t,a) := (hd.2.2.2.2.2.2.1 _ (hDp
    (mem_deltaP_iff.mpr ⟨ht0.1,ht.2.le,le_rfl,ht.2⟩))).1
  exact (mgH2_hardy_slice hΛ hd ha hDp hv ht0 ⟨hb,le_rfl⟩).2.trans (hE t ht)

end CriticalCollapse.Mgapp295
