module

public import CriticalCollapse.Proofs.Mgi284.WeightedBoundary
public import CriticalCollapse.Proofs.Mgi284.WeightedMeasure

@[expose] public section
namespace CriticalCollapse.Mgi284
open Set MeasureTheory Mgd230 Mg155 Cont180 Mgv242 Mgp282 Mgh1290

/-- Graph node `MG-H1-IMP#weighted-energy`:
the quartic boundary error integrated along the full outer generator is bounded
by (2|Λ|r*²/δ²) times the weighted radial derivative bulk. -/
theorem mgH1Imp_quarticBoundary_integrated {k : ℕ} {Λ R ρ : ℝ} {φd : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ} {a ρ₀ : ℝ}
    (hΛ : Λ < 0) (hd : IsDevelopment k Λ R φd D Ω r φ)
    (hρ₀ : ρ₀ ∈ Ioc 0 R) (hm : Elem.dataMass Λ R φd ρ₀ < 1)
    (hDp : deltaP a ⊆ D) (hv : ∀ q ∈ deltaP a, 0 < partialV D r q) (ha2 : a ≤ 2 * ρ₀)
    (hρ : 0 ≤ ρ) (hρ1 : ρ < 1) {u₀ u₁ : ℝ} (hu : u₀ ∈ Ico 0 a) (h01 : u₀ ≤ u₁) (h1a : u₁ < a) :
    let U := bondiImage D r a
    let ps := bondiPsi D r φ a
    let δ := 1 - Elem.dataMass Λ R φd ρ₀
    let R₁ := fun s => generatorRadius hd hDp hv hu s (r (u₀,a))
    (∫ s in (uB D r u₀)..(uB D r u₁), R₁ s ^ (-ρ) *
      (|Λ| * bondiGam D Ω r a (s,R₁ s) * ps (s,R₁ s) ^ 4 / (4 * R₁ s))) ≤
      (2 * |Λ| * r (u₀,a) ^ 2 / δ ^ 2) *
        (∫ s in (uB D r u₀)..(uB D r u₁), ∫ y in (0 : ℝ)..R₁ s,
          y ^ (-ρ) * (partialV U ps (s,y) ^ 2 / y)) := by
  dsimp only
  let U := bondiImage D r a
  let X := bondiX D r φ a
  let ps := bondiPsi D r φ a
  let δ := 1 - Elem.dataMass Λ R φd ρ₀
  let rs := r (u₀,a)
  let C := 2 * |Λ| * rs ^ 2 / δ ^ 2
  let F := fun q : ℝ × ℝ => q.2 ^ (-ρ) * (|Λ| * bondiGam D Ω r a q * ps q ^ 4 / (4 * q.2))
  let P := fun q : ℝ × ℝ => q.2 ^ (-ρ) * (partialV U ps q ^ 2 / q.2)
  let G := fun q : ℝ × ℝ => (3 / 2 * X q + q.2 * partialV U X q) ^ 2
  have ha : 0 < a := hu.1.trans_lt hu.2
  have hδ : 0 < δ := (mgReg_regularRegion hΛ hd hρ₀ hm).1
  have hrs : 0 < rs := by
    have hz : r (u₀,u₀) = 0 := (hd.2.2.2.2.2.2.1 _ (hDp
      (mem_deltaP_iff.mpr ⟨hu.1,le_rfl,hu.2.le,hu.2⟩))).2.mpr rfl
    have hh := slice_radius_lt hd hΛ hDp hv hu (show u₀ ∈ Ico u₀ a from ⟨le_rfl,hu.2⟩)
    rwa [hz] at hh
  have hspec := generatorV_spec hd hDp hv hu (show rs ∈ Icc 0 (r (u₀,a)) from ⟨hrs.le,le_rfl⟩)
  have hgend : generatorV hd hDp hv hu rs ⟨hrs.le,le_rfl⟩ = a :=
    (radius_slice_strictMono hd hDp hv hu).injOn hspec.1 ⟨hu.2.le,le_rfl⟩ hspec.2
  have h1v : u₁ ≤ generatorV hd hDp hv hu rs ⟨hrs.le,le_rfl⟩ := by rw [hgend]; exact h1a.le

  let s0 := uB D r u₀
  let s1 := uB D r u₁
  let R₁ := fun s => generatorRadius hd hDp hv hu s rs
  have hm' := uB_strictMono hd hDp hΛ ha.le
  have hs01 : s0 ≤ s1 := hm'.monotoneOn ⟨hu.1,hu.2.le⟩ ⟨hu.1.trans h01,h1a.le⟩ h01
  have hXc : ContinuousOn X U := fun q hq =>
    (bondiX_differentiableWithinAt (φ := φ) hΛ hd ha hDp hv hq).continuousWithinAt
  have hXrc := bondiX_partialV_continuousOn (φ := φ) hΛ hd ha hDp hv
  have hGc : ContinuousOn G U :=
    ((continuousOn_const.mul hXc).add (continuousOn_snd.mul hXrc)).pow 2
  have hPG : ∀ q ∈ U, 0 < q.2 → P q = q.2 ^ (-ρ) * G q := by
    intro q hq hq0
    dsimp only [P,G]
    rw [psi_deriv_sq_div (φ := φ) hΛ hd hDp hv hq hq0]
  have hPi := weighted_slice_integral_intervalIntegrable hΛ hρ₀ hm hd hDp hv ha2 hu
    (show rs ∈ Ioc 0 (r (u₀,a)) from ⟨hrs,le_rfl⟩) h01 h1a h1v hρ1 hGc hPG
  obtain ⟨hval,hRc⟩ := generatorRadius_slice_facts hΛ hρ₀ hm hd hDp hv ha2 hu
    (show rs ∈ Ioc 0 (r (u₀,a)) from ⟨hrs,le_rfl⟩) h01 h1a h1v
  have hmap : MapsTo (fun s => (s,R₁ s)) (Icc s0 s1) U := by
    intro s hs
    obtain ⟨t,ht,rfl⟩ := uB_exists_time hd hΛ hDp hv hu h01 h1a hs
    have hb : R₁ (uB D r t) ∈ Icc 0 (r (t,a)) := ⟨(hval t ht).2.1,(hval t ht).2.2.2⟩
    obtain ⟨v,_,hp,he⟩ := section_mem hΛ hd hDp hv hu ⟨ht.1,ht.2.trans_lt h1a⟩ hb
    exact ⟨(t,v),hp,he⟩
  have hFc := mgH1Imp_quarticBoundary_continuousOn hΛ hd ha hDp hv hρ1
  have hBi : IntervalIntegrable (fun s => F (s,R₁ s)) volume s0 s1 :=
    (hFc.comp (continuousOn_id.prodMk hRc) hmap).intervalIntegrable_of_Icc hs01
  have hh := intervalIntegral.integral_mono_on hs01 hBi (hPi.const_mul C) (fun s hs => ?_)
  swap
  · obtain ⟨t,ht,rfl⟩ := uB_exists_time hd hΛ hDp hv hu h01 h1a hs
    have hbound := mgH1Imp_quarticBoundary_slice hΛ hρ₀ hm hd hDp hv ha2 hρ hρ1 hu ⟨ht.1,ht.2.trans_lt h1a⟩
    change F (uB D r t,R₁ (uB D r t)) ≤ C * (∫ y in 0..R₁ (uB D r t), P (uB D r t,y))
    dsimp only [R₁]
    rw [generatorRadius_outer' hΛ hd hDp hv hu h01 h1a ht]
    exact hbound
  rw [intervalIntegral.integral_const_mul] at hh
  exact hh

end CriticalCollapse.Mgi284
