module

public import CriticalCollapse.Proofs.Mgi284.WeightedQuarticModel
public import CriticalCollapse.Proofs.Mgi284.WeightedBoundaryTime
public import CriticalCollapse.Proofs.Mgi284.WeightedQuarticTime

@[expose] public section
namespace CriticalCollapse.Mgi284
open Set Filter Topology MeasureTheory Mgd230 Mg155 Cont180 Mgv242 Mgp282 Mgh1290

/-- Graph node `MG-H1-IMP#weighted-energy`:
weighted quartic integration by parts integrated in Bondi time on a full-cone
truncation. The boundary and bulk are the source quartic errors. -/
theorem mgH1Imp_quartic_ibp_integrated {k : ℕ} {Λ R ρ : ℝ} {φd : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ} {a ρ₀ : ℝ}
    (hΛ : Λ < 0) (hd : IsDevelopment k Λ R φd D Ω r φ)
    (hρ₀ : ρ₀ ∈ Ioc 0 R) (hm : Elem.dataMass Λ R φd ρ₀ < 1)
    (hDp : deltaP a ⊆ D) (hv : ∀ q ∈ deltaP a, 0 < partialV D r q) (ha2 : a ≤ 2 * ρ₀)
    (hρ : ρ < 1) {u₀ u₁ : ℝ} (hu : u₀ ∈ Ico 0 a) (h01 : u₀ ≤ u₁) (h1a : u₁ < a) :
    let U := bondiImage D r a
    let X := bondiX D r φ a
    let ps := bondiPsi D r φ a
    let gam := bondiGam D Ω r a
    let R₁ := fun s => generatorRadius hd hDp hv hu s (r (u₀,a))
    (∫ s in (uB D r u₀)..(uB D r u₁), ∫ y in (0 : ℝ)..R₁ s,
      y ^ (-ρ) * (|Λ| * gam (s,y) * y ^ 4 * X (s,y) ^ 3 *
        (3 / 2 * X (s,y) + y * partialV U X (s,y)))) ≤
      (∫ s in (uB D r u₀)..(uB D r u₁), R₁ s ^ (-ρ) *
        (|Λ| * gam (s,R₁ s) * ps (s,R₁ s) ^ 4 / (4 * R₁ s))) +
      ∫ s in (uB D r u₀)..(uB D r u₁), ∫ y in (0 : ℝ)..R₁ s,
        (1 + ρ) * y ^ (-ρ) * (|Λ| * gam (s,y) * ps (s,y) ^ 4 / (4 * y ^ 2)) := by
  dsimp only
  let U := bondiImage D r a
  let X := bondiX D r φ a
  let ps := bondiPsi D r φ a
  let gam := bondiGam D Ω r a
  let rs := r (u₀,a)
  let R₁ := fun s => generatorRadius hd hDp hv hu s rs
  let s0 := uB D r u₀
  let s1 := uB D r u₁
  let A := fun q : ℝ × ℝ => |Λ| * gam q * q.2 ^ 4 * X q ^ 3 *
    (3 / 2 * X q + q.2 * partialV U X q)
  let B := fun q : ℝ × ℝ => q.2 ^ (-ρ) * (|Λ| * gam q * ps q ^ 4 / (4 * q.2))
  let C := fun q : ℝ × ℝ => (1 + ρ) * |Λ| * gam q * q.2 ^ 4 * X q ^ 4 / 4
  let F := fun q : ℝ × ℝ => (1 + ρ) * q.2 ^ (-ρ) * (|Λ| * gam q * ps q ^ 4 / (4 * q.2 ^ 2))
  have ha : 0 < a := hu.1.trans_lt hu.2
  have hpos : ∀ t ∈ Ico 0 a, 0 < r (t,a) := by
    intro t ht
    have hz : r (t,t) = 0 := (hd.2.2.2.2.2.2.1 _ (slice_mem hDp ht ⟨le_rfl,ht.2.le⟩)).2.mpr rfl
    have hh := radius_slice_strictMono hd hDp hv ht ⟨le_rfl,ht.2.le⟩ ⟨ht.2.le,le_rfl⟩ ht.2
    simpa only [hz] using hh
  have hrs : rs ∈ Ioc 0 (r (u₀,a)) := ⟨hpos u₀ hu,le_rfl⟩
  have h1v : u₁ ≤ generatorV hd hDp hv hu rs ⟨hrs.1.le,hrs.2⟩ := by
    rw [generatorV_outer hd hDp hv hu]
    exact h1a.le
  have hXc : ContinuousOn X U := fun q hq =>
    (bondiX_differentiableWithinAt (φ := φ) hΛ hd ha hDp hv hq).continuousWithinAt
  have hXrc := bondiX_partialV_continuousOn (φ := φ) hΛ hd ha hDp hv
  have hgc := (fullBondi_geometric_regularity hΛ hd ha hDp hv).2.1.continuousOn
  have hAc : ContinuousOn A U :=
    ((((continuousOn_const.mul hgc).mul (continuousOn_snd.pow 4)).mul (hXc.pow 3)).mul
      ((continuousOn_const.mul hXc).add (continuousOn_snd.mul hXrc)))
  have hCc : ContinuousOn C U :=
    ((((continuousOn_const.mul hgc).mul (continuousOn_snd.pow 4)).mul (hXc.pow 4)).div_const 4)
  have hFeq : ∀ q ∈ U, 0 < q.2 → F q = q.2 ^ (-ρ) * C q := by
    intro q _ hq
    have he := bondiPsi_sq (D := D) (r := r) (φ := φ) (a := a) hq.le
    have h4 : ps q ^ 4 = (q.2 ^ 3 * X q ^ 2) ^ 2 := by rw [← he]; ring
    dsimp only [F,C]
    rw [h4]
    field_simp
  have hAi := weighted_slice_integral_intervalIntegrable hΛ hρ₀ hm hd hDp hv ha2 hu hrs h01 h1a h1v
    hρ hAc (fun _ _ _ => rfl)
  have hFi := weighted_slice_integral_intervalIntegrable hΛ hρ₀ hm hd hDp hv ha2 hu hrs h01 h1a h1v
    hρ hCc hFeq
  obtain ⟨hval,hRc⟩ := generatorRadius_slice_facts hΛ hρ₀ hm hd hDp hv ha2 hu hrs h01 h1a h1v
  have hmap : MapsTo (fun s => (s,R₁ s)) (Icc s0 s1) U := by
    intro s hs
    obtain ⟨t,ht,rfl⟩ := uB_exists_time hd hΛ hDp hv hu h01 h1a hs
    obtain ⟨v,_,hp,he⟩ := section_mem hΛ hd hDp hv hu ⟨ht.1,ht.2.trans_lt h1a⟩
      ⟨(hval t ht).2.1,(hval t ht).2.2.2⟩
    exact ⟨(t,v),hp,he⟩
  have hm' := uB_strictMono hd hDp hΛ ha.le
  have hs01 : s0 ≤ s1 := hm'.monotoneOn ⟨hu.1,hu.2.le⟩ ⟨hu.1.trans h01,h1a.le⟩ h01
  have hBi : IntervalIntegrable (fun s => B (s,R₁ s)) volume s0 s1 :=
    ((mgH1Imp_quarticBoundary_continuousOn hΛ hd ha hDp hv hρ).comp
      (continuousOn_id.prodMk hRc) hmap).intervalIntegrable_of_Icc hs01
  have hh := intervalIntegral.integral_mono_on hs01 hAi (hBi.add hFi) (fun s hs => ?_)
  swap
  · obtain ⟨t,ht,rfl⟩ := uB_exists_time hd hΛ hDp hv hu h01 h1a hs
    have htI : t ∈ Ico 0 a := ⟨hu.1.trans ht.1,ht.2.trans_lt h1a⟩
    have hb : r (t,a) ∈ Ioc 0 (r (t,a)) := ⟨hpos t htI,le_rfl⟩
    have hq := mgH1Imp_quartic_model_slice hΛ hd hρ₀ hm ha ha2 hDp hv hρ htI hb
    dsimp only [R₁]
    rw [generatorRadius_outer' hΛ hd hDp hv hu h01 h1a ht]
    change (∫ y in 0..r (t,a), y ^ (-ρ) * A (uB D r t,y)) ≤
      B (uB D r t,r (t,a)) + ∫ y in 0..r (t,a), F (uB D r t,y)
    dsimp only [F]
    have he : (∫ y in 0..r (t,a), (1 + ρ) * y ^ (-ρ) * (|Λ| * gam (uB D r t,y) * ps (uB D r t,y) ^ 4 / (4 * y ^ 2))) =
        (1 + ρ) * (∫ y in 0..r (t,a), y ^ (-ρ) * (|Λ| * gam (uB D r t,y) * ps (uB D r t,y) ^ 4 / (4 * y ^ 2))) := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr (fun y _ => by ring)
    rw [he]
    exact hq
  rw [intervalIntegral.integral_add hBi hFi] at hh
  exact hh

end CriticalCollapse.Mgi284
