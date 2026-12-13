module

public import CriticalCollapse.Proofs.MgEndB.HolderRadial
public import CriticalCollapse.Proofs.MgEndB.PsiAssembly
public import CriticalCollapse.Proofs.Mgi284.H2Hardy
public import CriticalCollapse.Proofs.Mgh1o297.MgH1

@[expose] public section
namespace CriticalCollapse.MgEndB
open Set MeasureTheory Mgd230 Mg155 Cont180 Mgv242 Mgh2292 Mgp282

/-- Graph node MG-HOLDER, MASS-GAP L696–701: instantiate the radial
argument on actual closed Bondi slices. The two bounds in the hypotheses
are the source H1 bound and the source Ψ bound. All slice derivative
identifications, centre identities, B1 and B1-ξ are proved internally. -/
theorem holder_model_slices {k : ℕ} {Λ R ρ₀ a u₀ A K σ : ℝ} {d : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (hd : IsDevelopment k Λ R d D Ω r φ)
    (hρ : ρ₀ ∈ Ioc 0 R) (hm : Elem.dataMass Λ R d ρ₀ < 1)
    (hu : u₀ ∈ Ico 0 a) (haρ : a ≤ 2 * ρ₀) (hDp : deltaP a ⊆ D)
    (hσ : 0 < σ) (hK : 0 ≤ K)
    (hH1 : ∀ q ∈ bondiDomain D r u₀ a, |q.2 * bondiX D r φ a q| ≤ A)
    (hwr : ∀ q ∈ bondiDomain D r u₀ a, 0 < q.2 →
      |partialV (bondiImage D r a) (bondiW D r φ a) q| ≤ K * q.2 ^ (-1 + σ / 2)) :
    ∀ t ∈ Ico u₀ a, ∀ b ∈ Icc 0 (r (t,a)),
      let U := bondiImage D r a
      let s := uB D r t
      let X := bondiX D r φ a
      let w := bondiW D r φ a
      let gb := bondiGamBar D r a
      let δ := 1 - Elem.dataMass Λ R d ρ₀
      |w (s,b) - w (s,0)| ≤ (2 * K / σ) * b ^ (σ / 2) ∧
      |w (s,b) - gb (s,b) * X (s,b)| ≤ K * b ^ (σ / 2) ∧
      (0 < b → |partialV U X (s,b)| ≤
        3 * K * b ^ (-1 + σ / 2) + 2 * |Λ| * A / δ) ∧
      |X (s,b) - X (s,0)| ≤ (6 * K / σ) * b ^ (σ / 2) + (2 * |Λ| * A / δ) * b ∧
      X (s,0) = w (s,0) := by
  have ha : 0 < a := hu.1.trans_lt hu.2
  have hv : ∀ p ∈ deltaP a, 0 < partialV D r p := fun p hp =>
    ((mgReg_regularRegion hΛ hd hρ hm).2.2 p (hDp hp)
      ((mem_deltaP_iff.mp hp).2.2.1.trans haρ)).1
  let U := bondiImage D r a
  let w := bondiW D r φ a
  let X := bondiX D r φ a
  let gb := bondiGamBar D r a
  let gam := bondiGam D Ω r a
  have hj := fullBondi_w_X_C1 hΛ hd ha hDp hv
  have hg := fullBondi_gb_C2 hΛ hd ha hDp hv
  have hUD := bondiImage_uniqueDiffOn_full hΛ hd ha hDp hv
  intro t ht
  let s := uB D r t
  let B := r (t,a)
  have ht0 : t ∈ Ico 0 a := ⟨hu.1.trans ht.1,ht.2⟩
  have hsec : MapsTo (fun y : ℝ => (s,y)) (Icc 0 B) U := by
    intro y hy
    obtain ⟨v,_,hp,he⟩ := section_mem hΛ hd hDp hv hu ht hy
    exact ⟨(t,v),hp,he⟩
  have hdom : ∀ y ∈ Icc 0 B, (s,y) ∈ bondiDomain D r u₀ a := by
    intro y hy
    obtain ⟨v,_,hp,he⟩ := section_mem hΛ hd hDp hv hu ht hy
    have hp' := mem_deltaP_iff.mp hp
    exact ⟨(t,v),⟨ht.1,hp'.2⟩,he⟩
  have hB : 0 < B := by
    have hp : (t,a) ∈ deltaP a := mem_deltaP_iff.mpr ⟨ht0.1,ht.2.le,le_rfl,ht.2⟩
    have hr := hd.2.2.2.2.2.2.1 _ (hDp hp)
    apply lt_of_le_of_ne hr.1
    intro hz
    exact ht.2.ne (hr.2.mp hz.symm)
  have hline : ContDiffOn ℝ 1 (fun y : ℝ => (s,y)) (Icc 0 B) :=
    contDiffOn_const.prodMk contDiffOn_id
  have hw1 : ContDiffOn ℝ 1 (fun y => w (s,y)) (Icc 0 B) := hj.1.comp hline hsec
  have hX1 : ContDiffOn ℝ 1 (fun y => X (s,y)) (Icc 0 B) := hj.2.comp hline hsec
  have hgb1 : ContDiffOn ℝ 1 (fun y => gb (s,y)) (Icc 0 B) := (hg.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).comp hline hsec
  have hwder : ∀ y ∈ Icc 0 B,
      derivWithin (fun z => w (s,z)) (Icc 0 B) y = partialV U w (s,y) := by
    intro y hy
    exact (MassGap194.line_deriv (hj.1.differentiableOn (by norm_num) _ (hsec hy)) hsec).derivWithin
      ((uniqueDiffOn_Icc hB) y hy)
  have hXder : ∀ y ∈ Icc 0 B,
      derivWithin (fun z => X (s,z)) (Icc 0 B) y = partialV U X (s,y) := by
    intro y hy
    exact (MassGap194.line_deriv (hj.2.differentiableOn (by norm_num) _ (hsec hy)) hsec).derivWithin
      ((uniqueDiffOn_Icc hB) y hy)
  have hzero := hsec ⟨le_rfl,hB.le⟩
  have hgb0 : gb (s,0) = 1 := (clause_gamma hΛ hd ha hDp hv _ hzero rfl).1
  have hxi0 : w (s,0) - gb (s,0) * X (s,0) = 0 :=
    (clause_Bxi hΛ hd ha hDp hv _ hzero).2 rfl
  have hgeometry : ∀ y ∈ Ioc 0 B, 1 ≤ gb (s,y) ∧ 0 ≤ gam (s,y) ∧ gam (s,y) ≤
      2 / (1 - Elem.dataMass Λ R d ρ₀) := by
    intro y hy
    obtain ⟨v,hvI,hp,he⟩ := section_mem hΛ hd hDp hv hu ht ⟨hy.1.le,hy.2⟩
    have hh := mgGeom_noC3 hΛ hρ hm hd ha hDp hv (t,v) hp (hvI.2.trans haρ)
    rw [he] at hh
    exact ⟨hh.2.1.1,(by linarith only [hh.2.2.1.1]),hh.2.2.1.2⟩
  have hBxi : ∀ y ∈ Ioc 0 B,
      derivWithin (fun z => z * (w (s,z) - gb (s,z) * X (s,z))) (Icc 0 B) y =
        -y * derivWithin (fun z => w (s,z)) (Icc 0 B) y := by
    intro y hy
    have hq := hsec ⟨hy.1.le,hy.2⟩
    have hprod := differentiableWithinAt_snd.mul
      ((hj.1.differentiableOn (by norm_num) _ hq).sub
        ((hg.differentiableOn (by norm_num) _ hq).mul (hj.2.differentiableOn (by norm_num) _ hq)))
    have he := (MassGap194.line_deriv hprod hsec).derivWithin
      ((uniqueDiffOn_Icc hB) y ⟨hy.1.le,hy.2⟩)
    change derivWithin (fun z => z * (w (s,z) - gb (s,z) * X (s,z))) (Icc 0 B) y =
      partialV U (fun q => q.2 * (w q - gb q * X q)) (s,y) at he
    rw [hwder y ⟨hy.1.le,hy.2⟩]
    exact he.trans (clause_Bxi hΛ hd ha hDp hv _ hq).1
  have hB1 : ∀ y ∈ Ioc 0 B,
      gb (s,y) * derivWithin (fun z => X (s,z)) (Icc 0 B) y =
        2 * derivWithin (fun z => w (s,z)) (Icc 0 B) y +
        (w (s,y) - gb (s,y) * X (s,y)) / y - (|Λ| * y * gam (s,y)) * X (s,y) := by
    intro y hy
    have hq := hsec ⟨hy.1.le,hy.2⟩
    have hw := hj.1.differentiableOn (by norm_num) _ hq
    have hX := hj.2.differentiableOn (by norm_num) _ hq
    have hgb := hg.differentiableOn (by norm_num) _ hq
    have hid := (clause_Bxi hΛ hd ha hDp hv _ hq).1
    change partialV U (fun q : ℝ × ℝ => q.2 * (w - gb * X) q) (s,y) = -y * partialV U w (s,y) at hid
    rw [DoubleNull.partialV_mul (hUD _ hq) differentiableWithinAt_snd (hw.sub (hgb.mul hX)),
      radial_partialV (hUD _ hq)] at hid
    have hsub : partialV U (w - gb * X) (s,y) = partialV U w (s,y) - partialV U (gb * X) (s,y) :=
      DoubleNull.partialV_sub (hUD _ hq) hw (hgb.mul hX)
    have hmul : partialV U (gb * X) (s,y) = partialV U gb (s,y) * X (s,y) + gb (s,y) * partialV U X (s,y) :=
      DoubleNull.partialV_mul (hUD _ hq) hgb hX
    rw [hsub,hmul] at hid
    simp only [Pi.sub_apply,Pi.mul_apply] at hid
    rw [hwder y ⟨hy.1.le,hy.2⟩,hXder y ⟨hy.1.le,hy.2⟩,
      ← clause_B3 hΛ hd ha hDp hv _ hq]
    apply (mul_left_cancel₀ hy.1.ne')
    have he : y * ((w (s,y) - gb (s,y) * X (s,y)) / y) =
        w (s,y) - gb (s,y) * X (s,y) := by field_simp [hy.1.ne']
    linarith only [hid,he]
  have hall := holder_radial_all hσ hK (mgReg_regularRegion hΛ hd hρ hm).1
    hw1 hX1 hgb1 hgb0 hxi0 hgeometry
    (fun y hy => hH1 _ (hdom y ⟨hy.1.le,hy.2⟩))
    (fun y hy => by rw [hwder y ⟨hy.1.le,hy.2⟩]; exact hwr _ (hdom y ⟨hy.1.le,hy.2⟩) hy.1)
    hB1 hBxi
  intro b hb
  dsimp only
  have hh := hall b hb
  rw [hXder b hb] at hh
  exact hh

end CriticalCollapse.MgEndB
