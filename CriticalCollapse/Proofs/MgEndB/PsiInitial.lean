module

public import CriticalCollapse.Proofs.MgEndB.PsiPointwise
public import CriticalCollapse.Proofs.PsiP199.Main

@[expose] public section
namespace CriticalCollapse.MgEndB
open Set Filter Topology MeasureTheory Mg155 Cont180 Mgp282 Mgh1290 Mgh1o297 Mgh2292

/-- MG-PSIp#data-cone-initial / MG-PSIp: the tangential initial-cone
Psi derivative is exactly the full-carrier frozen radial derivative off
its endpoints. Thus the actual source initial energy is integrable and
has the landed data-only bound. -/
theorem psi_initial_energy {k : ℕ} {Λ R a σ : ℝ} {d : ℝ → ℝ}
    {D : Set (ℝ×ℝ)} {Ω r φ : ℝ×ℝ → ℝ}
    (hΛ : Λ < 0) (hd : IsDevelopment k Λ R d D Ω r φ)
    (hf : ContDiffOn ℝ 3 d (Icc 0 R)) (ha : 0 < a)
    (hDp : deltaP a ⊆ D) (hv : ∀ p ∈ deltaP a, 0 < partialV D r p)
    (hσ : σ ∈ Icc 0 1) :
    let U := bondiImage D r a
    let w := bondiW D r φ a
    let ps := psi U w
    let L := a/2
    (∀ y ∈ Ioo 0 L, partialV U ps (0,y) =
      deriv (MassGap192.dataConePsi L (fun y => w (0,y))) y) ∧
    IntervalIntegrable (fun y => y^(-σ)*partialV U ps (0,y)^2) volume 0 L ∧
    psiSlice D r φ a σ 0 0 ≤ PsiP199.dataConeInitialBound (PsiP199.c3Norm R d) |Λ| R := by
  intro U w ps L
  have hL : 0 < L := by dsimp only [L]; linarith only [ha]
  have hmap : MapsTo (fun y:ℝ => (0,y)) (Icc 0 L) U :=
    fun y hy => (MassGap194.cone_values hΛ hd ha hDp hv hy).1
  have hmapOff : MapsTo (fun y:ℝ => (0,y)) (Ioc 0 L)
      (BondiS210.bondiImage D r (deltaP a \ centerLine)) := by
    intro y hy
    rw [bondiImage_sdiff_eq hd hDp]
    exact ⟨hmap ⟨hy.1.le,hy.2⟩,hy.1⟩
  have hwd : ∀ y ∈ Ioo 0 L, HasDerivAt (fun y => w (0,y)) (partialV U w (0,y)) y := by
    intro y hy
    have hh := MassGap194.line_deriv ((fullBondi_w_X_C1 hΛ hd ha hDp hv).1.differentiableOn
      (by norm_num) _ (hmap ⟨hy.1.le,hy.2.le⟩)) hmap
    exact hh.hasDerivAt (Icc_mem_nhds hy.1 hy.2)
  have hpd : ∀ y ∈ Ioo 0 L, HasDerivAt (fun y => ps (0,y)) (partialV U ps (0,y)) y := by
    intro y hy
    have hp : y ∈ Ioc 0 L := ⟨hy.1,hy.2.le⟩
    have hr := (mgPsiRegStepA hΛ hd hf hDp (deltaP_past (R:=R)) hv
      (Mixed204.deltaT_uniqueDiffOn ha)).1.1
    have hh := MassGap194.line_deriv (hr (0,y) (hmapOff hp)) hmapOff
    rw [(bondiW_sdiff_fields hΛ hd ha hDp hv (hmapOff hp)).2.2.2] at hh
    have he := hh.congr (fun z hz => (bondiW_sdiff_fields hΛ hd ha hDp hv (hmapOff hz)).2.2.1.symm)
      ((bondiW_sdiff_fields hΛ hd ha hDp hv (hmapOff hp)).2.2.1.symm)
    exact he.hasDerivAt (Ioc_mem_nhds hy.1 hy.2)
  have heq : ∀ y ∈ Ioo 0 L, partialV U ps (0,y) =
      deriv (MassGap192.dataConePsi L (fun y => w (0,y))) y := by
    intro y hy
    have he : MassGap192.dataConePsi L (fun y => w (0,y)) =ᶠ[𝓝 y] (fun z => ps (0,z)) := by
      filter_upwards [Ioo_mem_nhds hy.1 hy.2] with z hz
      dsimp only [MassGap192.dataConePsi,ps,psi]
      rw [derivWithin_of_mem_nhds (Icc_mem_nhds hz.1 hz.2),(hwd z hz).deriv]
    exact (he.deriv_eq.trans (hpd y hy).deriv).symm
  have hinit := PsiP199.mgPsiPDataConeInitial hΛ hf hd ha hDp hv
  have hi := hinit.2.2.2.2.2.2.1 σ hσ
  have hib := hinit.2.2.2.2.2.2.2 σ hσ
  have hiActual : IntervalIntegrable (fun y => y^(-σ)*partialV U ps (0,y)^2) volume 0 L := by
    apply hi.congr_uIoo
    intro y hy
    rw [uIoo_of_le hL.le] at hy
    dsimp only
    rw [heq y hy]
  refine ⟨heq,hiActual,?_⟩
  have hinitpoint : (0,a) ∈ initialCone R := ⟨rfl,ha.le,MassGap194.a_le_two_R hd ha hDp⟩
  have hr0 : r (0,a) = L := (hd.2.2.2.2.2.2.2.2 _ hinitpoint).1
  dsimp only [psiSlice]
  rw [show uB D r 0 = 0 by simp [uB],hr0]
  apply le_trans _ hib
  apply le_of_eq
  apply intervalIntegral.integral_congr_uIoo
  intro y hy
  rw [uIoo_of_le hL.le] at hy
  dsimp only
  rw [heq y hy]

end CriticalCollapse.MgEndB
