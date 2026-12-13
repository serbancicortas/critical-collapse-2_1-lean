module

public import CriticalCollapse.Proofs.YClass.Y2Cube
public import CriticalCollapse.Proofs.Cext206.GaugeSlopes
public import CriticalCollapse.Proofs.Rs264.Cone
public import CriticalCollapse.Proofs.Pers270.HalfOpen

@[expose] public section
namespace CriticalCollapse.Cxt273
open Set CentreExt DoubleNull YClass Rs264 Cext206

/-- Graph node C3-UPG#restart-datum, area-radius conversion
(412–413): the inverse of the source increasing C4
radius map carries a finite Y3 datum to area radius. The smallness
rho≤1 is the source interval convention for C3-Y2cube. -/
theorem inverseRadius_memY3 {α l : ℝ} {χ f : ℝ → ℝ}
    (hα : 1/2 < α ∧ α < 1) (hl : 0 < l)
    (hχ : ContDiffOn ℝ 4 χ (Icc 0 l)) (hχ0 : χ 0 = 0)
    (hχ' : ∀ x ∈ Icc 0 l, 0 < derivWithin χ (Icc 0 l) x)
    (hρ1 : χ l ≤ 1) (hf : MemY3 α l f) :
    let h := Function.invFunOn χ (Icc 0 l)
    MemY3 α (χ l) (f ∘ h) ∧
      ∀ x ∈ Icc 0 l, (f ∘ h) (χ x) = f x := by
  dsimp only
  let h := Function.invFunOn χ (Icc 0 l)
  have hdif := Model2.isIncrDiffeoOn_of_contDiffOn_derivWithin_pos ordConnected_Icc
    (show (Icc (0:ℝ) l).Nontrivial from ⟨0,⟨le_rfl,hl.le⟩,l,⟨hl.le,le_rfl⟩,hl.ne⟩)
    hχ (by norm_num) hχ'
  have himage : χ '' Icc (0:ℝ) l = Icc 0 (χ l) := by
    simpa only [hχ0] using hχ.continuousOn.image_Icc_of_monotoneOn hl.le hdif.strictMonoOn.monotoneOn
  have hdif' : IsIncrDiffeoOn 4 χ h (Icc 0 l) (Icc 0 (χ l)) := by simpa only [himage] using hdif
  have hρ : 0 < χ l := by
    simpa only [hχ0] using hdif.strictMonoOn (show (0:ℝ) ∈ Icc 0 l from ⟨le_rfl,hl.le⟩)
      (show l ∈ Icc 0 l from ⟨hl.le,le_rfl⟩) hl
  have h0 : h 0 = 0 := by simpa only [hχ0] using hdif'.leftInvOn (show (0:ℝ) ∈ Icc 0 l from ⟨le_rfl,hl.le⟩)
  have hend : h (χ l) = l := hdif'.leftInvOn ⟨hl.le,le_rfl⟩
  have hi3 : IsIncrDiffeoOn 3 h χ (Icc 0 (χ l)) (Icc 0 l) :=
    ⟨hdif'.ordConnected',hdif'.ordConnected,hdif'.nontrivial',hdif'.mapsTo_inv,hdif'.mapsTo,
      hdif'.rightInvOn,hdif'.leftInvOn,hdif'.contDiffOn_inv.of_le (by norm_num),
      hdif'.contDiffOn.of_le (by norm_num),hdif'.symm.strictMonoOn⟩
  obtain ⟨c,hc,hslopes⟩ := Gauge3.ctxGc_compact_slopes hi3
  have hc1 : c ≤ 1 := by
    have hh := (hslopes 0 ⟨le_rfl,hρ.le⟩).1.trans (hslopes 0 ⟨le_rfl,hρ.le⟩).2
    have he := mul_inv_cancel₀ hc.ne'
    have hh' := mul_le_mul_of_nonneg_left hh hc.le
    nlinarith
  have hf' : MemY3 α (h (χ l)) f := by rwa [hend]
  have hbound := c3Y2cube_composition hα hf' hdif'.contDiffOn_inv hρ.le hρ1 h0 ⟨hc,hc1⟩ hslopes
    (le_refl (ckNorm 3 (χ l) h))
    (le_refl (supNorm (χ l) (iteratedDerivWithin 4 h (Icc 0 (χ l)))))
  exact ⟨hbound.1,fun x hx => congrArg f (hdif'.leftInvOn hx)⟩

/-- Graph node C3-UPG#restart-datum, canonical representative
: after the old/far gluing has given the physical
Y3 trace, the actual C4 cone radius produces the canonical area datum.
The uniform Y bound is transferred from the separate persistence datum;
its third-order norm is finite and is not claimed uniform. -/
theorem c3Upg_restartDatum_inverse {Λ R α u l M2 : ℝ} {d : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hdev : IsDevelopment 2 Λ R d D Ω r φ) (hα : 1/2 < α ∧ α < 1)
    (hl : 0 < l) (hS : ∀ v ∈ Icc u (u+l), (u,v) ∈ D)
    (hv : ∀ v ∈ Icc u (u+l), 0 < partialV D r (u,v))
    (hf : MemY3 α l (fun x => φ (u,u+x)))
    (hχ : ContDiffOn ℝ 4 (fun x => r (u,u+x)) (Icc 0 l))
    (hρ1 : r (u,u+l) ≤ 1)
    (hArea : ∃ F : ℝ → ℝ, MemY α (r (u,u+l)) F ∧ yNorm α (r (u,u+l)) F ≤ M2 ∧
      ∀ v ∈ Icc u (u+l), φ (u,v) = F (r (u,v))) :
    MemY3 α (r (u,u+l)) (coneDatum r φ u l) ∧
      yNorm α (r (u,u+l)) (coneDatum r φ u l) ≤ M2 := by
  let χ : ℝ → ℝ := fun x => r (u,u+x)
  let f : ℝ → ℝ := fun x => φ (u,u+x)
  change ContDiffOn ℝ 4 χ (Icc 0 l) at hχ
  have hmap : ∀ x ∈ Icc (0:ℝ) l, (u,u+x) ∈ D := fun x hx => hS _ ⟨by linarith [hx.1],by linarith [hx.2]⟩
  have hzero : χ 0 = 0 := by
    simpa only [χ,add_zero] using (hdev.2.2.2.2.2.2.1 (u,u) (hS u ⟨le_rfl,by linarith⟩)).2.mpr rfl
  have hχ' : ∀ x ∈ Icc 0 l, 0 < derivWithin χ (Icc 0 l) x := by
    intro x hx
    have hh := (hdev.2.2.2.2.2.1.2.2.2.1.differentiableOn (by norm_num) _ (hmap x hx)).hasFDerivWithinAt.comp_hasDerivWithinAt
      x (((hasDerivAt_const x u).prodMk ((hasDerivAt_const x u).add (hasDerivAt_id x))).hasDerivWithinAt) hmap
    have he : derivWithin χ (Icc 0 l) x = partialV D r (u,u+x) := by
      simpa only [χ,partialV,Function.comp_def,Pi.add_apply,id_eq,zero_add] using hh.derivWithin (uniqueDiffOn_Icc hl x hx)
    rw [he]
    exact hv _ ⟨by linarith [hx.1],by linarith [hx.2]⟩
  have hdif := Model2.isIncrDiffeoOn_of_contDiffOn_derivWithin_pos ordConnected_Icc
    (show (Icc (0:ℝ) l).Nontrivial from ⟨0,⟨le_rfl,hl.le⟩,l,⟨hl.le,le_rfl⟩,hl.ne⟩)
    hχ (by norm_num) hχ'
  have himage : χ '' Icc (0:ℝ) l = Icc 0 (χ l) := by
    simpa only [hzero] using hχ.continuousOn.image_Icc_of_monotoneOn hl.le hdif.strictMonoOn.monotoneOn
  obtain ⟨F,hF,hFN,hdata⟩ := hArea
  have hcanonical := (gtCtRs_coneChart hdev hl hS hv).2.2.2.2
  have hinv := inverseRadius_memY3 hα hl hχ hzero hχ' hρ1 hf
  let G := f ∘ Function.invFunOn χ (Icc 0 l)
  have heq : EqOn (coneDatum r φ u l) G (Icc 0 (r (u,u+l))) := by
    intro x hx
    change x ∈ Icc 0 (χ l) at hx
    rw [← himage] at hx
    obtain ⟨v,hv',rfl⟩ := hx
    have hvS : u+v ∈ Icc u (u+l) := ⟨by linarith [hv'.1],by linarith [hv'.2]⟩
    exact (hcanonical _ hvS).trans (hinv.2 v hv').symm
  have heqF : EqOn (coneDatum r φ u l) F (Icc 0 (r (u,u+l))) := by
    intro x hx
    change x ∈ Icc 0 (χ l) at hx
    rw [← himage] at hx
    obtain ⟨v,hv',rfl⟩ := hx
    have hvS : u+v ∈ Icc u (u+l) := ⟨by linarith [hv'.1],by linarith [hv'.2]⟩
    exact (hcanonical _ hvS).trans (hdata _ hvS)
  have hY3 : MemY3 α (r (u,u+l)) (coneDatum r φ u l) := by
    refine ⟨hinv.1.1.congr heq,?_⟩
    apply hinv.1.2.mono
    rintro q ⟨x,y,hx,hxl,hy,hyl,hxy,hsmall,rfl⟩
    refine ⟨x,y,hx,hxl,hy,hyl,hxy,hsmall,?_⟩
    rw [iteratedDerivWithin_congr heq ⟨hx.le,hxl⟩,iteratedDerivWithin_congr heq ⟨hy,hyl⟩]
  exact ⟨hY3,by rw [Pers270.yNorm_congr heqF]; exact hFN⟩

end CriticalCollapse.Cxt273
