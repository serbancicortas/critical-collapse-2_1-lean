module

public import CriticalCollapse.Proofs.Cxt273.InverseDatumBound
public import CriticalCollapse.Proofs.Cxt273.ThirdDatumInverse

@[expose] public section
namespace CriticalCollapse.Upg277
open Set CentreExt DoubleNull YClass Rs264 Cxt273

/-- Graph node C3-UPG(iv), canonical datum bookkeeping (619–622): equality on the closed area interval preserves the
source third-order norm, including every within-domain derivative. -/
theorem y3Norm_congr {α ℓ : ℝ} {f g : ℝ → ℝ} (he : EqOn f g (Icc 0 ℓ)) :
    y3Norm α ℓ f = y3Norm α ℓ g := by
  have hck : ckSet 3 ℓ f = ckSet 3 ℓ g := by
    ext z
    constructor
    · rintro ⟨j,hj,x,hx,rfl⟩
      exact ⟨j,hj,x,hx,congrArg abs (iteratedDerivWithin_congr he hx)⟩
    · rintro ⟨j,hj,x,hx,rfl⟩
      exact ⟨j,hj,x,hx,congrArg abs (iteratedDerivWithin_congr he hx).symm⟩
  have hw : wSet 3 α ℓ f = wSet 3 α ℓ g := by
    ext z
    constructor
    · rintro ⟨x,y,hx,hxℓ,hy,hyℓ,hxy,hs,rfl⟩
      refine ⟨x,y,hx,hxℓ,hy,hyℓ,hxy,hs,?_⟩
      rw [iteratedDerivWithin_congr he ⟨hx.le,hxℓ⟩,iteratedDerivWithin_congr he ⟨hy,hyℓ⟩]
    · rintro ⟨x,y,hx,hxℓ,hy,hyℓ,hxy,hs,rfl⟩
      refine ⟨x,y,hx,hxℓ,hy,hyℓ,hxy,hs,?_⟩
      rw [iteratedDerivWithin_congr he ⟨hx.le,hxℓ⟩,iteratedDerivWithin_congr he ⟨hy,hyℓ⟩]
  simp only [y3Norm,ckNorm,y3Semi,wSemi,hck,hw]


/-- Graph node C3-UPG(iv), actual restart inverse (619–622): the physical Y3 trace and the low radius chart
caps give the explicit affine bound for the canonical cone datum.
The fourth radius cap T appears linearly; every coefficient uses
only the interval and low chart data. These are intermediate trace
inputs, not extra hypotheses on the C3-UPG root. -/
theorem c3Upg_coneDatum_y3Norm_bound {Λ R α u l c H T : ℝ} {d : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hdev : IsDevelopment 2 Λ R d D Ω r φ) (hα : 1/2 < α ∧ α < 1)
    (hl : 0 < l) (hc : 0 < c ∧ c ≤ 1)
    (hS : ∀ v ∈ Icc u (u+l), (u,v) ∈ D)
    (hv : ∀ v ∈ Icc u (u+l), 0 < partialV D r (u,v))
    (hf : MemY3 α l (fun x => φ (u,u+x)))
    (hχ : ContDiffOn ℝ 4 (fun x => r (u,u+x)) (Icc 0 l))
    (hρ1 : r (u,u+l) ≤ 1)
    (hcap : ∀ x ∈ Icc 0 l,
      c ≤ derivWithin (fun x => r (u,u+x)) (Icc 0 l) x ∧
      derivWithin (fun x => r (u,u+x)) (Icc 0 l) x ≤ c⁻¹ ∧
      |iteratedDerivWithin 2 (fun x => r (u,u+x)) (Icc 0 l) x| ≤ H ∧
      |iteratedDerivWithin 3 (fun x => r (u,u+x)) (Icc 0 l) x| ≤ H ∧
      |iteratedDerivWithin 4 (fun x => r (u,u+x)) (Icc 0 l) x| ≤ T) :
    let ρ := r (u,u+l)
    let H3 := l+c⁻¹+H*c⁻¹^3+H*c⁻¹^4+3*H^2*c⁻¹^5
    let H4 := c⁻¹^5*T+10*H^2*c⁻¹^6+15*H^3*c⁻¹^7
    MemY3 α ρ (coneDatum r φ u l) ∧
      y3Norm α ρ (coneDatum r φ u l) ≤
        16*(c^6)⁻¹*(1+H3)^3*y3Norm α l (fun x => φ (u,u+x))+
          ρ^(1-(α-1/2))*H4*ckNorm 1 l (fun x => φ (u,u+x)) := by
  dsimp only
  let χ : ℝ → ℝ := fun x => r (u,u+x)
  let f : ℝ → ℝ := fun x => φ (u,u+x)
  let hi := Function.invFunOn χ (Icc 0 l)
  have hzero : χ 0=0 := by
    simpa only [χ,add_zero] using
      (hdev.2.2.2.2.2.2.1 (u,u) (hS u ⟨le_rfl,by linarith⟩)).2.mpr rfl
  change ContDiffOn ℝ 4 χ (Icc 0 l) at hχ
  have hdif := Model2.isIncrDiffeoOn_of_contDiffOn_derivWithin_pos ordConnected_Icc
    (show (Icc (0:ℝ) l).Nontrivial from ⟨0,⟨le_rfl,hl.le⟩,l,⟨hl.le,le_rfl⟩,hl.ne⟩)
    hχ (by norm_num) (fun x hx => hc.1.trans_le (hcap x hx).1)
  have himage : χ '' Icc (0:ℝ) l = Icc 0 (χ l) := by
    simpa only [hzero] using hχ.continuousOn.image_Icc_of_monotoneOn hl.le hdif.strictMonoOn.monotoneOn
  have h : IsIncrDiffeoOn 4 χ hi (Icc 0 l) (Icc 0 (χ l)) := by
    simpa only [himage] using hdif
  have hρ : 0 < χ l := by
    simpa only [hzero] using h.strictMonoOn (show (0:ℝ) ∈ Icc 0 l from ⟨le_rfl,hl.le⟩)
      (show l ∈ Icc 0 l from ⟨hl.le,le_rfl⟩) hl
  have hi0 : hi 0=0 := by simpa only [hzero] using h.leftInvOn (show (0:ℝ) ∈ Icc 0 l from ⟨le_rfl,hl.le⟩)
  have hiend : hi (χ l)=l := h.leftInvOn ⟨hl.le,le_rfl⟩
  have hb := inverseRadius_y3Norm_bound hα hl hρ hρ1 hc h hi0 hiend hcap hf
  have hcanonical := (gtCtRs_coneChart hdev hl hS hv).2.2.2.2
  have heq : EqOn (coneDatum r φ u l) (f ∘ hi) (Icc 0 (χ l)) := by
    intro x hx
    rw [← himage] at hx
    obtain ⟨v,hv',rfl⟩ := hx
    exact (hcanonical _ ⟨by linarith [hv'.1],by linarith [hv'.2]⟩).trans
      (congrArg f (h.leftInvOn hv')).symm
  have hY : MemY3 α (χ l) (coneDatum r φ u l) := by
    refine ⟨hb.1.1.congr heq,?_⟩
    apply hb.1.2.mono
    rintro q ⟨x,y,hx,hxl,hy,hyl,hxy,hsmall,rfl⟩
    refine ⟨x,y,hx,hxl,hy,hyl,hxy,hsmall,?_⟩
    rw [iteratedDerivWithin_congr heq ⟨hx.le,hxl⟩,iteratedDerivWithin_congr heq ⟨hy,hyl⟩]
  exact ⟨hY,by rw [y3Norm_congr heq]; exact hb.2⟩

end CriticalCollapse.Upg277
