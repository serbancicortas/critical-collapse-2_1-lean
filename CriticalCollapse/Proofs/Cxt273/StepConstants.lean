module

public import CriticalCollapse.Proofs.Pers270.Closed
public import CriticalCollapse.Proofs.Rho260.C3Constants
public import CriticalCollapse.Proofs.Rs264.Cone

@[expose] public section
namespace CriticalCollapse.Cxt273
open Set CentreExt YClass Rho260

/-- Graph node C3-UPG#step0-constants: the supremum in the corrected gauge factor is
positive and at most one half on the closed triangle, so its factor is one. -/
theorem c3Upg_triangleGaugeFactor {Λ R a : ℝ} {d : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hdev : IsDevelopment 2 Λ R d D Ω r φ) (hΛ : Λ < 0)
    (ha : 0 ≤ a) (hD : centreTriangle 0 a ⊆ D)
    (hv : ∀ p ∈ centreTriangle 0 a, 0 < partialV D r p) :
    0 < sSup ((partialV D r) '' centreTriangle 0 a) ∧
    sSup ((partialV D r) '' centreTriangle 0 a) ≤ 1/2 ∧
    min 1 (2*sSup ((partialV D r) '' centreTriangle 0 a))⁻¹ = 1 := by
  let S := (partialV D r) '' centreTriangle 0 a
  have hzero : (0,0) ∈ centreTriangle 0 a := ⟨le_rfl,le_rfl,ha⟩
  have hne : S.Nonempty := ⟨_,_,hzero,rfl⟩
  have hb : BddAbove S := ⟨1/2,by
    rintro _ ⟨p,hp,rfl⟩
    exact BpMon4.gt08_dvRadiusHalf hdev hΛ (hD hp)⟩
  have hs : sSup S ≤ 1/2 := csSup_le hne (by
    rintro _ ⟨p,hp,rfl⟩
    exact BpMon4.gt08_dvRadiusHalf hdev hΛ (hD hp))
  have hs0 : 0 < sSup S := (hv _ hzero).trans_le
    (le_csSup hb ⟨_,hzero,rfl⟩)
  refine ⟨hs0,hs,?_⟩
  have hp : 0 < 2*sSup S := by positivity
  have hi : 0 < (2*sSup S)⁻¹ := inv_pos.mpr hp
  have he := mul_inv_cancel₀ hp.ne'
  exact min_eq_left (by nlinarith : 1 ≤ (2*sSup S)⁻¹)

/-- Graph node C3-UPG#step0-constants (854; rho-free reading):
closed-triangle persistence supplies the common induced area-radius cap;
M2 is the maximum of this cap and the original second-order norm.
The free third-order radius, gauge factor, step and overlap are exactly
the source choices. They precede every restart and third-order norm. -/
theorem c3Upg_step0Constants {Λ α R a : ℝ} {d : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (hα : 1/2 < α ∧ α < 1)
    (hd : MemY3 α R d) (hdev : IsDevelopment 2 Λ R d D Ω r φ)
    (ha : 0 < a) (haR : a ≤ 2*R) (hD : centreTriangle 0 a ⊆ D)
    (hv : ∀ p ∈ centreTriangle 0 a, 0 < partialV D r p) :
    ∃ C_P : ℝ, 0 ≤ C_P ∧
      let M2 := max (yNorm α R d) C_P
      let v2 := rhoC3V0 Λ α M2
      let c_g := min 1 (2*sSup ((partialV D r) '' centreTriangle 0 a))⁻¹
      let l0 := c_g*v2
      let eta := l0/4
      yNorm α R d ≤ M2 ∧ C_P ≤ M2 ∧ 0 ≤ M2 ∧
      0 < v2 ∧ c_g = 1 ∧ 0 < l0 ∧ 0 < eta ∧
      (∀ u ∈ Ico 0 a, ∃ F : ℝ → ℝ,
        MemY α (r (u,a)) F ∧ yNorm α (r (u,a)) F ≤ C_P ∧
          ∀ v ∈ Icc u a, φ (u,v) = F (r (u,v))) := by
  have hd2 : MemY α R d := gtCtY1_c3_mem hd.1 α hα.2
  obtain ⟨C,hC,_,hdata,_⟩ := Pers270.ctxPersCt hΛ hα ha haR hdev hd2 hD hv
  refine ⟨C,hC,?_⟩
  dsimp only
  have hM : 0 ≤ max (yNorm α R d) C := hC.trans (le_max_right _ _)
  have hwidth := (rhoC3_constants_pos (Λ := Λ) (ρ := R) hα hM hdev.1).2.2.2.1
  have hcg := (c3Upg_triangleGaugeFactor hdev hΛ ha.le hD hv).2.2
  refine ⟨le_max_left _ _,le_max_right _ _,hM,hwidth,hcg,?_,?_,?_⟩
  · rw [hcg,one_mul]; exact hwidth
  · rw [hcg,one_mul]; positivity
  · intro u hu
    exact (hdata u hu).2.2

end CriticalCollapse.Cxt273
