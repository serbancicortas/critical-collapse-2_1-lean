module

public import CriticalCollapse.Proofs.Model2.GT33Cone
public import CriticalCollapse.Proofs.BpMon4.GT08
public import CriticalCollapse.Proofs.Rho260.GTMain
public import CriticalCollapse.Proofs.YClass.YRestrict

@[expose] public section
namespace CriticalCollapse.Rs264
open Set DoubleNull YClass CentreExt Rho254

/-- Corrected restart gauge factor, (F-6 L.948–952):
the reciprocal of twice the supremum of the outgoing expansion, capped at one. -/
noncomputable def gaugeFactor (D : Set (ℝ × ℝ)) (r : ℝ × ℝ → ℝ) (a l : ℝ) : ℝ :=
  min 1 (2 * sSup ((fun v => partialV D r (a,v)) '' Icc a (a+l)))⁻¹

/-- Induced area-radius datum at the restart segment,: phi_c(rho)=phi(a,v(rho)), with the inverse restricted to that segment. -/
noncomputable def coneDatum (r φ : ℝ × ℝ → ℝ) (a l : ℝ) : ℝ → ℝ :=
  fun ρ => φ (a,Function.invFunOn (fun v => r (a,v)) (Icc a (a+l)) ρ)

/-- Graph node GT-CT-RS: in the original model
gauge, the corrected supremum-based factor equals one. -/
theorem gtCtRs_gaugeFactor {Λ R a l : ℝ} {d : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hd : IsDevelopment 2 Λ R d D Ω r φ) (hΛ : Λ < 0) (hl : 0 < l)
    (hS : ∀ v ∈ Icc a (a+l), (a,v) ∈ D)
    (hpos : ∀ v ∈ Icc a (a+l), 0 < partialV D r (a,v)) :
    gaugeFactor D r a l = 1 := by
  let A := (fun v => partialV D r (a,v)) '' Icc a (a+l)
  have hne : A.Nonempty := ⟨_,a,⟨le_rfl,by linarith⟩,rfl⟩
  have hb : BddAbove A := ⟨1/2,by
    rintro _ ⟨v,hv,rfl⟩
    exact BpMon4.gt08_dvRadiusHalf hd hΛ (hS v hv)⟩
  have hs : sSup A ≤ 1/2 := csSup_le hne (by
    rintro _ ⟨v,hv,rfl⟩
    exact BpMon4.gt08_dvRadiusHalf hd hΛ (hS v hv))
  have hs0 : 0 < sSup A := (hpos a ⟨le_rfl,by linarith⟩).trans_le
    (le_csSup hb ⟨a,⟨le_rfl,by linarith⟩,rfl⟩)
  have hp : 0 < 2*sSup A := by positivity
  have hle : 1 ≤ (2*sSup A)⁻¹ := by
    have he := mul_inv_cancel₀ hp.ne'
    have hn : 0 < (2*sSup A)⁻¹ := inv_pos.mpr hp
    nlinarith
  exact min_eq_left hle

/-- Graph node GT-CT-RS (GT-33):
the actual outgoing radius gives the increasing C3 local model chart,
and the induced datum recovers the old scalar trace on the full segment. -/
theorem gtCtRs_coneChart {Λ R a l : ℝ} {d : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hd : IsDevelopment 2 Λ R d D Ω r φ) (hl : 0 < l)
    (hS : ∀ v ∈ Icc a (a+l), (a,v) ∈ D)
    (hpos : ∀ v ∈ Icc a (a+l), 0 < partialV D r (a,v)) :
    let h := fun v => 2*r (a,v)
    IsIncrDiffeoOn 3 h (Function.invFunOn h (Icc a (a+l)))
      (Icc a (a+l)) (h '' Icc a (a+l)) ∧
    h a = 0 ∧ 0 < r (a,a+l) ∧
    (∀ v ∈ Icc a (a+l), derivWithin h (Icc a (a+l)) v = 2*partialV D r (a,v)) ∧
    (∀ v ∈ Icc a (a+l), coneDatum r φ a l (r (a,v)) = φ (a,v)) := by
  dsimp only
  obtain ⟨hI,hder,_,_⟩ := Model2.gt33_coneGaugeMap (k := 2) (by linarith) hS
    hd.2.2.2.2.2.1.2.2.2.1 hpos
  have ha : a ∈ Icc a (a+l) := ⟨le_rfl,by linarith⟩
  have hb : a+l ∈ Icc a (a+l) := ⟨by linarith,le_rfl⟩
  have hr0 := (hd.2.2.2.2.2.2.1 (a,a) (hS a ha)).2.mpr rfl
  have hzero : 2*r (a,a) = 0 := by rw [hr0]; ring
  have hrpos : 0 < r (a,a+l) := by
    have hh := hI.strictMonoOn ha hb (by linarith : a < a+l)
    linarith
  have hrinj : InjOn (fun v => r (a,v)) (Icc a (a+l)) := by
    intro x hx y hy he
    apply hI.strictMonoOn.injOn hx hy
    exact congrArg (fun z : ℝ => 2*z) he
  exact ⟨hI,hzero,hrpos,hder,fun v hv => congrArg (fun t => φ (a,t))
    (hrinj.leftInvOn_invFunOn hv)⟩

/-- Graph node GT-CT-RS: the original-gauge
restart triangle maps inside MAIN's rho-capped local triangle, including
when the old cone radius exceeds one. -/
theorem gtCtRs_reach {Λ α M R a l : ℝ} {d : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hd : IsDevelopment 2 Λ R d D Ω r φ) (hΛ : Λ < 0)
    (hα : 1/2 < α ∧ α < 1) (hl : 0 < l)
    (hS : ∀ v ∈ Icc a (a+l), (a,v) ∈ D)
    (hpos : ∀ v ∈ Icc a (a+l), 0 < partialV D r (a,v))
    (hY : MemY α (r (a,a+l)) (coneDatum r φ a l))
    (hM : yNorm α (r (a,a+l)) (coneDatum r φ a l) ≤ M) :
    let c := gaugeFactor D r a l
    let l' := min l (c*v0 Λ α M)
    0 < l' ∧ l' ≤ l ∧
    2*r (a,a+l') ≤ vStar Λ α M (min 1 (r (a,a+l))) ∧
    0 < min 1 (r (a,a+l)) ∧
    MemY α (min 1 (r (a,a+l))) (coneDatum r φ a l) ∧
    yNorm α (min 1 (r (a,a+l))) (coneDatum r φ a l) ≤ M := by
  dsimp only
  rw [gtCtRs_gaugeFactor hd hΛ hl hS hpos,one_mul]
  have hc := gtCtRs_coneChart hd hl hS hpos
  dsimp only at hc
  have hρ := hc.2.2.1
  have hMn : 0 ≤ M := yNorm_nonneg.trans hM
  obtain ⟨hv0,hv01,_⟩ := Rho260.gtCtMainRhoExtension_coreRun_nonneg Λ α hΛ hα M hMn
  have hlen : 0 < min l (v0 Λ α M) := lt_min hl hv0
  have hb : a+min l (v0 Λ α M) ∈ Icc a (a+l) :=
    ⟨by linarith,by linarith [min_le_left l (v0 Λ α M)]⟩
  have hrflat := (BpMon4.gt08_radiusFlatBound hd hΛ (hS _ hb)).2
  have hrmono := hc.1.strictMonoOn.monotoneOn hb
    (show a+l ∈ Icc a (a+l) from ⟨by linarith,le_rfl⟩) hb.2
  have hρ0 : 0 < min 1 (r (a,a+l)) := lt_min one_pos hρ
  have hres := memY_restrict hY hρ0 (min_le_right _ _)
  refine ⟨hlen,min_le_left _ _,?_,hρ0,hres.1,hres.2.trans hM⟩
  unfold vStar
  apply le_min
  · linarith [min_le_right l (v0 Λ α M)]
  · rw [mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 2)]
    exact le_min (by linarith [min_le_right l (v0 Λ α M)]) hrmono

end CriticalCollapse.Rs264
