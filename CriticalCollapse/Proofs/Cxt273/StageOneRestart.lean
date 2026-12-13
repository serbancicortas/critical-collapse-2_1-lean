module

public import CriticalCollapse.Proofs.Rs264.Existence

@[expose] public section
namespace CriticalCollapse.Cxt273
open GtCt14 SmallSet2.Unique
open Set CentreExt YClass DoubleNull Rs264 Rho254 Rho260 Core239 Loc4

/-- Graph node GT-CT-CEXT#stage1, MAIN restart with its actual trace
: a segment shorter
than the free radius is covered completely. Its solution agrees with
the old development, and its centre-normalized trace lies in MAIN's
fixed C2,beta ball, independently of the segment length. The explicit
trace parameter is MAIN's inverse cone chart after the old cone chart. -/
theorem gtCtCext_stage1_restart {Λ R α M u l : ℝ} {d : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hdev : IsDevelopment 2 Λ R d D Ω r φ) (hΛ : Λ < 0)
    (hα : 1/2 < α ∧ α < 1) (hl : 0 < l) (hlv : l ≤ v0 Λ α M)
    (hS : ∀ v ∈ Icc u (u+l), (u,v) ∈ D)
    (hv : ∀ v ∈ Icc u (u+l), 0 < partialV D r (u,v))
    (hY : MemY α (r (u,u+l)) (coneDatum r φ u l))
    (hNorm : yNorm α (r (u,u+l)) (coneDatum r φ u l) ≤ M) :
    let δ := deltaStar Λ α (5/2*M)
    let K2 := Inv216.ballRadius α (5/2*M)
    ∃ (F : ℝ → ℝ) (X : Triple),
      F ∈ traceBall (α-1/2) δ K2 (coneDatum r φ u l 0) ∧
      X ∈ classUJ Λ F 0 δ ∧
      let H := fun s => 2*toNullField X.1 (0,s)
      let g := Function.invFunOn H (Icc 0 δ)
      IsIncrDiffeoOn 3 H g (Icc 0 δ) (H '' Icc 0 δ) ∧ H 0 = 0 ∧
      ∃ Ωn rn φn : ℝ × ℝ → ℝ,
        IsDoubleNullSolution 2 Λ (centreTriangle u (u+l)) Ωn rn φn ∧
        HasRegularCentreOn Λ (centreTriangle u (u+l)) centerLine Ωn rn ∧
        (∀ p ∈ D ∩ centreTriangle u (u+l), Ωn p = Ω p ∧ rn p = r p ∧ φn p = φ p) ∧
        (∀ t ∈ Icc u (u+l),
          g (2*r (u,t)) ∈ Icc 0 δ ∧ φn (t,t) = F (g (2*r (u,t)))) := by
  dsimp only
  let δ := deltaStar Λ α (5/2*M)
  let h := fun t => 2*r (u,t)
  let hi := Function.invFunOn h (Icc u (u+l))
  let ρ := min 1 (r (u,u+l))
  let V := vStar Λ α M ρ
  have hc := gtCtRs_coneChart hdev hl hS hv
  dsimp only at hc
  have hρ : 0 < ρ := lt_min one_pos hc.2.2.1
  have hres := memY_restrict hY hρ (min_le_right _ _)
  obtain ⟨_,hV,_,_,_,F,X,hF,hX,hreach,hbig,hmodel,_⟩ :=
    Rho260.gtCtMain Λ α hΛ hα M ρ (coneDatum r φ u l) hρ
      (min_le_left _ _) hres.1 (hres.2.trans hNorm)
  let H := fun s => 2*toNullField X.1 (0,s)
  let g := Function.invFunOn H (Icc 0 δ)
  let Ωm := fun p : ℝ × ℝ => Real.exp (toNullField X.2.1 (g p.1,g p.2)) /
    (derivWithin H (Icc 0 δ) (g p.1)*derivWithin H (Icc 0 δ) (g p.2))
  let rm := fun p : ℝ × ℝ => toNullField X.1 (g p.1,g p.2)
  let φm := fun p : ℝ × ℝ => toNullField X.2.2 (g p.1,g p.2)
  change IsDevelopment 2 Λ (V/2) (coneDatum r φ u l) (centreTriangle 0 V) Ωm rm φm at hmodel
  change F ∈ traceBall (α-1/2) δ (Inv216.ballRadius α (5/2*M)) (coneDatum r φ u l 0) at hF
  change X ∈ classUJ Λ F 0 δ at hX
  change v0 Λ α M ≤ H δ at hreach
  have hM : 0 ≤ M := yNorm_nonneg.trans hNorm
  have hδ : 0 < δ := deltaStar_nonnegData_pos hα (by positivity : 0 ≤ 5/2*M)
  have hcore := classUJ_isDoubleNullSolution hΛ hδ hX
  have hrc := classUJ_regularCentre hΛ hδ hX
  simp only [zero_add] at hcore hrc
  obtain ⟨_,_,hH,hH0,_,_,_,_⟩ := ctxVc_modelGauge hΛ hδ hcore hrc
  change IsIncrDiffeoOn 3 H g (Icc 0 δ) (H '' Icc 0 δ) at hH
  change H 0 = 0 at hH0
  have hHimage : H '' Icc 0 δ = Icc 0 (H δ) := by
    simpa only [hH0] using hH.contDiffOn.continuousOn.image_Icc_of_monotoneOn hδ.le hH.strictMonoOn.monotoneOn
  have hfull : h (u+l) ≤ V := by
    have hh := (gtCtRs_reach hdev hΛ hα hl hS hv hY hNorm).2.2.1
    rw [gtCtRs_gaugeFactor hdev hΛ hl hS hv,one_mul,min_eq_left hlv] at hh
    exact hh
  let Ωn := fun p : ℝ × ℝ => Ωm (h p.1,h p.2) *
    (derivWithin h (Icc u (u+l)) p.1*derivWithin h (Icc u (u+l)) p.2)
  let rn := fun p : ℝ × ℝ => rm (h p.1,h p.2)
  let φn := fun p : ℝ × ℝ => φm (h p.1,h p.2)
  have hpull := gtCtRs_pullback hc.1 (by linarith : u < u+l) le_rfl hc.2.1 hfull
    hmodel.2.2.2.2.2.1 (gtCtRs_regularCentre hmodel)
  have heq := gtCtRs_agreement hdev hl hS hv (by linarith : u < u+l) le_rfl hfull hmodel
  refine ⟨F,X,hF,hX,hH,hH0,Ωn,rn,φn,hpull.1,hpull.2,heq,?_⟩
  intro t ht
  have hht : h t ∈ H '' Icc 0 δ := by
    rw [hHimage]
    have hmono := hc.1.strictMonoOn.monotoneOn
    refine ⟨?_,?_⟩
    · have hh := hmono (show u ∈ Icc u (u+l) from ⟨le_rfl,by linarith⟩) ht ht.1
      change 2*r (u,u) ≤ 2*r (u,t) at hh
      rw [hc.2.1] at hh
      exact hh
    · have hh := hmono ht (show u+l ∈ Icc u (u+l) from ⟨by linarith,le_rfl⟩) ht.2
      exact hh.trans (hfull.trans (by unfold V vStar; exact (min_le_left _ _).trans hreach))
  have hg := hH.mapsTo_inv hht
  refine ⟨hg,?_⟩
  have hh := hX.2.2.2.2.2.2.2 (0,g (h t))
    ⟨⟨le_rfl,by linarith,by simpa using hg.1,by simpa using hg.2⟩,rfl⟩
  change toNullField X.2.2 (g (h t),g (h t)) = F (g (h t))
  simpa only [toNullField,Function.comp_apply,rhoTMap,sub_self,zero_div,add_self_div_two] using hh.2.2.2.2.1

end CriticalCollapse.Cxt273
