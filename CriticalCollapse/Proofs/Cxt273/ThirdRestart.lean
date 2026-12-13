module

public import CriticalCollapse.Proofs.Cxt273.UpgradeBase
public import CriticalCollapse.Proofs.Cxt273.PullbackTracked
public import CriticalCollapse.Proofs.YClass.Y3Restrict
public import CriticalCollapse.Proofs.Rs264.Agreement

@[expose] public section
namespace CriticalCollapse.Cxt273
open Set CentreExt YClass DoubleNull Loc4 Loc4b GtCt14 Core239 Rho260 Rs264
open SmallSet2.Unique ZClass
open scoped ENNReal

/-- Graph node C3-UPG#restart, comparison class:
a classical C3 development is a C2 development of the same datum,
with all geometric and initial clauses unchanged. -/
theorem development_three_to_two {Λ R : ℝ} {d : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hd : IsDevelopment 3 Λ R d D Ω r φ) : IsDevelopment 2 Λ R d D Ω r φ := by
  obtain ⟨hR,hD,ho,hpast,hinit,hs,hr,hcen,hdata⟩ := hd
  have hs2 : IsDoubleNullSolution 2 Λ D Ω r φ :=
    ⟨le_rfl,hs.2.1,hs.2.2.1.of_le (by norm_num),hs.2.2.2.1.of_le (by norm_num),
      hs.2.2.2.2.1.of_le (by norm_num),hs.2.2.2.2.2.1,hs.2.2.2.2.2.2⟩
  exact ⟨hR,hD,ho,hpast,hinit,hs2,hr,hcen,hdata⟩

/-- Graph node C3-UPG#restart: a finite Y3 restart datum with second-order
cap M, and the source C4/Holder cone chart, give the C3 restart and all
three finite tracked quantities on the exact capped triangle. Its length
is min(l,v_3^0(M)), independent of the third-order datum norm. -/
theorem c3Upg_restart {Λ α R M u l : ℝ} {d : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hdev : IsDevelopment 2 Λ R d D Ω r φ) (hΛ : Λ < 0)
    (hα : 1/2 < α ∧ α < 1) (hl : 0 < l)
    (hS : ∀ v ∈ Icc u (u+l), (u,v) ∈ D)
    (hv : ∀ v ∈ Icc u (u+l), 0 < partialV D r (u,v))
    (hY : MemY3 α (r (u,u+l)) (coneDatum r φ u l))
    (hNorm : yNorm α (r (u,u+l)) (coneDatum r φ u l) ≤ M)
    (hG4 : ContDiffOn ℝ 4 (fun v => 2*r (u,v)) (Icc u (u+l)))
    (hGH : holderSemi1 (α-1/2) (Icc u (u+l))
      (iteratedDerivWithin 4 (fun v => 2*r (u,v)) (Icc u (u+l))) < ⊤) :
    let l' := min l (rhoC3V0 Λ α M)
    0 < l' ∧ l' ≤ l ∧
    ∃ Ωn rn φn : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 3 Λ (centreTriangle u (u+l')) Ωn rn φn ∧
      HasRegularCentreOn Λ (centreTriangle u (u+l')) centerLine Ωn rn ∧
      (∀ p ∈ D ∩ centreTriangle u (u+l'), Ωn p = Ω p ∧ rn p = r p ∧ φn p = φ p) ∧
      c3xWeightedDerivativeSize 3 α (rhoTDomain (centreTriangle u (u+l'))) (pullbackRhoT φn) < ⊤ ∧
      c3xHolderDerivativeSize 4 (α-1/2) (rhoTDomain (centreTriangle u (u+l'))) (pullbackRhoT rn) < ⊤ ∧
      c3xHolderDerivativeSize 3 (α-1/2) (rhoTDomain (centreTriangle u (u+l')))
        (pullbackRhoT (fun p => Real.log (Ωn p))) < ⊤ := by
  dsimp only
  let G := fun v => 2*r (u,v)
  let Gi := Function.invFunOn G (Icc u (u+l))
  let ρ := r (u,u+l)
  let f := coneDatum r φ u l
  let V := rhoC3VStar Λ α M ρ
  let l' := min l (rhoC3V0 Λ α M)
  have hchart := gtCtRs_coneChart hdev hl hS hv
  have hρ : 0 < ρ := hchart.2.2.1
  have hM : 0 ≤ M := yNorm_nonneg.trans hNorm
  have hwidth := rhoC3_constants_pos (Λ := Λ) hα hM hρ
  have hlen : 0 < l' := lt_min hl hwidth.2.2.2.1
  have hle : l' ≤ l := min_le_left _ _
  have hV : 0 < V := hwidth.2.2.2.2.2
  have hVρ : V/2 ≤ ρ := by
    have hh : V ≤ 2*ρ := min_le_right _ _
    linarith
  have hVv0 : V ≤ rhoC3V0 Λ α M := min_le_left _ _
  have hG : IsIncrDiffeoOn 4 G Gi (Icc u (u+l)) (G '' Icc u (u+l)) :=
    Model2.isIncrDiffeoOn_of_contDiffOn_derivWithin_pos ordConnected_Icc
      (show (Icc u (u+l)).Nontrivial from ⟨u,⟨le_rfl,by linarith⟩,u+l,⟨by linarith,le_rfl⟩,by linarith⟩)
      hG4 (by norm_num) (fun v hv' => hchart.1.derivWithin_pos (by norm_num) hv')
  have hreach : G (u+l') ≤ V := by
    apply le_min
    · have hh := (BpMon4.gt08_radiusFlatBound hdev hΛ (hS (u+l') ⟨by linarith,by linarith⟩)).2
      have hlv := min_le_right l (rhoC3V0 Λ α M)
      dsimp only [G]
      dsimp only [l'] at hh
      linarith
    · have hh := hchart.1.strictMonoOn.monotoneOn
        (show u+l' ∈ Icc u (u+l) from ⟨by linarith,by linarith⟩)
        (show u+l ∈ Icc u (u+l) from ⟨by linarith,le_rfl⟩) (by linarith : u+l' ≤ u+l)
      exact hh
  obtain ⟨_,_,F,X,_,_,_,hmodel,_⟩ := B03265.c3CtMainRouteBanach Λ α M hΛ hα
    (y3Norm α ρ f) ρ f hρ hY hNorm le_rfl
  let H := fun s => 2*toNullField X.1 (0,s)
  let hi := Function.invFunOn H (Icc 0 (rhoC3Delta Λ α M ρ))
  let rm := fun p : ℝ × ℝ => toNullField X.1 (hi p.1,hi p.2)
  let φm := fun p : ℝ × ℝ => toNullField X.2.2 (hi p.1,hi p.2)
  let Ωm := fun p : ℝ × ℝ => Real.exp (toNullField X.2.1 (hi p.1,hi p.2)) /
    (derivWithin H (Icc 0 (rhoC3Delta Λ α M ρ)) (hi p.1)*
      derivWithin H (Icc 0 (rhoC3Delta Λ α M ρ)) (hi p.2))
  change IsDevelopment 3 Λ (V/2) f (centreTriangle 0 V) Ωm rm φm at hmodel
  have hmodel2 := development_three_to_two hmodel
  have hy3 := (memY3_restrict hY (by linarith : 0 < V/2) hVρ).1
  have hy2 := memY_restrict (gtCtY1_c3_mem hY.1 α hα.2) (by linarith : 0 < V/2) hVρ
  obtain ⟨_,_,_,hp,hr,hw⟩ := (c3Upg_base Λ α (V/2) M hΛ hα (by linarith) hM).2
    f hy3 (hy2.2.trans hNorm) (centreTriangle 0 V) Ωm rm φm hmodel2 V hV (by linarith) Subset.rfl
  rw [min_eq_left hVv0] at hp hr hw
  have hpull := pullback_tracked hα (by linarith : u < u+l') (by linarith : u+l' ≤ u+l)
    hG hchart.2.1 hreach hGH hmodel.2.2.2.2.2.1 (gtCtRs_regularCentre hmodel) hp hr hw
  have heq := gtCtRs_agreement hdev hl hS hv (by linarith : u < u+l')
    (by linarith : u+l' ≤ u+l) hreach hmodel2
  exact ⟨hlen,hle,_,_,_,hpull.1,hpull.2.1,heq,hpull.2.2⟩

end CriticalCollapse.Cxt273
