module

public import CriticalCollapse.Proofs.B0ChainB.PaperChart
public import CriticalCollapse.Proofs.Ode3.BNC0902CenterJets
public import CriticalCollapse.Proofs.Calc.PartialCalc
public import CriticalCollapse.Proofs.Elem.B0Par
public import CriticalCollapse.Section2.HasCenterData
public import CriticalCollapse.Section3.PhiCenterLog

@[expose] public section
namespace CriticalCollapse.RrChainC

open Set B0 B0x287 Elem

/-- RR-64-B-W (B0-SOL, BRANCH-ZERO §§386–390, 408–422).
The whole-cone solution contract determines its centre normalization in
the physical chart. The normalized radius derivative and the mass give
the unit lapse. Raychaudhuri then fixes its two first derivatives. -/
theorem rr64bW_centerDataFromB0Sol {n : ℕ} (hn : 4 ≤ n) {Λ uIn V0 : ℝ}
    {Ω r φ : ℝ × ℝ → ℝ} (hΛ : Λ < 0) (huIn : uIn < 0) (hV0 : 0 < V0)
    (hB0Sol :
      IsDoubleNullSolution 3 Λ (b0P n uIn V0) Ω r φ ∧
      (∀ k : ℕ,
        ContDiffOn ℝ k (paperLapse n Ω) (b0D uIn) ∧
        ContDiffOn ℝ k (fun p => r (toUV n p)) (b0D uIn) ∧
        ContDiffOn ℝ k (fun p => φ (toUV n p)) (b0D uIn)) ∧
      ∀ u ∈ Ico uIn 0,
        r (u, b0VGamma n u) = 0 ∧
        hawkingMass Λ (b0P n uIn V0) Ω r (u, b0VGamma n u) = 0 ∧
        φ (u, b0VGamma n u) = -b0c n * Real.log (-u) ∧
        partialV (b0P n uIn V0) r (u, b0VGamma n u) /
          (2 * (n : ℝ) * |b0VGamma n u| ^ (2 * (n : ℝ) - 1)) = 1 / 2) :
    HasCenterData (b0D uIn) (phiCenterLog (b0c n)) (paperLapse n Ω)
      (fun p => r (toUV n p)) (fun p => φ (toUV n p)) := by
  let D := b0D uIn
  let P := b0P n uIn V0
  let R := r ∘ toUV n
  let Φ := φ ∘ toUV n
  let L := paperLapse n Ω
  let γ := phiCenterLog (b0c n)
  obtain ⟨hSol,hV⟩ := B0ChainB.paperChart_solutionAndPartialV hn huIn hV0 hB0Sol.1
  change IsDoubleNullSolution 3 Λ D L R Φ at hSol
  have hMono := B0ChainB.b0Mono_fromSolution_of_inputs hn hΛ huIn hV0 hB0Sol
  have hD := hSol.2.1
  have hRad := hSol.2.2.2.1
  have hDiagSet : {t : ℝ | ((t,t) : ℝ × ℝ) ∈ D} = Ico uIn 0 := by
    ext t
    simp [D,b0D]
  have hDiag t (ht : ((t,t) : ℝ × ℝ) ∈ D) :
      UniqueDiffWithinAt ℝ {s : ℝ | ((s,s) : ℝ × ℝ) ∈ D} t := by
    rw [hDiagSet]
    exact uniqueDiffOn_Ico uIn 0 t ⟨ht.1,ht.2.2⟩
  have hrCenter t (ht : ((t,t) : ℝ × ℝ) ∈ D) : R (t,t) = 0 :=
    (hB0Sol.2.2 t ⟨ht.1,ht.2.2⟩).1
  have hRv t (ht : ((t,t) : ℝ × ℝ) ∈ D) : partialV D R (t,t) = 1/2 := by
    exact (hV (t,t) ht).trans (hB0Sol.2.2 t ⟨ht.1,ht.2.2⟩).2.2.2
  have hRu t (ht : ((t,t) : ℝ × ℝ) ∈ D) : partialU D R (t,t) = -(1/2) := by
    have h := Ode3.partialU_add_partialV_eq_zero_of_const_on_diagonal
      (hRad.differentiableOn (by norm_num) _ ht) hrCenter (hDiag t ht) (hD _ ht) ht
    linarith only [h,hRv t ht]
  have hZero p (hp : p ∈ D) : R p = 0 ↔ p ∈ centerLine := by
    constructor
    · intro h
      have hm := (hMono p hp).2.2
      change p.1 = p.2
      change R p = 0 at h
      change (p.2-p.1)/2 ≤ R p at hm
      linarith only [hp.2.1,h,hm]
    · rcases p with ⟨u,v⟩
      intro hv
      change u = v at hv
      subst v
      exact hrCenter u hp
  have hNorm : Model2.IsCenterNormalized D R := by
    refine ⟨?_,hRv⟩
    ext p
    exact ⟨fun h => ⟨h.1,(hZero p h.1).mp h.2⟩,fun h => ⟨h.1,(hZero p h.1).mpr h.2⟩⟩
  refine ⟨fun p hp => ⟨(by
      change 0 ≤ R p
      calc
        0 ≤ (p.2-p.1)/2 := by linarith only [hp.2.1]
        _ ≤ R p := (hMono p hp).2.2),hZero p hp⟩,?_⟩
  rintro ⟨t,v⟩ hp heq
  change t = v at heq
  subst v
  have ht : t ∈ Ico uIn 0 := ⟨hp.1,hp.2.2⟩
  have hPt : toUV n (t,t) ∈ P :=
    ⟨ht.1,ht.2,le_rfl,(b0Vchart_neg ht.2).le.trans hV0.le⟩
  have hToD : MapsTo (toUV n) D P := by
    intro q hq
    have hm : toUV n q ∈ toUV n '' b0D uIn := mem_image_of_mem _ hq
    rw [toUV_image_b0D (show 1 ≤ n by omega)] at hm
    exact ⟨hm.1,hm.2.1,hm.2.2.1,hm.2.2.2.le.trans hV0.le⟩
  have hToDer := (hasFDerivAt_fst (𝕜 := ℝ) (p := (t,t))).prodMk
    (((CovRootA.centreChartJacobian hn ht.2).2.1.hasFDerivAt).comp _
      (hasFDerivAt_snd (𝕜 := ℝ) (p := (t,t))))
  change HasFDerivAt (toUV n) _ (t,t) at hToDer
  have hRaw := hB0Sol.1.2.2.2.1.differentiableOn (by norm_num) _ hPt
  have hComp := hRaw.hasFDerivWithinAt.comp (t,t) hToDer.hasFDerivWithinAt hToD
  have hUchart : partialU D R (t,t) = partialU P r (toUV n (t,t)) := by
    rw [DoubleNull.partialU_eq_of_hasFDerivWithinAt hComp (hD _ hp)]
    simp [partialU,P]
  have ⟨hr0,hMass,hScalar,hVchart⟩ := hB0Sol.2.2 t ht
  let J := 2*(n:ℝ)*|b0VGamma n t|^(2*(n:ℝ)-1)
  have hJ := (CovRootA.centreChartJacobian hn ht.2).1
  change 0 < J at hJ
  have hRV : partialV P r (toUV n (t,t)) = J/2 := by
    change partialV P r (toUV n (t,t))/J = 1/2 at hVchart
    rw [div_eq_iff hJ.ne'] at hVchart
    linarith only [hVchart]
  have hLpos : 0 < Ω (toUV n (t,t)) := hB0Sol.1.2.2.2.2.2.1 _ hPt
  have hLcenter : L (t,t) = 1 := by
    change Ω (toUV n (t,t))/J = 1
    change hawkingMass Λ P Ω r (toUV n (t,t)) = 0 at hMass
    change r (toUV n (t,t)) = 0 at hr0
    rw [hawkingMass,← hUchart,hRu t hp,hRV,hr0] at hMass
    field_simp [hLpos.ne'] at hMass
    exact (div_eq_iff hJ.ne').2 (by nlinarith only [hMass])
  have hInterior : (interior D).Nonempty := ⟨(uIn/2,uIn/4),by
    apply interior_maximal (t := {p : ℝ × ℝ | uIn < p.1 ∧ p.1 < p.2 ∧ p.2 < 0})
    · exact fun p h => ⟨h.1.le,h.2.1.le,h.2.2⟩
    · exact (isOpen_lt continuous_const continuous_fst).inter
        ((isOpen_lt continuous_fst continuous_snd).inter (isOpen_lt continuous_snd continuous_const))
    · exact ⟨by linarith,by linarith,by linarith⟩⟩
  have hClosure : (t,t) ∈ closure (interior D) := by
    rw [(convex_b0D uIn).closure_interior_eq_closure_of_nonempty_interior hInterior]
    exact subset_closure hp
  obtain ⟨hRuu,hRvv⟩ := Ode3.bnc0902_regular_centre_radius_second_jets
    (by norm_num) hSol hNorm hDiag hClosure hp
  have hFields := hSol.2.2.2.2.2.2 (t,t) hp
  have hLreg : ContDiffOn ℝ 3 L D := hSol.2.2.1
  have hLi := hLreg.inv (fun p hp => (hSol.2.2.2.2.2.1 p hp).ne')
  have hLd := hLreg.differentiableOn (by norm_num) (t,t) hp
  have hLid := hLi.differentiableOn (by norm_num) (t,t) hp
  have hU := DoubleNull.partialU_mul (hD _ hp) hLid
    ((DoubleNull.contDiffOn_partialU (n := 3) hRad hD).differentiableOn (by norm_num) _ hp)
  have hV' := DoubleNull.partialV_mul (hD _ hp) hLid
    ((DoubleNull.contDiffOn_partialV (n := 3) hRad hD).differentiableOn (by norm_num) _ hp)
  have hLu : partialU D L (t,t) = 0 := by
    have hRay := hFields.2.2.2.1
    change partialU D (fun q => L⁻¹ q * partialU D R q) (t,t) = _ at hRay
    rw [hU,hRuu,hRu t hp,hrCenter t hp] at hRay
    have hInv : partialU D L⁻¹ (t,t) = 0 := by
      simp only [mul_zero,add_zero,zero_mul,neg_zero] at hRay
      linarith only [hRay]
    have hProd := DoubleNull.partialU_mul (hD _ hp) hLd hLid
    rw [hLcenter,hInv] at hProd
    have hEq : EqOn (fun q => L q*L⁻¹ q) (fun _ => (1:ℝ)) D :=
      fun p hp => mul_inv_cancel₀ (hSol.2.2.2.2.2.1 p hp).ne'
    rw [DoubleNull.partialU_congr hEq hp] at hProd
    simp only [Pi.inv_apply,hLcenter,inv_one,mul_one,mul_zero,add_zero] at hProd
    simpa [partialU] using hProd.symm
  have hLv : partialV D L (t,t) = 0 := by
    have hRay := hFields.2.2.2.2
    change partialV D (fun q => L⁻¹ q * partialV D R q) (t,t) = _ at hRay
    rw [hV',hRvv,hRv t hp,hrCenter t hp] at hRay
    have hInv : partialV D L⁻¹ (t,t) = 0 := by
      simp only [mul_zero,add_zero,zero_mul,neg_zero] at hRay
      linarith only [hRay]
    have hProd := DoubleNull.partialV_mul (hD _ hp) hLd hLid
    rw [hLcenter,hInv] at hProd
    have hEq : EqOn (fun q => L q*L⁻¹ q) (fun _ => (1:ℝ)) D :=
      fun p hp => mul_inv_cancel₀ (hSol.2.2.2.2.2.1 p hp).ne'
    rw [DoubleNull.partialV_congr hEq hp] at hProd
    simp only [Pi.inv_apply,hLcenter,inv_one,mul_one,mul_zero,add_zero] at hProd
    simpa [partialV] using hProd.symm
  have hPhi : Φ (t,t) = γ t := hScalar
  have hPhiReg : ContDiffOn ℝ 3 Φ D := hSol.2.2.2.2.1
  have hPhiDiff := (hPhiReg.differentiableOn (by norm_num) _ hp).hasFDerivWithinAt
  let A := fderivWithin ℝ Φ D (t,t)
  have hTang : HasDerivWithinAt (fun x => Φ (x,x)) (A (1,1)) (Ico uIn 0) t :=
    hPhiDiff.comp_hasDerivWithinAt (f := fun x : ℝ => (x,x)) t
      (((hasDerivAt_id t).prodMk (hasDerivAt_id t)).hasDerivWithinAt)
      (fun s hs => ⟨hs.1,le_rfl,hs.2⟩)
  have hγdiff : DifferentiableAt ℝ γ t := by
    exact (((hasDerivAt_id t).neg.log (neg_ne_zero.mpr ht.2.ne)).const_mul
      (-b0c n)).differentiableAt
  have hTang' : HasDerivWithinAt (fun x => Φ (x,x)) (deriv γ t) (Ico uIn 0) t :=
    hγdiff.hasDerivAt.hasDerivWithinAt.congr (fun s hs => (hB0Sol.2.2 s hs).2.2.1) hPhi
  have hSum := (uniqueDiffOn_Ico uIn 0 t ht).eq_deriv _ hTang hTang'
  change A (1,1) = _ at hSum
  rw [CentreExt.clm_apply_pair,one_mul,one_mul] at hSum
  have hWave : partialU D Φ (t,t) = partialV D Φ (t,t) := by
    have h := hFields.1
    change 2*R (t,t)*_ = -(partialU D R (t,t)*partialV D Φ (t,t)) -
      partialV D R (t,t)*partialU D Φ (t,t) at h
    rw [hrCenter t hp,hRu t hp,hRv t hp] at h
    linarith only [h]
  change partialU D Φ (t,t) + partialV D Φ (t,t) = deriv γ t at hSum
  exact ⟨hRv t hp,hPhi,
    by change partialU D Φ (t,t) = deriv γ t / 2; linarith only [hSum,hWave],
    by change partialV D Φ (t,t) = deriv γ t / 2; linarith only [hSum,hWave],
    hLcenter,hLu,hLv⟩

end CriticalCollapse.RrChainC
