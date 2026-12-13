module

public import CriticalCollapse.Proofs.Cxt273.RestartDatum
public import CriticalCollapse.Proofs.Cxt273.RestartGauge
public import CriticalCollapse.Proofs.Cxt273.ThirdRestart
public import CriticalCollapse.Proofs.Cxt273.FarRectangle
public import CriticalCollapse.Proofs.Cxt273.Cover

@[expose] public section
namespace CriticalCollapse.Cxt273
open Set CentreExt DoubleNull Loc4b YClass CextO3 ZClass Rho260
open scoped ENNReal

/-- Graph node C3-UPG, full source induction step:
one fixed second-order cap works for every old triangle. The far
rectangle, area datum, fourth gauge jet, C3 restart and three-piece
tracked gluing are all produced from that old triangle. -/
theorem c3Upg_step {Λ α R a : ℝ} {d : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (hα : 1/2 < α ∧ α < 1) (ha : 0 < a) (haR : a ≤ 2*R)
    (hdev : IsDevelopment 2 Λ R d D Ω r φ) (hd : MemY3 α R d)
    (hD : centreTriangle 0 a ⊆ D) (hv : ∀ p ∈ centreTriangle 0 a, 0 < partialV D r p) :
    ∃ C_P : ℝ, 0 ≤ C_P ∧
      let M2 := max (yNorm α R d) C_P
      let l0 := rhoC3V0 Λ α M2
      let eta := l0/4
      ∀ τ : ℝ, eta ≤ τ → τ < a →
        ContDiffOn ℝ 3 Ω (centreTriangle 0 τ) →
        ContDiffOn ℝ 4 r (centreTriangle 0 τ) →
        ContDiffOn ℝ 3 φ (centreTriangle 0 τ) →
        c3xWeightedDerivativeSize 3 α (rhoTDomain (centreTriangle 0 τ)) (pullbackRhoT φ) < ⊤ →
        c3xHolderDerivativeSize 4 (α-1/2) (rhoTDomain (centreTriangle 0 τ)) (pullbackRhoT r) < ⊤ →
        c3xHolderDerivativeSize 3 (α-1/2) (rhoTDomain (centreTriangle 0 τ))
          (pullbackRhoT (fun p => Real.log (Ω p))) < ⊤ →
        let tnext := min a (τ+3*l0/4)
        ContDiffOn ℝ 3 Ω (centreTriangle 0 tnext) ∧
        ContDiffOn ℝ 4 r (centreTriangle 0 tnext) ∧
        ContDiffOn ℝ 3 φ (centreTriangle 0 tnext) ∧
        c3xWeightedDerivativeSize 3 α (rhoTDomain (centreTriangle 0 tnext)) (pullbackRhoT φ) < ⊤ ∧
        c3xHolderDerivativeSize 4 (α-1/2) (rhoTDomain (centreTriangle 0 tnext)) (pullbackRhoT r) < ⊤ ∧
        c3xHolderDerivativeSize 3 (α-1/2) (rhoTDomain (centreTriangle 0 tnext))
          (pullbackRhoT (fun p => Real.log (Ω p))) < ⊤ := by
  obtain ⟨CP,hCP,hdata⟩ := c3Upg_restartDatum hΛ hα ha haR hdev hd hD hv
  refine ⟨CP,hCP,?_⟩
  dsimp only
  let M2 := max (yNorm α R d) CP
  let l0 := rhoC3V0 Λ α M2
  let eta := l0/4
  have hM : 0 ≤ M2 := hCP.trans (le_max_right _ _)
  have hl0 : 0 < l0 := (rhoC3_constants_pos (Λ := Λ) hα hM hdev.1).2.2.2.1
  have hη : 0 < eta := by dsimp [eta]; positivity
  intro τ hητ hτa ho hr hp hwp hhr hhw
  change eta ≤ τ at hητ
  let u := τ-eta
  let t := min a (u+2*l0)
  let ell := t-u
  let tnext := min a (τ+3*l0/4)
  let Q := c3RestartFar a τ eta l0
  let B := c3RestartFarCap a τ eta l0
  let T := centreTriangle u tnext
  have hu0 : 0 ≤ u := by dsimp [u]; linarith only [hητ]
  have hτ : 0 < τ := hη.trans_le hητ
  have ht : τ < t := by dsimp [t,u]; apply lt_min hτa; dsimp [eta] at *; linarith
  have hnext : τ < tnext := lt_min hτa (by linarith only [hl0])
  have hell : 0 < ell := by dsimp [ell,u]; linarith only [ht,hη]
  have hendS : u+ell=t := by dsimp [ell]; ring
  have hend : u+min ell l0=tnext := by
    dsimp [ell,t,tnext,u,eta]
    simp only [min_def]
    split_ifs <;> linarith
  have hS : ∀ v ∈ Icc u (u+ell), (u,v) ∈ D := by
    intro v hv'
    apply hD
    refine ⟨by dsimp [u]; linarith only [hητ],hv'.1,?_⟩
    rw [hendS] at hv'
    exact hv'.2.trans (min_le_left _ _)
  have hpos : ∀ v ∈ Icc u (u+ell), 0 < partialV D r (u,v) := by
    intro v hv'
    apply hv
    refine ⟨by dsimp [u]; linarith only [hητ],hv'.1,?_⟩
    rw [hendS] at hv'
    exact hv'.2.trans (min_le_left _ _)
  obtain ⟨hf,hfp,hfr,hfw⟩ := c3Upg_farRectangle hdev hd hα hD haR hτa hη hητ rfl
    ⟨ho,hr,hp⟩ hwp hhr hhw
  have hY := hdata τ hητ hτa hp hr hwp hf.2.2.2.2.1 hf.2.2.2.1 hfp
  have hg := c3Upg_restartGauge hα.1 hτa hη hητ rfl hr hf.2.2.2.1 hhr hfr
  have hG4 : ContDiffOn ℝ 4 (fun v => 2*r (u,v)) (Icc u (u+ell)) := by
    simpa only [hendS] using hg.1
  have hGH : holderSemi1 (α-1/2) (Icc u (u+ell))
      (iteratedDerivWithin 4 (fun v => 2*r (u,v)) (Icc u (u+ell))) < ⊤ := by
    simpa only [hendS] using hg.2
  obtain ⟨_,_,Ωn,rn,φn,hs,_,he,hpn,hrn,hwn⟩ := c3Upg_restart hdev hΛ hα hell hS hpos hY.1 hY.2 hG4 hGH
  change IsDoubleNullSolution 3 Λ (centreTriangle u (u+min ell l0)) Ωn rn φn at hs
  change (∀ p ∈ D ∩ centreTriangle u (u+min ell l0), Ωn p=Ω p ∧ rn p=r p ∧ φn p=φ p) at he
  change c3xWeightedDerivativeSize 3 α (rhoTDomain (centreTriangle u (u+min ell l0))) (pullbackRhoT φn) < ⊤ at hpn
  change c3xHolderDerivativeSize 4 (α-1/2) (rhoTDomain (centreTriangle u (u+min ell l0))) (pullbackRhoT rn) < ⊤ at hrn
  change c3xHolderDerivativeSize 3 (α-1/2) (rhoTDomain (centreTriangle u (u+min ell l0)))
    (pullbackRhoT (fun p => Real.log (Ωn p))) < ⊤ at hwn
  rw [hend] at hs he hpn hrn hwn
  have hTD : T ⊆ D := by
    intro p hpt
    exact hD ⟨hu0.trans hpt.1,hpt.2.1,
      hpt.2.2.trans (min_le_left _ _)⟩
  have heo : EqOn Ω Ωn T := fun p hp' => (he p ⟨hTD hp',hp'⟩).1.symm
  have her : EqOn r rn T := fun p hp' => (he p ⟨hTD hp',hp'⟩).2.1.symm
  have hep : EqOn φ φn T := fun p hp' => (he p ⟨hTD hp',hp'⟩).2.2.symm
  have hew : EqOn (fun p => Real.log (Ω p)) (fun p => Real.log (Ωn p)) T :=
    fun p hp' => congrArg Real.log (heo hp')
  have hT : UniqueDiffOn ℝ T := uniqueDiffOn_centreTriangle (by dsimp [u]; linarith only [hnext,hη])
  have hQ : UniqueDiffOn ℝ Q := (uniqueDiffOn_Icc (by linarith only [hητ,hη] : 0 < τ-eta+eta/4)).prod
    (uniqueDiffOn_Icc (by linarith only [ht,hη] : τ-eta/2 < t))
  have hB : UniqueDiffOn ℝ B := by
    dsimp [B]
    rw [c3RestartFarCap_eq_rectangle hη.le rfl]
    exact (uniqueDiffOn_Icc (by linarith only [hητ,hη])).prod (uniqueDiffOn_Icc (by linarith only [hnext,hη]))
  have hBQ : B ⊆ Q := fun _ hp' => hp'.1
  have hBQt : rhoTDomain B ⊆ rhoTDomain Q := fun _ hp' => hBQ hp'
  have hQN : ∀ p ∈ Q, Ω p ≠ 0 := fun p hp' =>
    (hdev.2.2.2.2.2.1.2.2.2.2.2.1 p (c3RestartFar_subset_development hD hη.le hp')).ne'
  have hON : ∀ p ∈ centreTriangle 0 τ, Ω p ≠ 0 := fun p hp' =>
    (hdev.2.2.2.2.2.1.2.2.2.2.2.1 p (hD ⟨hp'.1,hp'.2.1,hp'.2.2.trans hτa.le⟩)).ne'
  have hωn : ContDiffOn ℝ 3 (fun p => Real.log (Ωn p)) T := hs.2.2.1.log
    (fun p hp' => (hs.2.2.2.2.2.1 p hp').ne')
  have hTp : c3xWeightedDerivativeSize 3 α (rhoTDomain T) (pullbackRhoT φ) < ⊤ :=
    (weightedSize_mono_congr Subset.rfl (uniqueDiffOn_rhoTDomain hT) (uniqueDiffOn_rhoTDomain hT)
      (contDiffOn_pullbackRhoT hs.2.2.2.2.1) (fun q hq => hep hq)).trans_lt hpn
  have hTr : c3xHolderDerivativeSize 4 (α-1/2) (rhoTDomain T) (pullbackRhoT r) < ⊤ :=
    (holderSize_mono_congr Subset.rfl (uniqueDiffOn_rhoTDomain hT) (uniqueDiffOn_rhoTDomain hT)
      (contDiffOn_pullbackRhoT hs.2.2.2.1) (fun q hq => her hq)).trans_lt hrn
  have hTw : c3xHolderDerivativeSize 3 (α-1/2) (rhoTDomain T)
      (pullbackRhoT (fun p => Real.log (Ω p))) < ⊤ :=
    (holderSize_mono_congr Subset.rfl (uniqueDiffOn_rhoTDomain hT) (uniqueDiffOn_rhoTDomain hT)
      (contDiffOn_pullbackRhoT hωn) (fun q hq => hew hq)).trans_lt hwn
  have hBpH : c3xHolderDerivativeSize 3 α (rhoTDomain B) (pullbackRhoT φ) < ⊤ :=
    (holderSize_mono_congr hBQt (uniqueDiffOn_rhoTDomain hB) (uniqueDiffOn_rhoTDomain hQ)
      (contDiffOn_pullbackRhoT hf.2.2.2.2.1) (fun _ _ => rfl)).trans_lt hfp
  have hBcpt : IsCompact B := (isCompact_Icc.prod isCompact_Icc).inter_right (centreTriangle_isClosed _ _)
  have hBp := weightedSize_of_holder_finite (GC3.rhoTDomain_compact hBcpt) hBpH
  have hBr : c3xHolderDerivativeSize 4 (α-1/2) (rhoTDomain B) (pullbackRhoT r) < ⊤ :=
    (holderSize_mono_congr hBQt (uniqueDiffOn_rhoTDomain hB) (uniqueDiffOn_rhoTDomain hQ)
      (contDiffOn_pullbackRhoT hf.2.2.2.1) (fun _ _ => rfl)).trans_lt hfr
  have hBw : c3xHolderDerivativeSize 3 (α-1/2) (rhoTDomain B)
      (pullbackRhoT (fun p => Real.log (Ω p))) < ⊤ :=
    (holderSize_mono_congr hBQt (uniqueDiffOn_rhoTDomain hB) (uniqueDiffOn_rhoTDomain hQ)
      (contDiffOn_pullbackRhoT (hf.2.2.1.log hQN)) (fun _ _ => rfl)).trans_lt hfw
  have hTo := hs.2.2.1.congr heo
  have hTrr := hs.2.2.2.1.congr her
  have hTpp := hs.2.2.2.2.1.congr hep
  have hTww := hωn.congr hew
  have hBo := hf.2.2.1.mono hBQ
  have hBrr := hf.2.2.2.1.mono hBQ
  have hBpp := hf.2.2.2.2.1.mono hBQ
  have hBww := (hf.2.2.1.log hQN).mono hBQ
  have hfields := c3Upg_pasteFields hτa hη rfl hητ ⟨ho,hr,hp⟩ ⟨hBo,hBrr,hBpp⟩ ⟨hTo,hTrr,hTpp⟩
  exact ⟨hfields.1,hfields.2.1,hfields.2.2,
    c3Upg_cover_weighted_finite hα.1 hτa hη rfl hητ hp hBpp hTpp hwp hBp hTp,
    c3Upg_cover_holder_finite (by linarith only [hα.1]) hτa hη rfl hητ hr hBrr hTrr hhr hBr hTr,
    c3Upg_cover_holder_finite (by linarith only [hα.1]) hτa hη rfl hητ (ho.log hON) hBww hTww hhw hBw hTw⟩

end CriticalCollapse.Cxt273
