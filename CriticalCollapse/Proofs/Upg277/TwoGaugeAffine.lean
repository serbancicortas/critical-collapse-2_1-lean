module

public import CriticalCollapse.Proofs.Upg277.CentreSupTransport
public import CriticalCollapse.Proofs.Upg277.CentreTransport

@[expose] public section
namespace CriticalCollapse.Upg277
open Set CentreExt DoubleNull Loc4 Loc4b YClass ZClass GtCore148 Core239 Rho260
open GtCt14 Rho254 ReadyD179 C3xCont212 Cxt273 Loc4Tame157
open _root_.CriticalCollapse.Inv
open scoped ENNReal

/-- Graph node C3-UPG(iv), quantitative composition of both gauges
(619–622): the actual MAIN inverse chart is
fully instantiated, including all lower and top model tensors. A
second chart with the source scheduled low/affine caps then gives
one affine bound in the MAIN high size and original chart high size.
All four lifted logarithmic slope terms are retained. Domain and
second-chart conditions are explicit local transport inputs, not
additional hypotheses asserted at the C3-UPG root. -/
theorem c3Upg_twoGauge_affine (Λ α M c D K U E J : ℝ) (N : ℕ)
    (hΛ : Λ < 0) (hα : 1/2 < α ∧ α < 1) (hM : 0 ≤ M)
    (hc : 0 < c) (hD : 0 ≤ D)
    (hU : 0 ≤ U) (hE : 0 ≤ E) (hJ : 0 ≤ J) (hN : 2 ≤ c^2*(N:ℝ)) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (ρ P Q : ℝ) (d F : ℝ → ℝ) (X : Triple),
      0 < ρ → MemY3 α ρ d → yNorm α ρ d ≤ M →
      F ∈ traceBall (α-1/2) (rhoC3Delta Λ α M ρ) (Inv216.ballRadius α (cE*M)) (d 0) →
      ContDiffOn ℝ 3 F (Icc 0 (rhoC3Delta Λ α M ρ)) →
      BddAbove (holderSet (α-1/2) (rhoC3Delta Λ α M ρ)
        (iteratedDerivWithin 3 F (Icc 0 (rhoC3Delta Λ α M ρ)))) →
      X ∈ classUJ Λ F 0 (rhoC3Delta Λ α M ρ) →
      ContDiffOn ℝ 4 X.1 (deltaJ 0 (rhoC3Delta Λ α M ρ)) →
      ContDiffOn ℝ 3 X.2.1 (deltaJ 0 (rhoC3Delta Λ α M ρ)) →
      ContDiffOn ℝ 3 X.2.2 (deltaJ 0 (rhoC3Delta Λ α M ρ)) →
      zThree α (deltaJ 0 (rhoC3Delta Λ α M ρ)) X < ⊤ →
      topTripleNorm 3 (deltaJ 0 (rhoC3Delta Λ α M ρ)) X+
        (zThree α (deltaJ 0 (rhoC3Delta Λ α M ρ)) X).toReal ≤ P →
      0 ≤ Q → ∀ (S : Set (ℝ × ℝ)) (I I' : Set ℝ) (G Gi : ℝ → ℝ),
      let δ := rhoC3Delta Λ α M ρ
      let H := fun v => 2*X.1 (v/2,v/2)
      let g := Function.invFunOn H (Icc 0 δ)
      let Im := Icc 0 (H δ)
      let Sm := rhoTDomain (centreTriangle 0 (H δ))
      let rm := X.1 ∘ diagonalGaugeRhoT g
      let fm := X.2.2 ∘ diagonalGaugeRhoT g
      let wm := fun q => (X.2.1 ∘ diagonalGaugeRhoT g) q+
        (Real.log (derivWithin g Im (q.2-q.1))+Real.log (derivWithin g Im (q.2+q.1)))
      UniqueDiffOn ℝ S → Convex ℝ S → UniqueDiffOn ℝ I →
      IsIncrDiffeoOn 4 G Gi I I' →
      (∀ z ∈ I, c ≤ derivWithin G I z ∧ derivWithin G I z ≤ c⁻¹) →
      (∀ q ∈ S, q.2-q.1 ∈ I ∧ q.2+q.1 ∈ I) →
      (∀ q ∈ S, 0 ≤ q.1 ∧ q.1 ≤ D) →
      (∀ x ∈ S, ∀ y ∈ S, zDist x y ≤ D) → MapsTo (diagonalGaugeRhoT G) S Sm →
      (∀ j, 1 ≤ j → j ≤ 3 → ∀ z ∈ I, |iteratedDerivWithin j G I z| ≤ K) →
      (∀ z ∈ I, |iteratedDerivWithin 4 G I z| ≤ U*(1+Q)) →
      holderSemi1 (α-1/2) I (iteratedDerivWithin 4 G I) ≤ ENNReal.ofReal (E*(1+Q)) →
      ContDiffOn ℝ 3 (fun v => Real.log (derivWithin G I v)) I →
      holderSemi1 (α-1/2) I
        (iteratedDerivWithin 3 (fun v => Real.log (derivWithin G I v)) I) ≤ ENNReal.ofReal (J*(1+Q)) →
      c3xWeightedDerivativeSize 3 α S (fm ∘ diagonalGaugeRhoT G)+
      c3xHolderDerivativeSize 4 (α-1/2) S (rm ∘ diagonalGaugeRhoT G)+
      c3xHolderDerivativeSize 3 (α-1/2) S (fun q => (wm ∘ diagonalGaugeRhoT G) q+
        (Real.log (derivWithin G I (q.2-q.1))+Real.log (derivWithin G I (q.2+q.1)))) ≤
        ENNReal.ofReal (A*(1+P+Q)) := by
  obtain ⟨Bm,Cm,hBm,hCm,hsup⟩ := c3Upg_centreSupTransport_affine Λ α M hΛ hα hM
  obtain ⟨Tm,hTm,htracked⟩ := c3Upg_centreTransport_affine Λ α M hΛ hα hM
  let K0 := max Bm K
  let V := 1+Cm+Tm
  have hK0 : 1 ≤ K0 := hBm.trans (le_max_left _ _)
  have hV : 1 ≤ V := by dsimp [V]; linarith only [hCm,hTm]
  obtain ⟨A0,hA0,hgauge⟩ := c3Upg_gauge_tracked_affine α c D K0 U E J N hα hc hD hK0 hU hE hJ hN
  refine ⟨A0*(1+V),by positivity,?_⟩
  intro ρ P Q d F X hρ hd hNorm hF hF3 hFH hX hr hw hp hz hP hQ S I I' G Gi
  dsimp only
  intro hS hcS hI hG hslope hcoord hρS hdiam hm hGlow hGtop hGHol hlog hLogHol
  let δ := rhoC3Delta Λ α M ρ
  let H := fun v => 2*X.1 (v/2,v/2)
  let g := Function.invFunOn H (Icc 0 δ)
  let Im := Icc 0 (H δ)
  let Sm := rhoTDomain (centreTriangle 0 (H δ))
  let rm := X.1 ∘ diagonalGaugeRhoT g
  let fm := X.2.2 ∘ diagonalGaugeRhoT g
  let wm := fun q => (X.2.1 ∘ diagonalGaugeRhoT g) q+
    (Real.log (derivWithin g Im (q.2-q.1))+Real.log (derivWithin g Im (q.2+q.1)))
  let Z := 1+P+Q
  let Pm := V*Z
  have hP0 : 0 ≤ P := (add_nonneg (topTripleNorm_nonneg _ _ _) ENNReal.toReal_nonneg).trans hP
  have hZ : 1 ≤ Z := by dsimp [Z]; linarith only [hP0,hQ]
  have hZ0 := zero_le_one.trans hZ
  have hPm : 0 ≤ Pm := mul_nonneg (zero_le_one.trans hV) hZ0
  have hZPm : Z ≤ Pm := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hV hZ0
  have hsource : 1+P ≤ Z := by dsimp [Z]; linarith only [hQ]
  have hchart : 1+Q ≤ 1+Pm := by dsimp [Z] at hZPm; linarith only [hZPm,hP0]
  have hmC : Cm*(1+P) ≤ Pm := by
    calc _ ≤ Cm*Z := mul_le_mul_of_nonneg_left hsource hCm
         _ ≤ V*Z := mul_le_mul_of_nonneg_right (by dsimp [V]; linarith only [hTm]) hZ0
  have hmT : Tm*(1+P) ≤ Pm := by
    calc _ ≤ Tm*Z := mul_le_mul_of_nonneg_left hsource hTm
         _ ≤ V*Z := mul_le_mul_of_nonneg_right (by dsimp [V]; linarith only [hCm]) hZ0
  obtain ⟨hrm,hwm,hfm,hrlow,hwlow,hflow,hrtop,hwtop,hftop⟩ :=
    hsup ρ P d F X hρ hd hNorm hF hF3 hFH hX hr hw hp hz hP
  have htrack := htracked ρ P d F X hρ hd hNorm hF hF3 hFH hX hr hw hp hz hP
  have hsmall : c3xWeightedDerivativeSize 3 α Sm fm+
      c3xHolderDerivativeSize 4 (α-1/2) Sm rm+
      c3xHolderDerivativeSize 3 (α-1/2) Sm wm ≤ ENNReal.ofReal Pm :=
    htrack.trans (ENNReal.ofReal_le_ofReal hmT)
  have hHd : 0 < H δ := by
    have hc0 := c3Upg_centreCone_low hΛ hα hρ hd hNorm hF hX
    have hδ : 0 < δ := (rhoC3_constants_pos (Λ := Λ) hα hM hρ).2.2.1
    have hHc : ContDiffOn ℝ 4 H (Icc 0 δ) := contDiffOn_const.mul (hr.comp (by fun_prop) (fun v hv => Inv216.cone_mem hv))
    have hdif := Model2.isIncrDiffeoOn_of_contDiffOn_derivWithin_pos ordConnected_Icc
      (show (Icc (0:ℝ) δ).Nontrivial from ⟨0,⟨le_rfl,hδ.le⟩,δ,⟨hδ.le,le_rfl⟩,hδ.ne⟩)
      hHc (by norm_num) (fun v hv => (by norm_num : (0:ℝ) < 15/16).trans_le (hc0.2 v hv).1)
    simpa only [show H 0=0 from hc0.1] using hdif.strictMonoOn
      (show (0:ℝ) ∈ Icc 0 δ from ⟨le_rfl,hδ.le⟩) (show δ ∈ Icc 0 δ from ⟨hδ.le,le_rfl⟩) hδ
  have hSm : UniqueDiffOn ℝ Sm := uniqueDiffOn_rhoTDomain (uniqueDiffOn_centreTriangle hHd)
  have hPm16 : Pm ≤ 16*Pm := by linarith only [hPm]
  have hout := hgauge S Sm I I' G Gi rm wm fm Pm hS hSm hcS
    (GC3.rhoTDomain_convex (convex_centreTriangle _ _)) hI hG hslope hcoord hρS hdiam hm hrm hwm hfm
    (fun j hj hj4 z hz => (hrlow j hj (by omega) z hz).trans (le_max_left _ _))
    (fun j hj hj3 z hz => (hwlow j hj (by omega) z hz).trans (le_max_left _ _))
    (fun j hj hj3 z hz => (hflow j hj (by omega) z hz).trans (le_max_left _ _))
    (fun j hj hj3 z hz => (hGlow j hj hj3 z hz).trans (le_max_right _ _)) hPm
    (fun z hz => (hrtop z hz).trans (hmC.trans hPm16))
    (fun z hz => (hwtop z hz).trans (hmC.trans hPm16))
    (fun z hz => (hftop z hz).trans (hmC.trans hPm16))
    ((le_add_self.trans le_self_add).trans hsmall)
    (le_add_self.trans hsmall)
    ((le_self_add.trans le_self_add).trans hsmall)
    (fun z hz => (hGtop z hz).trans (mul_le_mul_of_nonneg_left hchart hU))
    (hGHol.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hchart hE))) hlog
    (hLogHol.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hchart hJ)))
  apply hout.trans (ENNReal.ofReal_le_ofReal ?_)
  calc A0*(1+Pm) ≤ A0*((1+V)*Z) := mul_le_mul_of_nonneg_left (by dsimp [Pm]; nlinarith only [hZ]) hA0
       _ = (A0*(1+V))*Z := by ring

end CriticalCollapse.Upg277
