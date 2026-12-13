module

public import CriticalCollapse.Proofs.FrontierW82.FirstStripEnergy
public import CriticalCollapse.Proofs.RrChainE.FirstStripBulkMeasure
public import CriticalCollapse.Proofs.EpsChainB.Bootstrap
public import CriticalCollapse.Proofs.MiscBGB.FirstStripScalarRegularity
public import CriticalCollapse.Proofs.Riid288.Main

@[expose] public section

namespace CriticalCollapse.Cond

open Set B0 Elem NCData EpsChainB RiiEps RrChainE MeasureTheory MiscBGB

set_option autoImplicit false

/-- The two forms of the energy integrate over the same closed matching triangle. -/
theorem regionIIEnergy_integrals {n : ℕ} (hn : 4 ≤ n) {Λ uIn ε : ℝ}
    (hΛ : Λ < 0) (he : 0 < ε) (he₁ : ε < 1) (hu : uIn < uEps ε)
    {Φ φ P Q : ℝ × ℝ → ℝ} :
    let c := b0c n
    let T := firstStripV n c Λ uIn ε
    let Vc := fun x => -|vCurveEps c Λ ε x|^(1/(2*(n : ℝ)))
    let uc := fun p : ℝ × ℝ => Function.invFunOn Vc (Icc uIn (uEps ε)) p.2
    let W := fun p : ℝ × ℝ =>
      (Icc p.1 (uc p) ×ˢ Icc (Vc p.1) (Vc (uc p))) ∩ {q | Vc q.1 ≤ q.2}
    EqOn P (differenceV T n ε Φ (fun q => (1-ε)*φ q)) T →
    EqOn Q (differenceU T Φ (fun q => (1-ε)*φ q)) T →
    ContinuousOn P T →
    ∀ p ∈ T,
      (∫ y in Vc p.1..Vc (uc p), (P (p.1,y))^2) +
          (∫ q in W p, (P q)^2/|q.1|) = differenceEnergyV n c Λ uIn ε Φ φ p ∧
      (∫ x in p.1..uc p, |x|^(c^2)*(Q (x,p.2))^2) =
        differenceEnergyU n c Λ uIn ε Φ φ p := by
  intro c T Vc uc W hP hQ hCont p hp
  have hT : firstStripSourceDomain n Λ uIn ε = T :=
    first_strip_source_eq_image (by omega) hΛ
  obtain ⟨hbLo,hbHi,hAt,hSub,_,_⟩ :=
    rr64c1_energyDomain hn hΛ he he₁ hu p (hT.symm ▸ hp)
  change p.1 ≤ uc p at hbLo
  change uc p ≤ uEps ε at hbHi
  change Vc (uc p) = p.2 at hAt
  change W p ⊆ firstStripSourceDomain n Λ uIn ε at hSub
  rw [hT] at hSub
  have ht := uEps_neg he
  have hc : cEps c ε ≠ 0 :=
    mul_ne_zero (sub_ne_zero.mpr he₁.ne') (b0Par_c_pos n hn).ne'
  have hb : uc p = uCurve (cEps c ε) Λ (b0vOfV n p.2) := by
    have hbNeg := hbHi.trans_lt ht
    have hvNeg := vCurveEps_neg c Λ ε _ hΛ hc hbNeg
    change b0Vchart n (vCurveEps c Λ ε (uc p)) = p.2 at hAt
    rw [← hAt, (background_power_chart 2 hn).leftInvOn hvNeg,
      Eps290.vCurveEps_eq_vCurve, Riid288.uCurve_vCurve (sq_pos_of_ne_zero hc) hΛ hbNeg]
  obtain ⟨hVc,_,hBounds,hU,hV,_,hInv,_⟩ :=
    rr64c1_matchingGeometry (n := n) (c := c) (Λ := Λ) (eps := ε)
      hΛ hc (by omega) hbLo (hbHi.trans_lt ht)
  have hBulkCont : ContinuousOn (fun q : ℝ × ℝ => (P q)^2 / |q.1|) (W p) :=
    ((hCont.mono hSub).pow _).div (continuous_fst.abs.continuousOn)
      (fun q hq => abs_ne_zero.mpr (((hT.symm ▸ hSub hq).2.1).trans_lt ht).ne)
  change Vc p.1 ≤ Vc (uc p) at hBounds
  have hBulk : (∫ q in W p, (P q)^2/|q.1|) =
      ∫ x in p.1..uc p, ∫ y in Vc x..Vc (uc p), (P (x,y))^2/|x| :=
    (rr64c1_matchingTriangleMeasure hbLo hBounds hU hV hInv hVc hBulkCont).1
  have hVert (x : ℝ) (hx : x ∈ Icc p.1 (uc p)) (y : ℝ)
      (hy : y ∈ Icc (Vc x) (Vc (uc p))) : (x,y) ∈ T :=
    hSub ⟨⟨hx,⟨(hV hx).1.trans hy.1,hy.2⟩⟩,hy.1⟩
  have hHoriz (x : ℝ) (hx : x ∈ Icc p.1 (uc p)) : (x,p.2) ∈ T :=
    hVert x hx p.2 (hAt ▸ show Vc (uc p) ∈ Icc (Vc x) (Vc (uc p)) from
      ⟨(hV hx).2,le_rfl⟩)
  constructor
  · dsimp only [differenceEnergyV]
    change _ = (∫ V in Vc p.1..p.2, |differenceV T n ε Φ (fun q => (1-ε)*φ q) (p.1,V)|^2) +
      ∫ x in p.1..uCurve (cEps c ε) Λ (b0vOfV n p.2), ∫ y in Vc x..p.2,
      |x|⁻¹*|differenceV T n ε Φ (fun q => (1-ε)*φ q) (x,y)|^2
    rw [hBulk, ← hb, ← hAt]
    congr 1
    · apply intervalIntegral.integral_congr
      intro y hy
      rw [uIcc_of_le hBounds] at hy
      dsimp only
      rw [hP (hVert p.1 ⟨le_rfl,hbLo⟩ y hy), sq_abs]
    · apply intervalIntegral.integral_congr
      intro x hx
      rw [uIcc_of_le hbLo] at hx
      apply intervalIntegral.integral_congr
      intro y hy
      have hxV : Vc x ≤ Vc (uc p) := (hV hx).2
      rw [uIcc_of_le hxV] at hy
      dsimp only
      rw [hP (hVert x hx y hy), sq_abs, div_eq_inv_mul]
  · dsimp only [differenceEnergyU]
    rw [← hb]
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le hbLo] at hx
    dsimp only
    rw [hQ (hHoriz x hx), sq_abs]

end CriticalCollapse.Cond
