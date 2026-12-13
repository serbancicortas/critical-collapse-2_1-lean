module

public import CriticalCollapse.Proofs.ExtOwnerC.DuFromBootstrap
public import CriticalCollapse.Proofs.ExtOwnerC.DifferenceTopFromPsi
public import CriticalCollapse.Proofs.ExtOwnerC.FamilyPsiStrong

@[expose] public section
namespace CriticalCollapse.ExtOwnerC
open Set P51x289

/-- Graph node P:main-proposition-exterior-region#difference-pointwise-dvk
(main-2026-12-04.tex L2277–2284; P52-GAPS L219–225): all three
source clauses from the full difference-bootstrap export. Auxiliary
radius bounds, PSI, low/du and DTOP are instantiated internally, with
the graph's strong PSI route under the original exponent choice. Only the full eight-clause
bootstrap predecessor remains open; constants precede all domains. -/
theorem differencePointwiseDvk_of_bootstrap_strong
    (n k : ℕ) (hn : 4 ≤ n) (hk : 2 ≤ k) (Λ κ C_H C_PRE η₁ η₂ η₃ η₄ : ℝ)
    (hΛ : Λ < 0) (hκ : 0 < κ) (hCH : 1 ≤ C_H) (hPRE : 0 ≤ C_PRE)
    (hη₁ : 0 ≤ η₁) (hη : η₁ ≤ η₄) (hηdu : η₄ ≤ Elem.b0c n^2+1+η₁) :
    ∃ C U Vstar : ℝ, 0 < C ∧ 0 < U ∧ U ≤ 1/2 ∧ 0 < Vstar ∧ Vstar ≤ 1 ∧
    ∀ a σ ε T χ : ℝ, 0 < σ → σ < ε → ε < -a → |a| ≤ U → 0 < T → T ≤ Vstar → χ+η₁ ≤ Elem.b0c n^2+1 →
    ∀ B : ExteriorBackground k n Λ κ C_H a,
    ∀ F : ExteriorAuxiliaryFamily B T,
    let D := Icc a (-ε) ×ˢ Icc 0 T
    let w := Elem.b0c n^2+1
    let Φ := fun p => F.scalar σ p-F.scalar ε p
    let R := fun p => F.radius σ p-F.radius ε p
    let L := fun p => F.lapse σ p-F.lapse ε p
    let Λℓ := fun p => Real.log (F.lapse σ p)-Real.log (F.lapse ε p)
    (hDifferenceBootstrap : ∀ u ∈ Icc a (-ε), ∀ V ∈ Icc 0 T, ∀ i : ℕ, i+1 ≤ k →
      |((partialV D)^[i+1] R) (u,V)| ≤ ε^χ*V*|u|^(((i:ℝ)+1)*w+1+η₁) ∧
      |((partialV D)^[i] Λℓ) (u,V)| ≤ ε^χ*V*|u|^((i:ℝ)*w+η₂) ∧
      incomingDifferenceEnergy D Φ a ε i u V ≤ ε^(2*χ)*V^2*|u|^(2*(i:ℝ)*w+2*η₃) ∧
      outgoingDifferenceEnergy D Φ ε i u V ≤ ε^(2*χ)*V^2*|u|^(2*(i:ℝ)*w+2*η₄) ∧
      |((partialV D)^[i] R) (u,V)| ≤ C_PRE*ε^χ*V^2*|u|^(((i:ℝ)+1)*w+1+η₁) ∧
      |((partialV D)^[i] L) (u,V)| ≤ C_PRE*ε^χ*V*|u|^((i:ℝ)*w+(w-1)+η₂) ∧
      |Cm232.mixedV (Icc a (-ε)) D i R (u,V)| ≤ C_PRE*ε^χ*V^2*|u|^(((i:ℝ)+1)*w+η₂) ∧
      |((partialV D)^[i] (Cm232.differenceForcing D (F.radius σ) (F.radius ε) (F.scalar ε))) (u,V)| ≤
        C_PRE*ε^χ*V*|u|^(((i:ℝ)+1)*w+η₁-1)) →
    ∀ p ∈ D,
      |2*Cm232.mixedV (Icc a (-ε)) D k Φ p+
        partialU D (fun q => Real.log ((F.radius σ) q)) p*((partialV D)^[k] Φ) p| ≤
          C*ε^χ*p.2*|p.1|^((k:ℝ)*w+η₁-1) ∧
      |((partialV D)^[k] Φ) p| ≤
        2*|((partialV (Icc a (-σ) ×ˢ Icc 0 T))^[k] (F.scalar σ)) (-ε,p.2)-
          ((partialV B.domain)^[k] B.scalar) (-ε,0)|+C*ε^χ*p.2*|p.1|^((k:ℝ)*w+η₁) ∧
      |((partialV D)^[k] Φ) p| ≤ C*ε^χ*p.2*|p.1|^((k:ℝ)*w+η₁) := by
  obtain ⟨L,Ul,Vl,hL,hUl,hUl1,hVl,hVl1,hlogs⟩ :=
    exteriorAuxiliaryFamily_commonLogRadiusBounds n k hn hk Λ κ C_H hΛ hκ hCH
  obtain ⟨C_du,Ud,Vd,hdu',hUd,hUd1,hVd,hVd1,hDU⟩ := differencePointwiseDu_of_bootstrap
    n k hn hk Λ κ C_H C_PRE η₁ η₂ η₃ η₄ hΛ hκ hCH hPRE hηdu
  obtain ⟨C_ψ,Up,Vp,hCψ',hUp,hUp1,hVp,hVp1,hPSI⟩ :=
    p53gPsi_strong n k hn hk Λ κ C_H hΛ hκ hCH
  have hdu := hdu'.le
  have hCψ := hCψ'.le
  let C_res := C_PRE+L*C_du+(∑ j ∈ Finset.Icc 1 (k-1), (Nat.choose (k-1) j:ℝ))*L*(1+C_du)
  have hres0 : 0 ≤ C_res := by dsimp [C_res]; positivity
  let C := C_res+2*C_ψ+2
  have hC : 0 < C := by dsimp [C]; linarith
  have hresC : C_res ≤ C := by dsimp [C]; linarith
  let U := min Ul (min Ud Up)
  let Vstar := min Vl (min Vd Vp)
  refine ⟨C,U,Vstar,hC,lt_min hUl (lt_min hUd hUp),(min_le_left _ _).trans hUl1,
    lt_min hVl (lt_min hVd hVp),(min_le_left _ _).trans hVl1,?_⟩
  intro a σ ε T χ hσ hσε hεin haU hT hTV hweak B F
  dsimp only
  intro hBoot
  have haL : |a| ≤ Ul := haU.trans (min_le_left _ _)
  have haD : |a| ≤ Ud := haU.trans ((min_le_right _ _).trans (min_le_left _ _))
  have haP : |a| ≤ Up := haU.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hTL : T ≤ Vl := hTV.trans (min_le_left _ _)
  have hTD : T ≤ Vd := hTV.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hTP : T ≤ Vp := hTV.trans ((min_le_right _ _).trans (min_le_right _ _))
  have ha1 : |a| ≤ 1 := (haL.trans hUl1).trans (by norm_num)
  have hT1 : T ≤ 1 := hTL.trans hVl1
  have hε : 0 < ε := hσ.trans hσε
  have ha : a < -ε := by linarith
  let D := Icc a (-ε) ×ˢ Icc 0 T
  let DA := Icc a (-σ) ×ˢ Icc 0 T
  let w := Elem.b0c n^2+1
  change χ+η₁ ≤ w at hweak
  let Φ := fun p => F.scalar σ p-F.scalar ε p
  have hsA := F.solution σ hσ (hσε.trans hεin)
  have hsε := F.solution ε hε hεin
  have hrε := F.radius_pos ε hε hεin
  have hsub : D ⊆ DA := fun p hp => ⟨⟨hp.1.1,by linarith [hp.1.2]⟩,hp.2⟩
  have hUDiff : UniqueDiffOn ℝ D := (uniqueDiffOn_Icc ha).prod (uniqueDiffOn_Icc hT)
  have hsδ := Model2.isDoubleNullSolution_mono hsA hsub hUDiff
  have hrδ : ∀ p ∈ D, 0 < F.radius σ p := fun p hp => F.radius_pos σ hσ (hσε.trans hεin) p (hsub hp)
  have hcD := hlogs a σ ε T hσ hσε hεin haL hT hTL B F
  have hLow : ∀ p ∈ D, ∀ i : ℕ, i+1 ≤ k →
      |((partialV D)^[i] Φ) p| ≤ 1*ε^χ*p.2^(3/2:ℝ)*|p.1|^((i:ℝ)*w+η₄) := by
    have hh := mainPropositionExteriorRegion_differencePointwiseLow_of_family_inputs n k Λ κ C_H C_PRE
      a σ ε T χ η₁ η₂ η₃ η₄ hσ hσε hεin hT B F hBoot
    intro p hp i hi
    simpa only [one_mul,D,Φ,w,exteriorAux] using hh p.1 hp.1 p.2 hp.2 i hi
  have hDu : ∀ p ∈ D, ∀ i : ℕ, i+1 ≤ k →
      |partialU D ((partialV D)^[i] Φ) p| ≤ C_du*ε^χ*p.2^(3/2:ℝ)*|p.1|^((i:ℝ)*w+η₄-1) := by
    have hh := hDU a σ ε T χ hσ hσε hεin haD hT hTD B F hBoot
    exact fun p hp i hi => hh p.1 hp.1 p.2 hp.2 i hi
  have hTaylor : ∀ V ∈ Icc 0 T, F.scalar ε (-ε,V) =
      Ode.taylorPoly k (fun j => ((partialV B.domain)^[j] B.scalar) (-ε,0)) V := by
    intro V hV
    rw [F.outgoing_scalar ε hε hεin V hV]
    unfold Ode.taylorPoly
    apply Finset.sum_congr rfl
    intro j _hj
    ring
  have hregΦ : ContDiffOn ℝ k Φ D := hsδ.2.2.2.2.1.sub hsε.2.2.2.2.1
  have hres := difference_top_residual_of_bounds k
    (a := a) (ε := ε) (T := T) (Λ := Λ) (χ := χ) (w := w) (η₁ := η₁) (η₄ := η₄)
    (B := L) (C_low := 1) (C_du := C_du) (C_F := C_PRE) hε ha ha1 hT hT1 hsδ hsε hrδ hrε
    hη hL.le (by norm_num) hdu hLow
    (by
      intro p hp i hi
      rw [Cm232.mixedV_eq_partialU (uniqueDiffOn_Icc ha) hsδ.2.1
        (hregΦ.of_le (by exact_mod_cast hi)) hp]
      exact hDu p hp i hi)
    (fun p hp i hi => (hBoot p.1 hp.1 p.2 hp.2 i hi).2.2.2.2.2.2.2)
    (fun p hp => hcD.2 p hp)
  have hq : 1 ≤ (k:ℝ)*w+η₁ := by
    have hk : (2:ℝ) ≤ (k:ℝ) := by exact_mod_cast hsδ.1
    have hw : 1 ≤ w := by dsimp [w]; nlinarith [sq_nonneg (Elem.b0c n)]
    nlinarith only [hk,hw,hη₁]
  have hradD : ∀ p ∈ D, |p.1|/4 ≤ (F.radius σ) p ∧ (F.radius σ) p ≤ |p.1| :=
    hcD.1
  have hbulk := difference_top_edge_bulk (k := k) (a := a) (ε := ε) (T := T) (Λ := Λ)
    (χ := χ) (q := (k:ℝ)*w+η₁) (C := C_res) hε ha hT hres0 hq hsδ hsε hrε hradD hres
  have hedge (V : ℝ) (hV : V ∈ Icc 0 T) :
      ((partialV D)^[k] Φ) (-ε,V) = ((partialV DA)^[k] (F.scalar σ)) (-ε,V)-
        ((partialV B.domain)^[k] B.scalar) (-ε,0) := by
    have hp : (-ε,V) ∈ D := ⟨⟨ha.le,le_rfl⟩,hV⟩
    rw [Cm232.normal_sub hsδ.2.1 k hsδ.2.2.2.2.1 hsε.2.2.2.2.1 hp]
    dsimp only
    rw [normal_subset hsub hUDiff hsA.2.1 k hsA.2.2.2.2.1 hp,
      ExtOwnerB.outgoing_top_jet ha hT hsε.2.2.2.2.1 _ hTaylor hV]
  intro p hp
  have hn (q : ℝ) : 0 ≤ ε^χ*p.2*|p.1|^q :=
    mul_nonneg (mul_nonneg (Real.rpow_nonneg hε.le _) hp.2.1) (Real.rpow_nonneg (abs_nonneg p.1) _)
  have hbulk' := hbulk p hp
  rw [hedge p.2 hp.2] at hbulk'
  have hεA : (-ε,p.2) ∈ DA := ⟨⟨by linarith,by linarith⟩,hp.2⟩
  have hEdge := (hPSI a T haP hT hTP B F σ hσ (hσε.trans hεin)).1 (-ε,p.2) hεA
  simp only [abs_neg,abs_of_pos hε] at hEdge
  have hx : 0 < |p.1| := abs_pos.mpr (hp.1.2.trans_lt (neg_neg_of_pos hε)).ne
  have hεx : ε ≤ |p.1| := by rw [abs_of_neg (hp.1.2.trans_lt (neg_neg_of_pos hε))]; linarith [hp.1.2]
  have hx1 : |p.1| ≤ 1 := by
    rw [abs_of_neg (hp.1.2.trans_lt (neg_neg_of_pos hε)),abs_of_neg (ha.trans (neg_neg_of_pos hε))] at *
    linarith [hp.1.1]
  have htop := difference_top_edge_absorb hε hεx hx1 hp.2.1 (le_trans (by norm_num : (0:ℝ) ≤ 1) hq)
    (by linarith only [hweak] : χ+((k:ℝ)*w+η₁) ≤ (k:ℝ)*w+w) hCψ hEdge hbulk'
  refine ⟨(hres p hp).trans ?_,hbulk'.trans (add_le_add le_rfl ?_),htop.trans ?_⟩
  · have hh := mul_le_mul_of_nonneg_right hresC (hn ((k:ℝ)*w+η₁-1))
    simpa only [C_res,w,mul_assoc] using hh
  · have hh := mul_le_mul_of_nonneg_right hresC (hn ((k:ℝ)*w+η₁))
    simpa only [mul_assoc] using hh
  · have hh := mul_le_mul_of_nonneg_right (by dsimp [C]; linarith : 2*C_ψ+C_res ≤ C) (hn ((k:ℝ)*w+η₁))
    simpa only [mul_assoc] using hh

end CriticalCollapse.ExtOwnerC
