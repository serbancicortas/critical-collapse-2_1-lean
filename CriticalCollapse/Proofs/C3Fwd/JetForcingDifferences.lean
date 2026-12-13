module

public import CriticalCollapse.Proofs.C3Fwd.JetCoefficientDifferences
public import CriticalCollapse.Proofs.GtCore148.HigherForcing

@[expose] public section
namespace CriticalCollapse.C3Fwd
open Set GtCt14 GtCore148 Loc4b CtxHol

/-- Graph node P53G-CONV, quantitative Leibniz telescope
(P52-GAPS L261–266): multiplying bounded ordered jets preserves a common
error factor, with the coefficient independent of that factor. -/
theorem p53gConv_product_jet_difference
    {n : ℕ} {D : Set (ℝ × ℝ)} (hD : UniqueDiffOn ℝ D)
    {f g h i : ℝ × ℝ → ℝ} {A B C E ρ : ℝ}
    (hC : 0 ≤ C) (hE : 0 ≤ E) (hρ : 0 ≤ ρ)
    (cf : ContDiffOn ℝ n f D) (cg : ContDiffOn ℝ n g D)
    (ch : ContDiffOn ℝ n h D) (ci : ContDiffOn ℝ n i D)
    (bf : JetDist n D f (fun _ => 0) A) (bi : JetDist n D i (fun _ => 0) B)
    (df : JetDist n D f g (C*ρ)) (dh : JetDist n D h i (E*ρ)) :
    JetDist n D (fun p => f p*h p) (fun p => g p*i p) ((2:ℝ)^n*(A*E+B*C)*ρ) := by
  convert jetDist_mul hD (mul_nonneg hC hρ) (mul_nonneg hE hρ)
    cf cg ch ci bf bi df dh using 1
  ring

/-- Graph node P53G-CONV, mixed forcing telescope
(P52-GAPS L261–266): all ordered jets of the three actual wave forcings
inherit the lower-field error rate. Only the preceding total order of
the fields is used. The coefficient is fixed before the fields/carrier
and error factor, with precisely the positive radius gap required in
the compact argument. -/
theorem p53gConv_forcing_jet_difference (n : ℕ) (Λ r₀ C : ℝ)
    (hr₀ : 0 < r₀) (hC : 0 ≤ C) :
    ∃ K ≥ 0, ∀ (D : Set (ℝ × ℝ)), UniqueDiffOn ℝ D →
    ∀ r s l m φ ψ : ℝ × ℝ → ℝ,
    ContDiffOn ℝ (n+1:ℕ) r D → ContDiffOn ℝ (n+1:ℕ) s D →
    ContDiffOn ℝ n l D → ContDiffOn ℝ n m D →
    ContDiffOn ℝ (n+1:ℕ) φ D → ContDiffOn ℝ (n+1:ℕ) ψ D →
    JetDist (n+1) D r (fun _ => 0) C → JetDist (n+1) D s (fun _ => 0) C →
    JetDist n D l (fun _ => 0) C → JetDist n D m (fun _ => 0) C →
    JetDist (n+1) D φ (fun _ => 0) C → JetDist (n+1) D ψ (fun _ => 0) C →
    (∀ p ∈ D, r₀ ≤ r p) → (∀ p ∈ D, r₀ ≤ s p) →
    ∀ ρ ≥ 0, JetDist (n+1) D r s (C*ρ) → JetDist n D l m (C*ρ) →
    JetDist (n+1) D φ ψ (C*ρ) →
    JetDist n D (phiForcing D r φ) (phiForcing D s ψ) (K*ρ) ∧
    JetDist n D (omegaForcing Λ D (fun p => Real.exp (l p)) φ)
      (omegaForcing Λ D (fun p => Real.exp (m p)) ψ) (K*ρ) ∧
    JetDist n D (radiusForcing Λ (fun p => Real.exp (l p)) r)
      (radiusForcing Λ (fun p => Real.exp (m p)) s) (K*ρ) := by
  obtain ⟨Bi,hBi,hi⟩ := gt22_inverseJets_uniform n r₀ C hr₀ hC
  obtain ⟨Di,hDi,hdi⟩ := p53gConv_inverse_jet_difference n r₀ C hr₀ hC
  obtain ⟨Be,hBe,he⟩ := gt22_expJets_uniform n C (Real.exp C) hC (Real.exp_pos C).le
  obtain ⟨De,hDe,hde⟩ := p53gConv_exp_jet_difference n C hC
  let A := (2:ℝ)^n*C*C
  let B := (2:ℝ)^n*(C*C+C*C)
  let S := |(-1/2:ℝ)| *(A+A)
  let Sd := |(-1/2:ℝ)| *(B+B)
  let P := (2:ℝ)^n*(Bi*Sd+S*Di)
  let W := B+|Λ/2| *De
  let R := |Λ/2| *((2:ℝ)^n*(Be*C+C*De))
  let K := P+W+R
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hS : 0 ≤ S := by dsimp [S]; positivity
  have hSd : 0 ≤ Sd := by dsimp [Sd]; positivity
  have hP : 0 ≤ P := by dsimp [P]; positivity
  have hW : 0 ≤ W := by dsimp [W]; positivity
  have hR : 0 ≤ R := by dsimp [R]; positivity
  refine ⟨K,by dsimp [K]; positivity,?_⟩
  intro D hD r s l m φ ψ cr cs cl cm cp cq br bs bl bm bp bq hrad hsrad ρ hρ dr dl dp
  have crN : ContDiffOn ℝ n r D := cr.of_le (by norm_cast; omega)
  have csN : ContDiffOn ℝ n s D := cs.of_le (by norm_cast; omega)
  have ri := crN.inv (fun p hp => (hr₀.trans_le (hrad p hp)).ne')
  have si := csN.inv (fun p hp => (hr₀.trans_le (hsrad p hp)).ne')
  have bri := hi D hD r crN br.lower hrad
  have bsi := hi D hD s csN bs.lower hsrad
  have dri := hdi D hD r s crN csN br.lower bs.lower hrad hsrad ρ hρ dr.lower
  have bel := he D hD l cl bl (fun p hp => Real.exp_le_exp.mpr ((le_abs_self _).trans (by simpa using bl.zero p hp)))
  have bem := he D hD m cm bm (fun p hp => Real.exp_le_exp.mpr ((le_abs_self _).trans (by simpa using bm.zero p hp)))
  have del := hde D hD l m cl cm bl bm ρ hρ dl
  have prod (f g h i : ℝ × ℝ → ℝ)
      (cf : ContDiffOn ℝ n f D) (cg : ContDiffOn ℝ n g D)
      (ch : ContDiffOn ℝ n h D) (ci : ContDiffOn ℝ n i D)
      (bf : JetDist n D f (fun _ => 0) C) (bi : JetDist n D i (fun _ => 0) C)
      (df : JetDist n D f g (C*ρ)) (dh : JetDist n D h i (C*ρ)) :=
    p53gConv_product_jet_difference hD hC hC hρ cf cg ch ci bf bi df dh
  have p1 := prod _ _ _ _ (pd_contDiffOn hD cr true) (pd_contDiffOn hD cs true)
    (pd_contDiffOn hD cp false) (pd_contDiffOn hD cq false)
    (br.pd_zero true) (bq.pd_zero false) (dr.pd true) (dp.pd false)
  have p2 := prod _ _ _ _ (pd_contDiffOn hD cr false) (pd_contDiffOn hD cs false)
    (pd_contDiffOn hD cp true) (pd_contDiffOn hD cq true)
    (br.pd_zero false) (bq.pd_zero true) (dr.pd false) (dp.pd true)
  have cNr := ((pd_contDiffOn hD cr true).mul (pd_contDiffOn hD cp false)).add
    ((pd_contDiffOn hD cr false).mul (pd_contDiffOn hD cp true))
  have cNs := ((pd_contDiffOn hD cs true).mul (pd_contDiffOn hD cq false)).add
    ((pd_contDiffOn hD cs false).mul (pd_contDiffOn hD cq true))
  have dn := jetDist_add hD ((pd_contDiffOn hD cr true).mul (pd_contDiffOn hD cp false))
    ((pd_contDiffOn hD cs true).mul (pd_contDiffOn hD cq false))
    ((pd_contDiffOn hD cr false).mul (pd_contDiffOn hD cp true))
    ((pd_contDiffOn hD cs false).mul (pd_contDiffOn hD cq true)) p1 p2
  have dn' := jetDist_const_mul hD cNr cNs dn (-1/2)
  have b1 := jetBound_mul hD hC hC (pd_contDiffOn hD cs true) (pd_contDiffOn hD cq false)
    (bs.pd_zero true) (bq.pd_zero false)
  have b2 := jetBound_mul hD hC hC (pd_contDiffOn hD cs false) (pd_contDiffOn hD cq true)
    (bs.pd_zero false) (bq.pd_zero true)
  have bn := jetDist_add hD ((pd_contDiffOn hD cs true).mul (pd_contDiffOn hD cq false))
    contDiffOn_const ((pd_contDiffOn hD cs false).mul (pd_contDiffOn hD cq true))
    contDiffOn_const b1 b2
  have bn' := jetDist_const_mul hD cNs contDiffOn_const bn (-1/2)
  have dnS : JetDist n D
      (fun p => (-1/2:ℝ)*(pd D true r p*pd D false φ p+pd D false r p*pd D true φ p))
      (fun p => (-1/2:ℝ)*(pd D true s p*pd D false ψ p+pd D false s p*pd D true ψ p)) (Sd*ρ) := by
    convert dn' using 1 <;> dsimp [Sd,B] <;> ring
  have bnS : JetDist n D
      (fun p => (-1/2:ℝ)*(pd D true s p*pd D false ψ p+pd D false s p*pd D true ψ p))
      (fun _ => 0) S := by
    simpa only [zero_add,mul_zero,S,A] using bn'
  have scalar := p53gConv_product_jet_difference hD hDi hSd hρ ri si
    (contDiffOn_const.mul cNr) (contDiffOn_const.mul cNs) bri bnS dri dnS
  have hscalar : JetDist n D (phiForcing D r φ) (phiForcing D s ψ) (P*ρ) :=
    scalar.congr (fun p hp => by
      dsimp [phiForcing,pd]
      field_simp [(hr₀.trans_le (hrad p hp)).ne']
      <;> ring) (fun p hp => by
      dsimp [phiForcing,pd]
      field_simp [(hr₀.trans_le (hsrad p hp)).ne']
      <;> ring)
  have pφ := prod _ _ _ _ (pd_contDiffOn hD cp true) (pd_contDiffOn hD cq true)
    (pd_contDiffOn hD cp false) (pd_contDiffOn hD cq false)
    (bp.pd_zero true) (bq.pd_zero false) (dp.pd true) (dp.pd false)
  have pn := jetDist_neg hD ((pd_contDiffOn hD cp true).mul (pd_contDiffOn hD cp false))
    ((pd_contDiffOn hD cq true).mul (pd_contDiffOn hD cq false)) pφ
  have eΛ := jetDist_const_mul hD cl.exp cm.exp del (Λ/2)
  have lapse := jetDist_add hD
    (((pd_contDiffOn hD cp true).mul (pd_contDiffOn hD cp false)).neg)
    (((pd_contDiffOn hD cq true).mul (pd_contDiffOn hD cq false)).neg)
    (contDiffOn_const.mul cl.exp) (contDiffOn_const.mul cm.exp) pn eΛ
  have hlapse : JetDist n D (omegaForcing Λ D (fun p => Real.exp (l p)) φ)
      (omegaForcing Λ D (fun p => Real.exp (m p)) ψ) (W*ρ) := by
    change JetDist n D
      (fun p => -(pd D true φ p*pd D false φ p)+Λ/2*Real.exp (l p))
      (fun p => -(pd D true ψ p*pd D false ψ p)+Λ/2*Real.exp (m p)) (W*ρ)
    convert lapse using 1
    dsimp only [W,B]
    ring
  have re := p53gConv_product_jet_difference hD hDe hC hρ cl.exp cm.exp crN csN
    bel bs.lower del dr.lower
  have rad := jetDist_const_mul hD (cl.exp.mul crN) (cm.exp.mul csN) re (Λ/2)
  have hradius : JetDist n D (radiusForcing Λ (fun p => Real.exp (l p)) r)
      (radiusForcing Λ (fun p => Real.exp (m p)) s) (R*ρ) := by
    have hh := rad.congr
      (show EqOn (fun p => (Λ/2)*(Real.exp (l p)*r p))
        (radiusForcing Λ (fun p => Real.exp (l p)) r) D from fun p hp => by
          dsimp only [radiusForcing]; ring)
      (show EqOn (fun p => (Λ/2)*(Real.exp (m p)*s p))
        (radiusForcing Λ (fun p => Real.exp (m p)) s) D from fun p hp => by
          dsimp only [radiusForcing]; ring)
    convert hh using 1
    dsimp only [R]
    ring
  exact ⟨hscalar.mono (mul_le_mul_of_nonneg_right (by dsimp [K]; linarith) hρ),
    hlapse.mono (mul_le_mul_of_nonneg_right (by dsimp [K]; linarith) hρ),
    hradius.mono (mul_le_mul_of_nonneg_right (by dsimp [K]; linarith) hρ)⟩

end CriticalCollapse.C3Fwd
