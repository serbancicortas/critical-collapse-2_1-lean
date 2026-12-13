module

public import CriticalCollapse.Proofs.RiiOwnerA.GlobalBootstrap
public import CriticalCollapse.Proofs.RiiOwnerA.EnergyComplete
public import CriticalCollapse.Proofs.RiiOwnerA.A4Gamma
public import CriticalCollapse.Proofs.RiiOwnerA.CoefficientSource

@[expose] public section

namespace CriticalCollapse.RiiOwnerC

open Set MeasureTheory DoubleNull Riixi300 Riia291 RiiOwnerA Calc

/-- Frozen Region II owner, source rows L.1546--1648: the complete final
bootstrap estimates together with both logarithmic outgoing-radius errors
and both normalized radius coefficients. All landed source contracts are
instantiated; A is the standing curve datum. Within-domain derivatives
are transferred from each bootstrap carrier to the global source carrier. -/
theorem owner_global_source_rows (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0)
    (A : ℝ) (hA : 0 < A) :
    ∃ U > 0, ∃ C > 0, ∀ c : ℝ,
      c ^ 2 = (2 * (n : ℝ) - 1) / (2*n) → ∀ uIn ∈ Ico (-U) 0,
      ∀ Ω r φ : ℝ × ℝ → ℝ,
      let RI := regionI c Λ uIn
      let D := {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 < 0}
      let Q := regionIIV n c Λ uIn
      let θC : ℝ → ℝ := fun v => Real.sqrt (r (uCurve c Λ v,v)) *
        partialV RI φ (uCurve c Λ v,v) / partialV RI r (uCurve c Λ v,v)
      let φC : ℝ → ℝ := fun u => φ (u,vCurve c Λ u)
      let φa := phiA c Λ θC φC
      let ψ : ℝ × ℝ → ℝ := fun q => φ (Eiib299.chartW n q) - φa (Eiib299.chartW n q)
      IsDoubleNullSolution 2 Λ RI Ω r φ → HasCurveCData c Λ uIn RI A Ω r φ →
      IsDoubleNullSolution 2 Λ D Ω r φ →
      (∀ u ∈ Ico uIn 0, u < vCurve c Λ u) →
      (∀ i, ∀ p ∈ regionII c Λ uIn, bootstrapQII n c Λ D Q Ω r φ φa i p ≤ 1/2) →
      ∀ p ∈ regionII c Λ uIn,
        let W := (|p.2|^(c^2)*|p.1|^(-c^2)+|p.1|^(2:ℕ))⁻¹
        let T := 1+|p.1|^(c^2+2)*|p.2|^(-c^2)
        let P := |p.1|^(c^2)*|p.2|^(-c^2)
        let γ := Ω p / partialV D r p
        let I := ∫ v in vCurve c Λ p.1..p.2, Ω (p.1,v)*r (p.1,v)
        let R := regionIIRect n c Λ uIn p.1 (coordV n p.2)
        let E1 := (∫ V in coordV n (vCurve c Λ p.1)..coordV n p.2, partialV R ψ (p.1,V)^2) +
          regionIntegral n c Λ p.1 (coordV n p.2) (fun q => |q.1|⁻¹ * partialV R ψ q^2)
        let E2 := ∫ u in p.1..uCurve c Λ p.2, |u|^(c^2)*partialU R ψ (u,coordV n p.2)^2
        (C⁻¹*W ≤ γ ∧ γ ≤ C*W) ∧
        (C⁻¹*T ≤ partialV D r p ∧ partialV D r p ≤ C*T) ∧
        (Ω p = γ*partialV D r p ∧ C⁻¹*P ≤ Ω p ∧ Ω p ≤ C*P) ∧
        |r p+p.1/2| ≤ C*|p.1|^(c^2+2) ∧
        |partialU D r p+1/2| ≤ A*|p.1|^(2:ℕ)+|Λ|/2*I ∧
        A*|p.1|^(2:ℕ)+|Λ|/2*I ≤ C*|p.1|^(2:ℕ) ∧
        (∃ e : ℝ, |e| ≤ C*|p.1|^(2-alphaC c) ∧
          γ = ((4:ℝ)^(2*c^2-1/2)*|p.2|^(c^2)*|p.1|^(-c^2) +
            |Λ|/(4*(c^2+2))*|p.1|^(2:ℕ))⁻¹*(1+e)) ∧
        (∃ e : ℝ, |e| ≤ C*|p.1|^(2-alphaC c) ∧ γ = gammaA c Λ p*(1+e)) ∧
        (∃ e : ℝ, |e| ≤ C*|p.1|^(2-alphaC c) ∧ partialV D r p = dvRA c Λ p*(1+e)) ∧
        E1 ≤ (1/2)*|p.1|^(delta1 n) ∧
        (∀ V ∈ Icc (coordV n (vCurve c Λ p.1)) (coordV n p.2),
          (∫ u in p.1..uCurve c Λ (-|V|^(2*n)), |u|^(c^2)*partialU R ψ (u,V)^2) ≤
            (1/2)*|p.1|^(delta2 n)) ∧
        |γ-gammaA c Λ p| ≤ (1/2)*|p.1|^((2-alphaC c)/2)*W ∧
        |partialV D r p-dvRA c Λ p| ≤ (1/2)*|p.1|^((2-alphaC c)/2)*T ∧
        E1 ≤ C*|p.1|^(2+(4*(n:ℝ)-1)/(4*(n:ℝ)^2)) ∧
        E2 ≤ C*|p.1|^((5*(n:ℝ)-1)/(2*(n:ℝ)^2)) ∧
        let ξ := γ / (Ω (p.1,vCurve c Λ p.1) / partialV D r (p.1,vCurve c Λ p.1))
        let lr := fun q => Real.log (partialV D r q)
        |partialU D lr p - -(|p.1|^(1-alphaC c)*ξ)| ≤
          C*(|(|p.1|^(1-alphaC c)*ξ)| *|p.1|^(2-alphaC c)) ∧
        |partialU D lr p - -(|p.1|^(1-alphaC c)*ξ)| ≤ C*|p.1|^(1-alphaC c) ∧
        |(r p)⁻¹*partialU D r p-(-p.1/2)⁻¹*(-(1/2))| ≤ C*|p.1|^(c^2) ∧
        |(r p)⁻¹*partialV D r p-(-p.1/2)⁻¹*dvRA c Λ p| ≤
          C*(|p.1|^(1-alphaC c)*(1+|p.1|^(c^2+2)*|p.2|^(-c^2))) := by
  obtain ⟨UP,hUP,gl,hgl,gh,hgh,dl,hdl,dh,hdh,Cr,hCr,Cu,hCu,HP⟩ :=
    Rii283.Universal.preliminaryBoundsII n hn Λ hΛ A hA
  obtain ⟨UG,hUG,Cg,hCg,HG⟩ := improveA3Gamma n hn Λ hΛ A hA
  obtain ⟨UD,hUD,Cd,hCd,HD⟩ := improveA4Dvr_finalEstimates n hn Λ hΛ A hA
  obtain ⟨U1,hU1,C1,hC1,H1⟩ := improveA1DV_energy_sharp_source n hn Λ hΛ A hA
  obtain ⟨U2,hU2,C2,hC2,H2⟩ := improveA2Du_energy_sharp_source n hn Λ hΛ A hA
  obtain ⟨UE,hUE,HE⟩ := bootstrap_improvements_all_orders n hn Λ hΛ A hA
  obtain ⟨UT,hUT,HT⟩ := bootstrapQII_geometric_sublevels n hn Λ hΛ
  obtain ⟨UA,hUA,HA⟩ := approximate_field_contDiff n hn Λ hΛ A hA
  obtain ⟨UC,hUC,HC⟩ := Rii283.scalarApproxOnCurveC_curve_inputs n hn Λ hΛ A hA
  obtain ⟨UF,hUF,CF,hCF,HF⟩ := improveA4Dvr n hn Λ hΛ A hA
  obtain ⟨UN,hUN,CN,hCN,HN⟩ := normalized_radius_coefficients n hn Λ hΛ A hA
  let C := CF+CN+1+gl⁻¹+gh+dl⁻¹+dh+(gl*dl)⁻¹+gh*dh+Cr+Cu+Cg+Cd+C1+C2
  have hi1 : 0 < gl⁻¹ := inv_pos.mpr hgl
  have hi2 : 0 < dl⁻¹ := inv_pos.mpr hdl
  have hi3 : 0 < (gl*dl)⁻¹ := inv_pos.mpr (mul_pos hgl hdl)
  have hi4 : 0 < gh*dh := mul_pos hgh hdh
  have hC : 0 < C := by dsimp [C]; linarith
  have hglC : C⁻¹ ≤ gl := by
    have H : gl⁻¹ ≤ C := by dsimp [C]; linarith
    simpa only [inv_inv] using inv_anti₀ (inv_pos.mpr hgl) H
  have hdlC : C⁻¹ ≤ dl := by
    have H : dl⁻¹ ≤ C := by dsimp [C]; linarith
    simpa only [inv_inv] using inv_anti₀ (inv_pos.mpr hdl) H
  have hprodC : C⁻¹ ≤ gl*dl := by
    have H : (gl*dl)⁻¹ ≤ C := by dsimp [C]; linarith
    simpa only [inv_inv] using inv_anti₀ (inv_pos.mpr (mul_pos hgl hdl)) H
  have hghC : gh ≤ C := by dsimp [C]; linarith
  have hdhC : dh ≤ C := by dsimp [C]; linarith
  have hpdC : gh*dh ≤ C := by dsimp [C]; linarith
  have hCrC : Cr ≤ C := by dsimp [C]; linarith
  have hCuC : Cu ≤ C := by dsimp [C]; linarith
  have hCgC : Cg ≤ C := by dsimp [C]; linarith
  have hCdC : Cd ≤ C := by dsimp [C]; linarith
  have hC1C : C1 ≤ C := by dsimp [C]; linarith
  have hC2C : C2 ≤ C := by dsimp [C]; linarith
  have hCFC : CF ≤ C := by dsimp [C]; linarith
  have hCNC : CN ≤ C := by dsimp [C]; linarith
  obtain ⟨U,hU,HU⟩ := common_positive_cutoff [UP,UG,UD,U1,U2,UE,UT,UA,UC,UF,UN] (by
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption)
  refine ⟨U,hU,C,hC,?_⟩
  intro c hc uIn huIn Ω r φ RI D Q θC φC φa ψ hRI hData hSol hcurve hhalf
  have hu (X : ℝ) (hX : X ∈ [UP,UG,UD,U1,U2,UE,UT,UA,UC,UF,UN]) : uIn ∈ Ico (-X) 0 :=
    ⟨by linarith [huIn.1,HU X hX],huIn.2⟩
  have hcne := (Phia285.canonicalParameter_bounds hn hc).2.2
  have hCcurve : curveC c Λ uIn ⊆ RI := fun p hp => (HC c hc uIn (hu UC (by simp)) Ω r φ hData p hp).1
  have hRID : RI ⊆ D := fun p hp => ⟨hp.1,hp.2.2.1,
    hp.2.2.2.trans_lt (xi_vCurve_neg_of_neg hcne hΛ hp.2.1)⟩
  have hRD : regionII c Λ uIn ⊆ D := fun p hp => ⟨hp.1,
    (hcurve p.1 ⟨hp.1,hp.2.1⟩).le.trans hp.2.2.1,hp.2.2.2⟩
  have hDataD := Rii283.Xi.hasCurveCData_extension hSol hRI.2.1 hRID hCcurve hData
  have hQ : UniqueDiffOn ℝ Q := Rii283.regionIIV_uniqueDiffOn hn hc hΛ
  have hQR : MapsTo (Eiib299.chartW n) Q (regionII c Λ uIn) := by
    rintro q ⟨z,hz,rfl⟩
    simpa only [Eiib299.chartW,SmallB151.negPow_coordV (by omega : 1 ≤ n) hz.2.2.2.le] using hz
  have hneg : ∀ q ∈ Q, q.2 < 0 :=
    fun q hq => ((SmallB151.regionIIV_iff (by omega : 1 ≤ n) c Λ uIn q).1 hq).2.2.2
  have hR : UniqueDiffOn ℝ (regionII c Λ uIn) := Phias301.regionII_uniqueDiffOn hcne hΛ
  have hφa := HA c hc uIn (hu UA (by simp)) Ω r φ hRI hData
  have hψ := (mixed_pullback_sub hQ hSol.2.1 hR hneg (fun q hq => hRD (hQR hq)) hQR
    hSol.2.2.2.2.1 hφa).1
  have hgeo (p : ℝ × ℝ) (hp : p ∈ regionII c Λ uIn) := HT c hc uIn (hu UT (by simp))
    D Q Ω r φ φa p hp ((hhalf 2 p hp).trans (by norm_num)) ((hhalf 3 p hp).trans (by norm_num))
  intro p hp W T P γ I R E1 E2
  let E := regionIIBootXi c Λ uIn p.1 p.2
  let L := RI ∪ E
  have hself : p ∈ E := ⟨hp,le_rfl,
    (xi_vCurve_le_iff_le_uCurve hcne hΛ hp.2.1 hp.2.2.2).1 hp.2.2.1,le_rfl⟩
  have hLD : L ⊆ D := union_subset hRID (fun q hq => hRD hq.1)
  have hL := riiBc_source_union_uniqueDiff hcne hΛ hp hRI.2.1 hcurve
  have hSolL : IsDoubleNullSolution 2 Λ L Ω r φ := Model2.isDoubleNullSolution_mono hSol hLD hL
  have hvEq (q : ℝ × ℝ) (hq : q ∈ E) : partialV L r q = partialV D r q :=
    Model2.partialV_subset hLD hL (Or.inr hq) (hSol.2.2.2.1.differentiableOn (by norm_num) q (hRD hq.1))
  have hBoot : ∀ q ∈ E,
      |Ω q/partialV L r q-gammaA c Λ q| ≤ |q.1|^((2-alphaC c)/2)*
        (|q.2|^(c^2)*|q.1|^(-c^2)+|q.1|^(2:ℕ))⁻¹ ∧
      |partialV L r q-dvRA c Λ q| ≤ |q.1|^((2-alphaC c)/2)*
        (1+|q.1|^(c^2+2)*|q.2|^(-c^2)) := by
    intro q hq
    simpa only [hvEq q hq] using (hgeo q hq.1).2.2
  have hEnergy := bootstrapQII_energy_sublevels hn hc hΛ hp hQ hψ
    (fun q hq => ⟨q,hq.1,rfl⟩)
    (fun q hq => ⟨(hhalf 0 q hq.1).trans (by norm_num),(hhalf 1 q hq.1).trans (by norm_num)⟩)
  have hδ := choiceDelta_parameters hn hc
  have hG := HG c hc uIn (hu UG (by simp)) Ω r φ p.1 p.2 hp hSolL hData hBoot
    (delta1 n) (delta2 n) hδ.2.1 hδ.2.2.1 hEnergy p hself
  have hD := HD c hc uIn (hu UD (by simp)) Ω r φ p.1 p.2 hp hSolL hData hBoot
    (delta1 n) (delta2 n) hδ.2.1 hδ.2.2.1 hEnergy p hself
  have hF := HF c hc uIn (hu UF (by simp)) Ω r φ p.1 p.2 hp hSolL hData hBoot
    (delta1 n) (delta2 n) hδ.2.1 hδ.2.2.1 hEnergy p hself
  have hN := HN c hc uIn (hu UN (by simp)) Ω r φ p.1 p.2 hp hSolL hData hBoot
    (delta1 n) (delta2 n) hδ.2.1 hδ.2.2.1 hEnergy p hself
  have h1 := H1 c hc uIn (hu U1 (by simp)) Ω r φ p.1 p.2 hp hSolL hData hBoot hEnergy p hself
  have h2 := H2 c hc uIn (hu U2 (by simp)) Ω r φ p.1 p.2 hp hSolL hData hBoot hEnergy p hself
  have hE := HE c hc uIn (hu UE (by simp)) 2 Ω r φ p.1 p.2 hp hSolL hData hBoot hEnergy p hself
  have hBootD : ∀ q ∈ Rii283.regionIIUVRect c Λ uIn p.1 p.2,
      |Ω q/partialV D r q-gammaA c Λ q| ≤ |q.1|^((2-alphaC c)/2)*
        (|q.2|^(c^2)*|q.1|^(-c^2)+|q.1|^(2:ℝ))⁻¹ := by
    intro q hq
    simpa only [Real.rpow_two] using (hgeo q hq.1).2.2.1
  have hPre := HP c hc uIn (hu UP (by simp)) p.1 p.2 hp D Ω r φ
    (fun q hq => hRD hq.1) hSol hDataD hBootD
    (fun q hq => (hgeo q hq.1).2.2.2) p
    (by rw [Rii283.regionIIUVRect_eq_sourceSet]; exact hself)
  obtain ⟨hg,hd,hΩ,hr,hdu,hint⟩ := hPre
  simp only [Real.rpow_two] at hg hΩ
  obtain ⟨e1,he1,heq1⟩ := hG.2.2.1
  obtain ⟨e2,he2,heq2⟩ := hG.2.2.2.1
  obtain ⟨e3,he3,heq3⟩ := hD.1
  dsimp only [Model2.renormLapse] at heq1 heq2
  rw [hvEq p hself] at heq1 heq2 heq3
  refine ⟨⟨(mul_le_mul_of_nonneg_right hglC (by positivity)).trans hg.1,
    hg.2.trans (mul_le_mul_of_nonneg_right hghC (by positivity))⟩,
    ⟨(mul_le_mul_of_nonneg_right hdlC (by positivity)).trans hd.1,
      hd.2.trans (mul_le_mul_of_nonneg_right hdhC (by positivity))⟩,
    ⟨hΩ.1,(mul_le_mul_of_nonneg_right hprodC (by positivity)).trans hΩ.2.1,
      hΩ.2.2.trans (mul_le_mul_of_nonneg_right hpdC (by positivity))⟩,
    hr.trans (mul_le_mul_of_nonneg_right hCrC (by positivity)),hdu,
    hint.trans (mul_le_mul_of_nonneg_right hCuC (by positivity)),
    ⟨e1,he1.trans (mul_le_mul_of_nonneg_right hCgC (by positivity)),heq1⟩,
    ⟨e2,he2.trans (mul_le_mul_of_nonneg_right hCgC (by positivity)),heq2⟩,
    ⟨e3,he3.trans (mul_le_mul_of_nonneg_right hCdC (by positivity)),heq3⟩,
    hE.1,hE.2.1,?_,?_,h1.trans (mul_le_mul_of_nonneg_right hC1C (by positivity)),?_,?_⟩
  · have H := hE.2.2.1
    change |Ω p/partialV L r p-gammaA c Λ p| ≤ (1/2)*|p.1|^((2-alphaC c)/2)*W at H
    rw [hvEq p hself] at H
    exact H
  · have H := hE.2.2.2
    change |partialV L r p-dvRA c Λ p| ≤ (1/2)*|p.1|^((2-alphaC c)/2)*T at H
    rw [hvEq p hself] at H
    exact H
  · have H := h2.trans (mul_le_mul_of_nonneg_right hC2C (by positivity))
    simpa only [SmallB151.negPow_coordV (by omega : 1 ≤ n) hp.2.2.2.le] using H

  · have eVall (q : ℝ × ℝ) (hq : q ∈ L) : partialV L r q = partialV D r q :=
      Model2.partialV_subset hLD hL hq
        (hSol.2.2.2.1.differentiableOn (by norm_num) q (hLD hq))
    have hpD := hRD hp
    have hrvpos : 0 < partialV D r p :=
      (by positivity : 0 < dl*(1+|p.1|^(c^2+2)*|p.2|^(-c^2))).trans_le hd.1
    have eUlog : partialU L (fun q => Real.log (partialV L r q)) p =
        partialU D (fun q => Real.log (partialV D r q)) p := by
      rw [Calc.partialU_congr (fun q hq => congrArg Real.log (eVall q hq)) (Or.inr hself)]
      exact Model2.partialU_subset hLD hL (Or.inr hself)
        ((DoubleNull.differentiableWithinAt_partialV
          (hSol.2.2.2.1.of_le (by norm_num)) hSol.2.1 hpD).log hrvpos.ne')
    have eU := Model2.partialU_subset hLD hL (Or.inr hself)
      (hSol.2.2.2.1.differentiableOn (by norm_num) p hpD)
    have hcurveL : (p.1,vCurve c Λ p.1) ∈ L := Or.inl
      ⟨hp.1,hp.2.1,(hcurve p.1 ⟨hp.1,hp.2.1⟩).le,le_rfl⟩
    obtain ⟨_,⟨e,he,ee⟩,hadd,_⟩ := hF
    change partialU L (fun q => Real.log (partialV L r q)) p =
      -|p.1|^(1-alphaC c)*(Ω p/partialV L r p /
        (Ω (p.1,vCurve c Λ p.1)/partialV L r (p.1,vCurve c Λ p.1)))*(1+e) at ee
    change |partialU L (fun q => Real.log (partialV L r q)) p +
      |p.1|^(1-alphaC c)*(Ω p/partialV L r p /
        (Ω (p.1,vCurve c Λ p.1)/partialV L r (p.1,vCurve c Λ p.1)))| ≤ _ at hadd
    rw [eUlog,eVall p (Or.inr hself),eVall _ hcurveL] at ee hadd
    let ξ := γ / (Ω (p.1,vCurve c Λ p.1)/partialV D r (p.1,vCurve c Λ p.1))
    have hm : |partialU D (fun q => Real.log (partialV D r q)) p -
        -(|p.1|^(1-alphaC c)*ξ)| ≤ CF*(|(|p.1|^(1-alphaC c)*ξ)| *|p.1|^(2-alphaC c)) := by
      change partialU D (fun q => Real.log (partialV D r q)) p =
        -|p.1|^(1-alphaC c)*ξ*(1+e) at ee
      rw [ee,show -|p.1|^(1-alphaC c)*ξ*(1+e) - -(|p.1|^(1-alphaC c)*ξ) =
        -(|p.1|^(1-alphaC c)*ξ)*e by ring,abs_mul,abs_neg]
      simpa only [mul_left_comm,mul_assoc] using
        mul_le_mul_of_nonneg_left he (abs_nonneg (|p.1|^(1-alphaC c)*ξ))
    refine ⟨hm.trans (mul_le_mul_of_nonneg_right hCFC (by positivity)),?_,?_,?_⟩
    · simpa only [sub_neg_eq_add,neg_mul] using
        hadd.trans (mul_le_mul_of_nonneg_right hCFC (by positivity))
    · rw [eU] at hN
      exact hN.1.trans (mul_le_mul_of_nonneg_right hCNC (by positivity))
    · rw [hvEq p hself] at hN
      have hh := hN.2.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hCNC (by positivity : 0 ≤ |p.1|^(1-alphaC c)))
        (by positivity : 0 ≤ 1+|p.1|^(c^2+2)*|p.2|^(-c^2)))
      simpa only [mul_assoc] using hh

end CriticalCollapse.RiiOwnerC
