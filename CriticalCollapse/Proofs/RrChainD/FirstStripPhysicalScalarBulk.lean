module

public import CriticalCollapse.Proofs.RrChainD.FirstStripUniformScalarBulk
public import CriticalCollapse.Proofs.RrChainD.FirstStripIntegratedError
public import CriticalCollapse.Proofs.Model2.Restrict

@[expose] public section

namespace CriticalCollapse.RrChainD
open Set NonColl RiiX2 Rii283 Riixi300 NCData RrChainC Rrx294 Elem

/-- RR-64-B1 (RR-64-B §1.3 and §3.1): the real-index bootstrap
domain cut at the epsilon seam is the source first strip, with the
same matching curve and the same inverse curve on the negative side. -/
theorem rr64b1_realIndexFirstStrip {c Λ uIn eps : ℝ}
    (hΛ : Λ < 0) (he : 0 < eps) (hd : cEps c eps ≠ 0) :
    let d := cEps c eps
    firstStrip c Λ uIn eps =
      regionIIBootXi d Λ uIn uIn (epsilonSeam c Λ eps) ∧
    (∀ u : ℝ, vCurveEps c Λ eps u = vCurve d Λ u) ∧
    (∀ v < (0:ℝ), inverseEpsilonCurve c Λ eps v = uCurve d Λ v) := by
  intro d
  have hq : 0 < d^2 := sq_pos_of_ne_zero hd
  have hs : uEps eps < 0 := Elem.uEps_neg he
  have hcurve (u : ℝ) : vCurveEps c Λ eps u = vCurve d Λ u := by
    unfold vCurveEps vCurve
    change -(4:ℝ)^(zC d)*|Λ|^(1/d^2)*|u|^(1+alphaC d/d^2) =
      -((4:ℝ)^(zC d)*|Λ|^(1/d^2)*|u|^(1+alphaC d/d^2))
    ring
  have hseam : epsilonSeam c Λ eps = vCurve d Λ (uEps eps) := hcurve _
  have hseamNeg : epsilonSeam c Λ eps < 0 :=
    hseam.symm ▸ xi_vCurve_neg_of_neg hd hΛ hs
  have hinv : uCurve d Λ (epsilonSeam c Λ eps) = uEps eps := by
    rw [hseam, Riid288.uCurve_vCurve hq hΛ hs]
  refine ⟨?_,hcurve,?_⟩
  · ext p
    constructor
    · intro hp
      have hpCurve : vCurve d Λ p.1 ≤ p.2 := by
        rw [← hcurve]
        exact hp.1.2.2.1
      exact ⟨⟨hp.1.1,hp.1.2.1.trans_lt hs,hpCurve,hp.2.trans_lt hseamNeg⟩,
        hp.1.1,hinv.symm ▸ hp.1.2.1,hp.2⟩
    · intro hp
      have hpCurve : vCurveEps c Λ eps p.1 ≤ p.2 := by
        rw [hcurve]
        exact hp.1.2.2.1
      exact ⟨⟨hp.1.1,hinv ▸ hp.2.2.1,hpCurve,hp.1.2.2.2.le⟩,hp.2.2.2⟩
  · intro v hv
    obtain ⟨hneg,hleft⟩ := rr64bW_inverseCurve hΛ hd hv
    have huv := xi_uCurve_neg_of_neg hd hΛ hv
    apply (rr64bW_curveStrictMono hΛ hd).injOn hneg.le huv.le
    rw [hleft,hcurve,Riid288.vCurve_uCurve hq hΛ hv]

/-- RR-64-B1 (RR-64-B §3.1): the ambient classical solution
restricts to the actual first strip once it covers that strip.
The nondegenerate first strip has unique within-domain derivatives. -/
theorem rr64b1_restrictAmbientFirstStrip {k : ℕ} {c Λ uIn eps : ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (he : 0 < eps) (hd : cEps c eps ≠ 0) (hu : uIn < uEps eps)
    (hsol : IsDoubleNullSolution k Λ D Ω r φ)
    (hcover : firstStrip c Λ uIn eps ⊆ D) :
    IsDoubleNullSolution k Λ (firstStrip c Λ uIn eps) Ω r φ := by
  obtain ⟨hS,hcurve,_⟩ := rr64b1_realIndexFirstStrip hΛ he hd (uIn := uIn)
  let d := cEps c eps
  let v := epsilonSeam c Λ eps
  have hseam : v = vCurve d Λ (uEps eps) := hcurve _
  have hs : uEps eps < 0 := uEps_neg he
  have hv : v < 0 := hseam.symm ▸ xi_vCurve_neg_of_neg hd hΛ hs
  have hInv : uCurve d Λ v = uEps eps := by
    rw [hseam,Riid288.uCurve_vCurve (sq_pos_of_ne_zero hd) hΛ hs]
  have hlt : uIn < uCurve d Λ v := hInv.symm ▸ hu
  have hvle : vCurve d Λ uIn ≤ v :=
    (xi_vCurve_le_iff_le_uCurve hd hΛ (hu.trans hs) hv).2 hlt.le
  have hp : (uIn,v) ∈ regionII d Λ uIn := ⟨le_rfl,hu.trans hs,hvle,hv⟩
  have hUnique : UniqueDiffOn ℝ (firstStrip c Λ uIn eps) := by
    rw [hS]
    exact (regionIIBootXi_calculus hd hΛ hp hlt).1
  exact Model2.isDoubleNullSolution_mono hsol hcover hUnique

/-- RR-64-B1 (RR-64-B §3.3, arXiv v1 L.1657–1664): return the uniform
scalar-product estimate to the physical coordinates of the Xi equation.
The outgoing scalar derivative carries precisely the inverse-chart
Jacobian. The energy inputs remain in the normalized power chart
in which the bootstrap is run. -/
theorem rr64b1_perturbedPhysicalScalarBulk {n : ℕ} (hn : 4 ≤ n)
    {Λ L : ℝ} (hΛ : Λ < 0) (hL : 0 ≤ L) :
    ∃ C > 0, ∀ c eps : ℝ,
      c^2 = (2*(n:ℝ)-1)/(2*(n:ℝ)) → eps ∈ Ioc (0:ℝ) (1/16) →
      let d := cEps c eps
      ∀ {uIn u v δ₁ δ₂ : ℝ}, (u,v) ∈ regionII d Λ uIn →
      ∀ {f g eU eV : ℝ × ℝ → ℝ},
      let m := firstStripIndex c eps
      let a := fun t => l94VChart m (vCurve d Λ t)
      let V := l94VChart m v
      let b := fun W => uCurve d Λ (inverseVChart m W)
      let S := (fun p : ℝ × ℝ => (p.1,l94VChart m p.2)) '' regionIIUVRect d Λ uIn u v
      let map := fun p : ℝ × ℝ => (p.1,inverseVChart m p.2)
      let fU := fun p => f (map p)
      let fV := fun p => (2*m*|p.2|^(2*m-1))*g (map p)
      let β := 2-alphaC d
      ContinuousOn (fun p => |f p*g p|) (regionIIBootXi d Λ uIn u v) →
      ContinuousOn fU S → ContinuousOn fV S → ContinuousOn eU S → ContinuousOn eV S →
      (∀ p ∈ S, |fU p-eU p| ≤ L*|p.1|^(-(1:ℝ)) ∧
        |fV p-eV p| ≤ L*(|p.1|^(-(1/2:ℝ))*|p.2|^(m-1))) →
      ((∫ W in a u..V, eV (u,W)^2) +
        (∫ t in u..b V, ∫ W in a t..V, |t|⁻¹*eV (t,W)^2) ≤ |u|^δ₁) →
      (∀ W ∈ Icc (a u) V, (∫ t in u..b W, |t|^(d^2)*eU (t,W)^2) ≤ |u|^δ₂) →
      (∫ t in u..uCurve d Λ v, ∫ z in vCurve d Λ t..v, |f (t,z)*g (t,z)|) ≤
        C * (|u|^((d^2+1)/2) + |u|^(1+δ₂/2) +
          |u|^((δ₁+β)/2) + |u|^((δ₁+δ₂+1-d^2+β)/2)) := by
  obtain ⟨C,hC,hbulk⟩ := rr64b1_perturbedScalarBulk hn hΛ hL
  refine ⟨C,hC,?_⟩
  intro c eps hc he d uIn u v δ₁ δ₂ hp f g eU eV m a V b S map fU fV β
    hfg hfU hfV heU heV hleading hA1 hA2
  obtain ⟨p,hpbox,himg⟩ := Ria279.r63b3srcClipped_epsParameters8 hn hΛ hc he.1.le he.2
  have hEq : p.1 = d^2 := congrArg Prod.fst himg
  have hq : d^2 ∈ Icc (3/4:ℝ) (1-1/(2*(n:ℝ))) := hEq ▸ hpbox.1
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hq0 : 0 < d^2 := by linarith only [hq.1]
  have hq1 : d^2 < 1 := hq.2.trans_lt (sub_lt_self _ (by positivity))
  have hm : 0 < m := one_div_pos.mpr
    (show 0 < 2*(1-d^2) by linarith only [hq1])
  have hb : b V = uCurve d Λ v := by
    dsimp [b,V]
    rw [(l94Audit_realChartDiffeomorphism hm 1).leftInvOn hp.2.2.2]
  have hchange := rr64b1_realIndexBulkChart hΛ hq0 hq1 hp hfg
  have hcalc :
      (∫ t in u..uCurve d Λ v, ∫ z in vCurve d Λ t..v, |f (t,z)*g (t,z)|) =
        ∫ t in u..b V, ∫ W in a t..V, |fU (t,W)*fV (t,W)| := by
    rw [hb]
    calc
      _ = ∫ t in u..uCurve d Λ v, ∫ W in a t..V,
          (2*m*|W|^(2*m-1))*|f (t,inverseVChart m W)*g (t,inverseVChart m W)| := hchange
      _ = _ := by
        apply intervalIntegral.integral_congr
        intro t _
        apply intervalIntegral.integral_congr
        intro W _
        have hJ : 0 ≤ 2*m*|W|^(2*m-1) := by positivity
        dsimp only [fU,fV,map,Prod.snd,Prod.fst]
        rw [mul_left_comm,abs_mul (2*m*|W|^(2*m-1)),abs_of_nonneg hJ]
  rw [hcalc]
  exact hbulk c eps hc he hp hfU hfV heU heV hleading hA1 hA2

/-- RR-64-B1 (RR-64-B §3.3): close the integrated Xi error using the
four scalar bulk terms in the perturbation's actual power chart and
the geometric bulk bound in the physical chart. The coefficient is
uniform in the perturbed parameter and precedes both cutoffs. -/
theorem rr64b1_perturbedIntegratedXi {n : ℕ} (hn : 4 ≤ n)
    {Λ L CI B : ℝ} (hΛ : Λ < 0) (hL : 0 ≤ L) (hCI : 0 ≤ CI) (hB : 0 ≤ B) :
    ∃ C > 0, ∀ c eps : ℝ,
      c^2 = (2*(n:ℝ)-1)/(2*(n:ℝ)) → eps ∈ Ioc (0:ℝ) (1/16) →
      let d := cEps c eps
      ∀ {uIn u v uTilde vTilde : ℝ},
      (uTilde,vTilde) ∈ regionII d Λ uIn →
      (u,v) ∈ regionIIBootXi d Λ uIn uTilde vTilde →
      ∀ {f g eU eV I fΓ : ℝ × ℝ → ℝ},
      let m := firstStripIndex c eps
      let a := fun t => l94VChart m (vCurve d Λ t)
      let V := l94VChart m v
      let b := fun W => uCurve d Λ (inverseVChart m W)
      let S := (fun p : ℝ × ℝ => (p.1,l94VChart m p.2)) '' regionIIUVRect d Λ uIn u v
      let map := fun p : ℝ × ℝ => (p.1,inverseVChart m p.2)
      let fU := fun p => f (map p)
      let fV := fun p => (2*m*|p.2|^(2*m-1))*g (map p)
      let β := 2-alphaC d
      let δ₁ := 2+(4*m-1)/(8*m^2)
      let δ₂ := (5*m-1)/(4*m^2)
      ContinuousOn (fun p => |f p*g p|) (regionIIBootXi d Λ uIn uTilde vTilde) →
      ContinuousOn fU S → ContinuousOn fV S → ContinuousOn eU S → ContinuousOn eV S →
      (∀ p ∈ S, |fU p-eU p| ≤ L*|p.1|^(-(1:ℝ)) ∧
        |fV p-eV p| ≤ L*(|p.1|^(-(1/2:ℝ))*|p.2|^(m-1))) →
      ((∫ W in a u..V, eV (u,W)^2) +
        (∫ t in u..b V, ∫ W in a t..V, |t|⁻¹*eV (t,W)^2) ≤ |u|^δ₁) →
      (∀ W ∈ Icc (a u) V, (∫ t in u..b W, |t|^(d^2)*eU (t,W)^2) ≤ |u|^δ₂) →
      |u| ≤ 1 →
      let D := regionIIBootXi d Λ uIn uTilde vTilde
      ContinuousOn I D → ContinuousOn fΓ D →
      (∀ p ∈ D, |I p| ≤ CI*(|p.1|^(1-alphaC d) +
        ∫ z in vCurve d Λ p.1..p.2, (fΓ (p.1,z) + |f (p.1,z)*g (p.1,z)|))) →
      (∀ p ∈ D, fΓ p ≤ B*|p.1|^(d^2)*|p.2|^(-d^2)) →
      |∫ t in uCurve d Λ v..u, -I (t,v)| ≤ C*|u|^β := by
  obtain ⟨Cφ,hCφ,hbulk⟩ := rr64b1_perturbedPhysicalScalarBulk hn hΛ hL
  obtain ⟨_,_,K₀,_,hcurve⟩ := Rrx294.rrP_uniformCurveCoefficient hn hΛ
  let CΓ := B*(2*(n:ℝ))*max 1 K₀
  have hCΓ : 0 ≤ CΓ := by dsimp [CΓ]; positivity
  let C := 1+CI*((n:ℝ)+CΓ+4*Cφ)
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro c eps hc he d uIn u v uTilde vTilde ht hp f g eU eV I fΓ
    m a V b S map fU fV β δ₁ δ₂ hfg hfU hfV heU heV hleading hA1 hA2 hu
    D hI hΓ hbound hΓPointwise
  obtain ⟨p,hpbox,himg⟩ := Ria279.r63b3srcClipped_epsParameters8 hn hΛ hc he.1.le he.2
  have hEq : p.1 = d^2 := congrArg Prod.fst himg
  have hq : d^2 ∈ Icc (3/4:ℝ) (1-1/(2*(n:ℝ))) := hEq ▸ hpbox.1
  have hd0 : 0 < d^2 := by linarith only [hq.1]
  have hd := sq_pos_iff.mp hd0
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hq1 : d^2 < 1 := hq.2.trans_lt (sub_lt_self _ (by positivity))
  have hm : 2 ≤ m := by
    change 2 ≤ 1/(2*(1-d^2))
    rw [le_div_iff₀ (show 0 < 2*(1-d^2) by linarith only [hq1])]
    linarith only [hq.1]
  have hm0 : 0 < m := by linarith only [hm]
  have hδ₁ : β < δ₁ := by
    have hβ : β ≤ 2 := by
      have hα : 0 ≤ alphaC d := by unfold alphaC; positivity
      dsimp [β]
      linarith only [hα]
    have hδ : 0 < (4*m-1)/(8*m^2) := div_pos (by linarith only [hm]) (by positivity)
    exact hβ.trans_lt (by dsimp [δ₁]; linarith only [hδ])
  have hδ₂ : 0 < δ₂ := div_pos (by linarith only [hm]) (by positivity)
  have hsub : regionIIBootXi d Λ uIn u v ⊆ D := by
    intro q hq'
    have hv := hq'.2.2.2.trans hp.2.2.2
    have hu := (xi_vCurve_le_iff_le_uCurve hd hΛ hq'.1.2.1 ht.2.2.2).1
      (hq'.1.2.2.1.trans hv)
    exact ⟨hq'.1,hp.2.1.trans hq'.2.1,hu,hv⟩
  have hK : Riid288.curveK d Λ ≤ K₀ := (hcurve c eps hc he.1.le he.2).2
  have hbulkΓ := rr64b1_realIndexLapseBulk hn hd0 hq.2 hΛ hp.1 hu hB hK
    (hΓ.mono hsub) (fun p hp => hΓPointwise p (hsub hp))
  have hscalar := hbulk c eps hc he hp.1 (hfg.mono hsub) hfU hfV heU heV hleading hA1 hA2
  have hexp : alphaC d/(2*d^2) = (d^2+1)/2 := by
    unfold alphaC
    field_simp
  change (∫ t in u..uCurve d Λ v, ∫ z in vCurve d Λ t..v, |f (t,z)*g (t,z)|) ≤
    Cφ*(|u|^((d^2+1)/2)+|u|^(1+δ₂/2)+|u|^((δ₁+β)/2)+
      |u|^((δ₁+δ₂+1-d^2+β)/2)) at hscalar
  rw [← hexp, show δ₁+β = δ₁+2-alphaC d by dsimp [β]; ring,
    show δ₁+δ₂+1-d^2+β = δ₁+δ₂+1-d^2+2-alphaC d by dsimp [β]; ring] at hscalar
  exact (rr64b1_realIndexJ_fromBulkEstimates hn hq.1 hq.2 hΛ ht hCI hCφ.le hδ₁ hδ₂
    hI hΓ hfg hbound hp hu hbulkΓ hscalar hCΓ).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one)
        (Real.rpow_nonneg (abs_nonneg _) _))

end CriticalCollapse.RrChainD
