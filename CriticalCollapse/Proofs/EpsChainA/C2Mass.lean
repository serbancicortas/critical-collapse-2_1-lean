module

public import CriticalCollapse.Proofs.EpsChainA.C2Overlap

@[expose] public section
namespace CriticalCollapse.EpsChainA
open Set B0

/-- Graph node P:future-non-collapsing-proposition#hawking-mass-on-c-eps
(L2356–2357): the exact frozen mass formula, with the source error written
as 4 times the incoming radius error. No solution regularity is needed
for this algebraic consequence of the logarithmic gamma identity. -/
theorem hawkingMass_point_of_logGamma
    {D : Set (ℝ × ℝ)} {O r : ℝ × ℝ → ℝ} {p : ℝ × ℝ} {Lambda eps g : ℝ}
    (hg : 0 < g) (hge : 0 < O p/partialV D r p)
    (hlog : Real.log (O p/partialV D r p) =
      (1-eps)^2*Real.log g+eps*(2-eps)*Real.log 2) :
    hawkingMass Lambda D O r p =
      ((-2+4*(partialU D r p+1/2))/g)*(2 : ℝ)^(-eps*(2-eps))*
        g^(eps*(2-eps))-Lambda*(r p)^2+1 := by
  have hi := inverseGammaScaling hg hge hlog
  have hm : hawkingMass Lambda D O r p =
      4*partialU D r p*(O p/partialV D r p)⁻¹-Lambda*(r p)^2+1 := by
    simp only [hawkingMass,div_eq_mul_inv,mul_inv_rev,inv_inv]
    ring
  rw [hm,hi]
  ring

/-- Graph node P:future-non-collapsing-proposition#hawking-mass-on-c-eps
(L2356–2357): the complete source mass expansion on all original labels
and the whole barred cone for raw C2 solutions. Both gamma formulas are
derived from source data and chart identities. The complete integral and
error clauses of the two radius inputs are retained; their uniform
instantiation and the source development realization remain obligations.
The error coefficient 4 max(CI,CE) is independent of every cone label. -/
theorem futureNonCollapsingProposition_hawkingMassOnCEps_c2
    {n : ℕ} (hn : 1 ≤ n) {a eps Lambda vC VC V0 c CI CE : ℝ}
    {DB DE BV EV : Set (ℝ × ℝ)}
    {O r phi OE rE phiE OV rV phiV OEV rEV phiEV : ℝ × ℝ → ℝ}
    (ha : a < 0) (ha1 : |a| ≤ 1) (hc : c^2 ≤ 1)
    (hB : IsDoubleNullSolution 2 Lambda DB O r phi)
    (hE : IsDoubleNullSolution 2 Lambda DE OE rE phiE)
    (hBV : IsDoubleNullSolution 2 Lambda BV OV rV phiV)
    (hEV : IsDoubleNullSolution 2 Lambda EV OEV rEV phiEV)
    (hConeB : ∀ v ∈ Ico a 0, (a,v) ∈ DB)
    (hConeE : ∀ v ∈ Ico a 0, (a,v) ∈ DE)
    (hConeBV : ∀ V ∈ Icc VC V0, (a,V) ∈ BV)
    (hConeEV : ∀ V ∈ Icc VC V0, (a,V) ∈ EV)
    (hRadius : ∀ v ∈ Ico a 0, rE (a,v) = r (a,v))
    (hScalar : ∀ v ∈ Ico a 0, phiE (a,v) = (1-eps)*phi (a,v))
    (hRadiusV : ∀ V ∈ Icc VC V0, rEV (a,V) = rV (a,V))
    (hScalarV : ∀ V ∈ Icc VC V0, phiEV (a,V) = (1-eps)*phiV (a,V))
    (hPos : ∀ v ∈ Ico a 0, 0 < partialV DB r (a,v))
    (hPosV : ∀ V ∈ Icc VC V0, 0 < partialV BV rV (a,V))
    (hO : O (a,a) = 1) (hOE : OE (a,a) = 1)
    (hPv : partialV DB r (a,a) = 1/2)
    (hVC : VC < 0) (hV0 : 0 < V0) (hStart : a < vC) (hvC0 : vC < 0)
    (hMatch : GammaCe.inverseOutgoingChart n VC = vC)
    (hFuture : ∃ U : Set (ℝ × ℝ), IsOpen U ∧
      DE = U ∩ {p | a ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 < 0})
    (hChart : ∀ p ∈ DE, vC ≤ p.2 →
      (p.1,b0Vchart n p.2) ∈ EV ∧
      rEV (p.1,b0Vchart n p.2) = rE p ∧
      phiEV (p.1,b0Vchart n p.2) = phiE p ∧
      OEV (p.1,b0Vchart n p.2) = GammaCe.outgoingJacobian n (b0Vchart n p.2)*OE p)
    (hBackgroundChart : ∀ v ∈ Ico vC 0,
      rV (a,b0Vchart n v) = r (a,v) ∧
      phiV (a,b0Vchart n v) = phi (a,v) ∧
      OV (a,b0Vchart n v) = GammaCe.outgoingJacobian n (b0Vchart n v)*O (a,v))
    (hInteriorTrace : ∀ v ∈ Icc a vC,
      partialU DE rE (a,v) = -1/2+
        ∫ t in a..v, Lambda/2*(2 : ℝ)^(eps*(2-eps))*
          (O (a,t)/partialV DB r (a,t))^((1-eps)^2)*r (a,t)*partialV DB r (a,t) ∧
      |partialU DE rE (a,v)+1/2| ≤ CI*|a|^2)
    (hExteriorTrace : ∀ V ∈ Icc VC V0, ∃ eI : ℝ,
      |eI| ≤ CI*|a|^2 ∧
      partialU EV rEV (a,V) = -1/2+
        (∫ t in VC..V, Lambda/2*(2 : ℝ)^(eps*(2-eps))*
          (OV (a,t)/partialV BV rV (a,t))^((1-eps)^2)*rV (a,t)*partialV BV rV (a,t))+eI ∧
      |partialU EV rEV (a,V)+1/2| ≤ CE*|a|^(c^2+1)) :
    ∃ eIn eOut : ℝ → ℝ,
      (∀ v ∈ Ico a 0,
        |eIn v| ≤ (4*max CI CE)*|a|^(c^2+1) ∧
        hawkingMass Lambda DE OE rE (a,v) =
          ((-2+eIn v)/(O (a,v)/partialV DB r (a,v)))*
            (2 : ℝ)^(-eps*(2-eps))*(O (a,v)/partialV DB r (a,v))^(eps*(2-eps))-
              Lambda*(r (a,v))^2+1) ∧
      (∀ V ∈ Icc VC V0,
        |eOut V| ≤ (4*max CI CE)*|a|^(c^2+1) ∧
        hawkingMass Lambda EV OEV rEV (a,V) =
          ((-2+eOut V)/(OV (a,V)/partialV BV rV (a,V)))*
            (2 : ℝ)^(-eps*(2-eps))*(OV (a,V)/partialV BV rV (a,V))^(eps*(2-eps))-
              Lambda*(rV (a,V))^2+1) := by
  have hvC : vC ∈ Ico a 0 := ⟨hStart.le,hvC0⟩
  have hVV : VC < V0 := hVC.trans hV0
  have hSource := sourceChart_cone_c2 hn hB hE hBV hEV hConeB hConeE hConeBV hConeEV
    hvC hVC hV0 hStart hMatch hFuture hChart hBackgroundChart
  have hMatchV : b0Vchart n vC = VC := by
    rw [← hMatch,GammaCe.inverseOutgoingChart_eq_b0vOfV,b0Vchart_b0vOfV hn hVC]
  have hGI : ∀ v ∈ Ico a 0,
      Real.log (OE (a,v)/partialV DE rE (a,v)) =
        (1-eps)^2*Real.log (O (a,v)/partialV DB r (a,v))+eps*(2-eps)*Real.log 2 ∧
      0 < OE (a,v)/partialV DE rE (a,v) := by
    intro v hv
    have hb : a < v/2 := by linarith only [hv.1,hv.2]
    have hsub : Icc a (v/2) ⊆ Ico a 0 := by
      intro t ht
      exact ⟨ht.1,ht.2.trans_lt (by linarith only [hv.2])⟩
    have hv' : v ∈ Icc a (v/2) := ⟨hv.1,by linarith only [hv.2]⟩
    have hBcone := fun t ht => hConeB t (hsub ht)
    have hEcone := fun t ht => hConeE t (hsub ht)
    have hrad := fun t ht => hRadius t (hsub ht)
    have hphi := fun t ht => hScalar t (hsub ht)
    have hpos := fun t ht => hPos t (hsub ht)
    have hg := gammaFormulaOnCEps_c2 hb hB hE hBcone hEcone hrad hphi hpos hO hOE hPv v hv'
    have hd := (cone_partials_c2 hb hB hE hBcone hEcone hrad hphi v hv').1
    refine ⟨hg.1,?_⟩
    rw [hd]
    exact div_pos (hE.2.2.2.2.2.1 _ (hConeE v hv)) (hPos v hv)
  have hLog0 : Real.log (OEV (a,VC)/partialV EV rEV (a,VC)) =
      (1-eps)^2*Real.log (OV (a,VC)/partialV BV rV (a,VC))+eps*(2-eps)*Real.log 2 := by
    have hs := hSource vC ⟨le_rfl,hvC0⟩
    rw [hMatchV] at hs
    rw [← hs.2.2.2.2.2.2,← hs.2.2.2.2.2.1]
    exact (hGI vC hvC).1
  have hGV := gammaFormulaOnCEps_exterior_c2 hVV hBV hEV hConeBV hConeEV
    hRadiusV hScalarV hPosV hLog0
  have hPV : ∀ V ∈ Icc VC V0, partialV EV rEV (a,V) = partialV BV rV (a,V) := by
    intro V hV
    simpa only [one_mul] using GammaCe.partialV_eq_of_scaled_cone_data hVV hConeBV hConeEV
      (hBV.2.2.2.1.differentiableOn (by norm_num))
      (hEV.2.2.2.1.differentiableOn (by norm_num))
      (c := 1) (fun t ht => by simpa only [one_mul] using hRadiusV t ht) hV
  have hCI : 0 ≤ CI := nonneg_of_mul_nonneg_left
    ((abs_nonneg _).trans (hInteriorTrace a ⟨le_rfl,hStart.le⟩).2)
    (sq_pos_of_pos (abs_pos.mpr ha.ne))
  have hpow : |a|^(2 : ℕ) ≤ |a|^(c^2+1) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge (abs_pos.mpr ha.ne) ha1
      (by linarith : c^2+1 ≤ (2 : ℝ))
  let eI := fun v => 4*(partialU DE rE (a,v)+1/2)
  let eO := fun V => 4*(partialU EV rEV (a,V)+1/2)
  have hI : ∀ v ∈ Icc a vC,
      |eI v| ≤ (4*max CI CE)*|a|^(c^2+1) ∧
      hawkingMass Lambda DE OE rE (a,v) =
        ((-2+eI v)/(O (a,v)/partialV DB r (a,v)))*
          (2 : ℝ)^(-eps*(2-eps))*(O (a,v)/partialV DB r (a,v))^(eps*(2-eps))-
            Lambda*(r (a,v))^2+1 := by
    intro v hv
    have hv' : v ∈ Ico a 0 := ⟨hv.1,hv.2.trans_lt hvC0⟩
    refine ⟨?_,?_⟩
    · dsimp only [eI]
      rw [abs_mul,abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      have hh := (hInteriorTrace v hv).2.trans (mul_le_mul_of_nonneg_left hpow hCI)
      have hh' := hh.trans (mul_le_mul_of_nonneg_right (le_max_left CI CE)
        (Real.rpow_nonneg (abs_nonneg a) (c^2+1)))
      nlinarith only [mul_le_mul_of_nonneg_left hh' (by norm_num : (0 : ℝ) ≤ 4)]
    · have hm := hawkingMass_point_of_logGamma (Lambda := Lambda)
        (div_pos (hB.2.2.2.2.2.1 _ (hConeB v hv')) (hPos v hv')) (hGI v hv').2 (hGI v hv').1
      rw [hRadius v hv'] at hm
      exact hm
  have hO' : ∀ V ∈ Icc VC V0,
      |eO V| ≤ (4*max CI CE)*|a|^(c^2+1) ∧
      hawkingMass Lambda EV OEV rEV (a,V) =
        ((-2+eO V)/(OV (a,V)/partialV BV rV (a,V)))*
          (2 : ℝ)^(-eps*(2-eps))*(OV (a,V)/partialV BV rV (a,V))^(eps*(2-eps))-
            Lambda*(rV (a,V))^2+1 := by
    intro V hV
    obtain ⟨_eI,_hI,_hInt,hh⟩ := hExteriorTrace V hV
    refine ⟨?_,?_⟩
    · dsimp only [eO]
      rw [abs_mul,abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      have hh' := hh.trans (mul_le_mul_of_nonneg_right (le_max_right CI CE)
        (Real.rpow_nonneg (abs_nonneg a) (c^2+1)))
      nlinarith only [mul_le_mul_of_nonneg_left hh' (by norm_num : (0 : ℝ) ≤ 4)]
    · have hge : 0 < OEV (a,V)/partialV EV rEV (a,V) := by
        rw [hPV V hV]
        exact div_pos (hEV.2.2.2.2.2.1 _ (hConeEV V hV)) (hPosV V hV)
      have hm := hawkingMass_point_of_logGamma (Lambda := Lambda)
        (div_pos (hBV.2.2.2.2.2.1 _ (hConeBV V hV)) (hPosV V hV)) hge (hGV V hV).1
      rw [hRadiusV V hV] at hm
      exact hm
  refine ⟨fun v => if v ≤ vC then eI v else eO (b0Vchart n v),eO,?_,hO'⟩
  intro v hv
  by_cases hle : v ≤ vC
  · simp only [ite_eq_left hle]
    exact hI v ⟨hv.1,hle⟩
  · simp only [ite_eq_right hle]
    have hv' : v ∈ Ico vC 0 := ⟨(lt_of_not_ge hle).le,hv.2⟩
    have hs := hSource v hv'
    have hh := hO' (b0Vchart n v) hs.1
    rw [← hs.2.2.2.2.1,← hs.2.2.2.2.2.1,(hBackgroundChart v hv').1] at hh
    exact hh

end CriticalCollapse.EpsChainA
