module

public import CriticalCollapse.Proofs.H4Glue.Crunchy1InteriorInstance
public import CriticalCollapse.Proofs.H4Glue.Crunchy1ExteriorInstance
public import CriticalCollapse.Proofs.H4Glue.AreaFromTraces
public import CriticalCollapse.Proofs.H4Glue.ConePasting
public import CriticalCollapse.Proofs.H4Glue.ConeAbsoluteContinuity
public import CriticalCollapse.Proofs.H4Glue.SingularIntegral
public import CriticalCollapse.Proofs.MgEndA.RadiusBase

@[expose] public section
set_option autoImplicit false
namespace CriticalCollapse.H4Glue
open Set MeasureTheory CextO Upg277 B0.Hyp51 intervalIntegral B0x287
open scoped ENNReal ContDiff

/-- Graph nodes H4-AREA, H4-RII#exponent-bookkeeping, H4-RII, H4-EXT,
H4-GLUE#ac-pasting and H4-GLUE (H4-CHECK L31–49,165–273): construct
one actual background using the landed B0-BG export and prove every source
regularity clause on those same fields. The common cutoffs and exterior
coefficient precede all cones, fields and epsilon. No predecessor hypothesis,
initial jet assumption or independent H4 estimate occurs in the statement. -/
theorem h4Area_glue_source (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0) :
    let w := (2*(n:ℝ)-1)/(2*(n:ℝ))+1
    ∃ U > 0, ∃ B > 0, ∃ K > 0,
    ∀ uin (huin : uin ∈ Ico (-U) 0), ∀ V0 (hV0 : V0 ∈ Ioc 0 B),
    ∃ Ω r φ : ℝ × ℝ → ℝ,
    let Ωuv := paperLapse n Ω
    let ruv := fun p => r (B0.toUV n p)
    let φuv := fun p => φ (B0.toUV n p)
    let Q := h4ExteriorRectangle uin V0 huin.2 hV0.1
    IsDoubleNullSolution 3 Λ (B0.b0P n uin V0) Ω r φ ∧
    (∀ u ∈ Ico uin 0,
((∃ E : ℝ, 0 < E ∧ ∀ V ∈ Ico (B0.b0VC n Λ u) 0,
      (∫ t in u..(fun V => uCurve (Elem.b0c n) Λ (-|V|^(2*n))) V, |((partialV (B0.toUV n '' B0.regionII n Λ uin))^[3]
        (fun p => partialV (B0.toUV n '' B0.regionII n Λ uin) r p*partialU (B0.toUV n '' B0.regionII n Λ uin) φ p/(2*Real.sqrt (r p)))) (t,V)|) ≤
        E*((((h4RiiMonomials n).map
          (fun m => if 0 < m.1+1 then |u|^(m.1+1) else 1)).sum)+|V|^(h4RiiBeta n))) ∧
    (∀ N : ℝ, 4 ≤ N → ∀ m ∈ h4RiiMonomials N,
      m.1+1 ≠ 0 ∧ (m ≠ (-(3/2),N-3,0) → 0 ≤ h4RiiIntegratedExponent N m)) ∧
    (∀ N : ℝ, 4 ≤ N →
      (-(3/2),N-3,0) ∈ h4RiiMonomials N ∧
      h4RiiIntegratedExponent N (-(3/2),N-3,0) = (4*N^2-19*N+3)/(6*N-1)) ∧
    (∃ B : ℝ, 0 < B ∧ ∀ V ∈ Ico (B0.b0VC n Λ u) 0,
      (∫ t in u..(fun V => uCurve (Elem.b0c n) Λ (-|V|^(2*n))) V, |((partialV (B0.toUV n '' B0.regionII n Λ uin))^[3]
        (fun p => partialV (B0.toUV n '' B0.regionII n Λ uin) r p*partialU (B0.toUV n '' B0.regionII n Λ uin) φ p/(2*Real.sqrt (r p)))) (t,V)|) ≤
        B*(1+|V|^(min (0:ℝ) (h4RiiBeta n))))) ∧
    (∃ C_u : ℝ, 0 < C_u ∧ ∀ V ∈ Ico (B0.b0VC n Λ u) 0,
      |iteratedDerivWithin 4 (fun W => φ (u,W)) (Icc (B0.b0VC n Λ u) 0) V| ≤
        C_u*(1+|V|^(min (0:ℝ) ((4*(n:ℝ)^2-19*(n:ℝ)+3)/(6*(n:ℝ)-1))))) ∧
    (n=4 → ∃ C_u : ℝ, 0 < C_u ∧ ∀ V ∈ Ico (B0.b0VC n Λ u) 0,
      |iteratedDerivWithin 4 (fun W => φ (u,W)) (Icc (B0.b0VC n Λ u) 0) V| ≤
        C_u*(1+|V|^(-(9/23:ℝ)))) ∧
    (5 ≤ n → ∃ C_u : ℝ, 0 < C_u ∧ ∀ V ∈ Ico (B0.b0VC n Λ u) 0,
      |iteratedDerivWithin 4 (fun W => φ (u,W)) (Icc (B0.b0VC n Λ u) 0) V| ≤ C_u)) ∧
    (ContinuousOn (fun p : ℝ × ℝ => ∫ t in p.1..0, v Q 3
        (fun q => partialV Q.domain r q*partialU Q.domain φ q/(2*Real.sqrt (r q))) (t,p.2)) Q.domain ∧
      ∀ u ∈ Ico uin 0,
        ContDiffOn ℝ 4 (fun V => φ (u,V)) (Icc 0 V0) ∧
        ContinuousOn (iteratedDerivWithin 4 (fun V => φ (u,V)) (Icc 0 V0)) (Icc 0 V0) ∧
        ∀ V ∈ Icc 0 V0,
          (iteratedDerivWithin 3
            (fun v => Real.sqrt (r (u,v))*derivWithin (fun t => φ (u,t)) (Icc 0 V0) v) (Icc 0 V0) V =
              ∫ t in u..0, v Q 3
                (fun q => partialV Q.domain r q*partialU Q.domain φ q/(2*Real.sqrt (r q))) (t,V)) ∧
          |iteratedDerivWithin 3
            (fun v => Real.sqrt (r (u,v))*derivWithin (fun t => φ (u,t)) (Icc 0 V0) v) (Icc 0 V0) V| ≤
              K*|u|^(4*w+1/2) ∧
          |iteratedDerivWithin 4 (fun v => φ (u,v)) (Icc 0 V0) V| ≤ K*|u|^(4*w) ∧
          HasDerivWithinAt
            (iteratedDerivWithin 2
              (fun v => Real.sqrt (r (u,v))*derivWithin (fun t => φ (u,t)) (Icc 0 V0) v) (Icc 0 V0))
            (∫ t in u..0, v Q 3
              (fun q => partialV Q.domain r q*partialU Q.domain φ q/(2*Real.sqrt (r q))) (t,V))
            (Icc 0 V0) V) ∧
    ∀ ε : ℝ, 0 < ε → uin ≤ Elem.uEps ε →
    (let J := Icc 0 (forwardRadius r V0 ε)
    let f := forwardDatum n r φ V0 ε
    ContDiffOn ℝ 3 f J ∧
    (∃ K : ℝ, ∀ x ∈ J, ∀ y ∈ J,
      |iteratedDerivWithin 3 f J x-iteratedDerivWithin 3 f J y| ≤ K*|x-y|^forwardHolderExponent n) ∧
    AbsolutelyContinuousOnInterval (iteratedDerivWithin 3 f J) 0 (forwardRadius r V0 ε) ∧
    (∀ j : ℕ, j ≤ 4 → MemLp (iteratedDerivWithin j f J) 2 (volume.restrict J)) ∧
    (∀ j : ℕ, j < 4 → ∀ ψ : ℝ → ℝ, ContDiffOn ℝ 1 ψ J → ψ 0=0 → ψ (forwardRadius r V0 ε)=0 →
      (∫ x in 0..forwardRadius r V0 ε, iteratedDerivWithin j f J x*derivWithin ψ J x) =
        -(∫ x in 0..forwardRadius r V0 ε, iteratedDerivWithin (j+1) f J x*ψ x)) ∧
    (∀ j : ℕ, j ≤ 4 → IntegrableOn (fun r => (1+r^2)^j*(iteratedDerivWithin j f J r)^2*r) J) ∧
    (∀ p : ℝ, 0 < p → p < 23/9 → MemLp (iteratedDerivWithin 4 f J)
      (ENNReal.ofReal p) (volume.restrict J)) ∧
    (n=4 → ∃ C : ℝ, 0 ≤ C ∧ ∀ V ∈ forwardConeInterval n V0 ε,
      |iteratedDerivWithin 4 (fun W => φ (Elem.uEps ε,W)) (forwardConeInterval n V0 ε) V| ≤
        C*(1+|V|^(-(9/23:ℝ)))) ∧
    ContDiffOn ℝ (⊤ : ℕ∞) f (Ico 0 (r (Elem.uEps ε,0)))) ∧
    (let u := Elem.uEps ε
    let a := B0.b0VC n Λ u
    let f := fun V => φ (u,V)
    let g := iteratedDerivWithin 3 f (Icc a V0)
    let g4 := iteratedDerivWithin 4 f (Icc a V0)
    ContDiffOn ℝ 3 f (Icc a V0) ∧
    ContinuousOn g (Icc a V0) ∧
    ContDiffOn ℝ 1 g (Ico a 0) ∧ ContDiffOn ℝ 1 g (Icc 0 V0) ∧
    AbsolutelyContinuousOnInterval g a V0 ∧
    MemLp g4 2 (volume.restrict (Icc a V0)) ∧
    (5 ≤ n → MemLp g4 ⊤ (volume.restrict (Icc a V0))) ∧
    (∃ K : ℝ, 0 ≤ K ∧ ∀ x ∈ Icc a V0, ∀ y ∈ Icc a V0,
      |∫ s in x..y, (1+|s|^(-(9/23:ℝ)))| ≤ K*|x-y|^(14/23:ℝ)) ∧
    (∃ K : ℝ, ∀ x ∈ Icc a V0, ∀ y ∈ Icc a V0,
      |g x-g y| ≤ K*|x-y|^forwardHolderExponent n) ∧
    (∀ ψ : ℝ → ℝ, ContDiffOn ℝ 1 ψ (Icc a V0) → ψ a=0 → ψ V0=0 →
      (∫ x in a..V0, g x*derivWithin ψ (Icc a V0) x) = -(∫ x in a..V0, g4 x*ψ x)) ∧
    (n=4 → ∀ p : ℝ, 0 < p → p < 23/9 →
      MemLp g4 (ENNReal.ofReal p) (volume.restrict (Icc a V0)))) ∧
    (ContDiffOn ℝ (⊤ : ℕ∞) Ωuv (B0.b0D uin) ∧
    ContDiffOn ℝ (⊤ : ℕ∞) ruv (B0.b0D uin) ∧
    ContDiffOn ℝ (⊤ : ℕ∞) φuv (B0.b0D uin) ∧
    (∀ p ∈ B0.b0D uin, 0 < partialV (B0.b0D uin) ruv p) ∧
    ContDiffOn ℝ (⊤ : ℕ∞) (forwardDatum n r φ V0 ε) (Ico 0 (r (Elem.uEps ε,0))) ∧
    0 < r (Elem.uEps ε,0) ∧
    ContDiffWithinAt ℝ (⊤ : ℕ∞) (forwardDatum n r φ V0 ε) (Ico 0 (r (Elem.uEps ε,0))) 0) := by
  dsimp only
  obtain ⟨U,B,κ,CE,CI,hU,hB,hκ,hCE,hCI,H⟩ := B0ChainC.b0Bg_source n hn Λ hΛ
  let C := CI+CE*(1+κ/2)+2
  have hC : 2 ≤ C := by dsimp only [C]; nlinarith only [hCI,hCE,hκ]
  have hCp : 0 < C := by linarith only [hC]
  have hIC : CI ≤ C := by dsimp only [C]; nlinarith only [hCE,hκ]
  have hEC : CE ≤ C := by dsimp only [C]; nlinarith only [hCI,hCE,hκ]
  have hκC : CE*(κ/2) ≤ C := by dsimp only [C]; linarith only [hCI,hCE]
  let w := (2*(n:ℝ)-1)/(2*(n:ℝ))+1
  have hw : 0 < w := by
    have hnR : (4:ℝ) ≤ n := by exact_mod_cast hn
    have hq : 0 < (2*(n:ℝ)-1)/(2*(n:ℝ)) := div_pos (by linarith) (by positivity)
    dsimp only [w]
    linarith only [hq]
  let δ := (1/(4*C))^(w⁻¹)
  have hδ : 0 < δ := Real.rpow_pos_of_pos (by positivity) _
  have hδpow : δ^w = 1/(4*C) := Real.rpow_inv_rpow (by positivity) hw.ne'
  let P := Elem.b0K n Λ ^ (-(1/(Elem.b0c n^2+1)))
  have hP : 0 < P := Real.rpow_pos_of_pos (Elem.b0K_pos n hΛ) _
  let hc := (Elem.b0Par_c_sq_mem n hn).2 (Elem.b0Par_c_sq_mem n hn).1
  let UF := R1fu287.r1fU_UF Λ hΛ (Elem.b0c n) hc.1 hc.2
  have hUF : 0 < UF := (R1fu287.r1fU Λ hΛ (Elem.b0c n) hc.1 hc.2).2.2.2.2.1
  let U' := min U (min δ (min (P/2) (min UF 1)))
  have hU' : 0 < U' := lt_min hU (lt_min hδ (lt_min (half_pos hP) (lt_min hUF zero_lt_one)))
  have hU'U : U' ≤ U := min_le_left _ _
  have hU'δ : U' ≤ δ := (min_le_right _ _).trans (min_le_left _ _)
  have hU'P : U' ≤ P/2 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hU'F : U' ≤ UF := (min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _)))
  have hU'1 : U' ≤ 1 := (min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_right _ _)))
  let K := 1+(100*C^12)/(4*w-1/2+1)+8*(max (2*C^8) ((100*C^12)/(4*w-1/2+1)))^3
  have hden : 0 < 4*w-1/2+1 := by linarith only [hw]
  have hK : 0 < K := by dsimp only [K]; positivity
  refine ⟨U',hU',B,hB,K,hK,?_⟩
  intro uin huin V0 hV0
  have huOld : |uin| ≤ U := by rw [abs_of_neg huin.2]; linarith only [huin.1,hU'U]
  have huin1 : |uin| ≤ 1 := by rw [abs_of_neg huin.2]; linarith only [huin.1,hU'1]
  have hsmall : C*|uin|^w ≤ 1/4 := by
    have habs : |uin| ≤ δ := by rw [abs_of_neg huin.2]; linarith only [huin.1,hU'δ]
    have hp := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (abs_nonneg uin) habs hw.le) hCp.le
    rw [hδpow] at hp
    have heq : C*(1/(4*C)) = 1/4 := by field_simp
    exact heq ▸ hp
  have hP1 : |uin| < P := by rw [abs_of_neg huin.2]; linarith only [huin.1,hU'P,hP]
  obtain ⟨Ω,r,φ,hSOL,hmono,hext,hrpos,hdata,_hci,_hce,h41,h51⟩ := H uin V0 huOld huin.2 hV0.1 hV0.2
  obtain ⟨hsoluv,hchart,hcentreSource,hsmooth⟩ := h4Background_native_chart hn huin.2 hV0.1 hSOL
  have hII (u : ℝ) (hu : u ∈ Ico uin 0) :=
    h4Rii_source_instance hn hΛ hu hV0.1 huin1
      (by change -UF ≤ u; linarith only [huin.1,hU'F,hu.1])
      hP1 hCI hIC hC hsmall hSOL hmono h41.1
      (fun p hp => ⟨(h41.2.1 p hp).1,(h41.2.1 p hp).2.1⟩)
  have hExt := h4Ext_source_instance hn huin.2 hV0.1 rfl hκ hCE hC hEC hκC hsmall hSOL.1 h51
  refine ⟨Ω,r,φ,hSOL.1,hII,hExt.2,?_⟩
  intro ε hε hcone
  have hu : Elem.uEps ε ∈ Ico uin 0 := ⟨hcone,Elem.uEps_neg hε⟩
  have hRII := (hII (Elem.uEps ε) hu).2
  have hrad := MgEndA.mgAppData_radiusV_of_inputs hn hΛ huin.2 hV0.1 hSOL hext hε hu
  let u := Elem.uEps ε
  let a := B0.b0VC n Λ u
  let f := fun V => φ (u,V)
  have ha : a < 0 := B0.b0Vchart_neg (B0.b0vC_neg n hΛ hu.2)
  have hPcurve := (Elem.b0Par_P1 n hn hΛ huin.2).2 hP1 u hu
  have hcentre : B0.b0VGamma n u ≤ a :=
    (B0.b0Vchart_le_iff (by omega) hu.2 (B0.b0vC_neg n hΛ hu.2)).2 hPcurve.le
  have hmap : MapsTo (fun V => (u,V)) (Icc a V0) (B0.b0P n uin V0) :=
    fun _ hV => ⟨hu.1,hu.2,hcentre.trans hV.1,hV.2⟩
  have hglobal : ContDiffOn ℝ 3 f (Icc a V0) :=
    hSOL.1.2.2.2.2.1.comp (contDiffOn_const.prodMk contDiffOn_id) hmap
  have hnegmap : MapsTo (fun V => (u,V)) (Ico a 0)
      (B0.toUV n '' B0.b0D uin) := by
    rw [B0.toUV_image_b0D (by omega)]
    exact fun _ hV => ⟨hu.1,hu.2,hcentre.trans hV.1,hV.2⟩
  have hleft4 : ContDiffOn ℝ 4 f (Ico a 0) :=
    (hsmooth.2.2.of_le (by simp)).comp (contDiffOn_const.prodMk contDiffOn_id) hnegmap
  have hfullmap : MapsTo (fun V => (u,V)) (forwardConeInterval n V0 ε) (B0.b0P n uin V0) :=
    fun _ hV => ⟨hu.1,hu.2,hV.1,hV.2⟩
  have hnegfullmap : MapsTo (fun V => (u,V)) (Ico (B0.b0VGamma n u) 0)
      (B0.toUV n '' B0.b0D uin) := by
    rw [B0.toUV_image_b0D (by omega)]
    exact fun _ hV => ⟨hu.1,hu.2,hV.1,hV.2⟩
  have hrs := hsmooth.2.1.comp (contDiffOn_const.prodMk contDiffOn_id) hnegfullmap
  have hφs := hsmooth.2.2.comp (contDiffOn_const.prodMk contDiffOn_id) hnegfullmap
  have hφ : ContDiffOn ℝ 3 f (forwardConeInterval n V0 ε) :=
    hSOL.1.2.2.2.2.1.comp (contDiffOn_const.prodMk contDiffOn_id) hfullmap
  have he := hExt.2.2 u hu
  have hnegative := h4Rii_bound_for_pasting hn hRII.1
  have hpositive : ∃ B : ℝ, 0 ≤ B ∧ ∀ V ∈ Ioc 0 V0,
      |iteratedDerivWithin 4 f (Icc 0 V0) V| ≤ B := by
    refine ⟨K*|u|^(4*w),by positivity,?_⟩
    intro V hV
    exact (he.2.2 V ⟨hV.1.le,hV.2⟩).2.2.1
  have hArea := h4Area_of_trace_inputs hε hV0.1 hrad.2.1 hrad.2.2.2.1
    (fun V hV => (hrad.2.2.1 V hV).2) hφ he.1 a ha hcentre hnegative hpositive hrs hφs
  have hglue := h4Glue_cone_of_inputs ha hV0.1 hglobal hleft4 he.1 hnegative hpositive
  have hac := h4Glue_acPasting_cone_of_inputs ha hV0.1 hglobal hleft4 he.1 hnegative hpositive
  have hsmArea := Upg277.h4Area_forwardDatum_smooth_of_interior_inputs hε hV0.1
    (hrad.2.1.of_le (by norm_num)) hrad.2.2.2.1
    (fun V hV => (hrad.2.2.1 V hV).2) hrs hφs
  have hzero : 0 < r (u,0) := by
    have hz := hrad.1 (show B0.b0VGamma n u ∈ forwardConeInterval n V0 ε from
      ⟨le_rfl,(B0.b0Vchart_neg (n := n) hu.2).le.trans hV0.1.le⟩)
      (show (0:ℝ) ∈ forwardConeInterval n V0 ε from ⟨(B0.b0Vchart_neg (n := n) hu.2).le,hV0.1.le⟩)
      (B0.b0Vchart_neg (n := n) hu.2)
    change r (u,B0.b0VGamma n u) < r (u,0) at hz
    rw [(hcentreSource u hu).1] at hz
    exact hz
  refine ⟨hArea,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact ⟨hglobal,hglue.1,hglue.2.1,hglue.2.2.1,hglue.2.2.2.1,hglue.2.2.2.2.1,
      fun hn5 => hglue.2.2.2.2.2.1 (by omega),h4Glue_singular_integral ha hV0.1,
      hglue.2.2.2.2.2.2.1,hglue.2.2.2.2.2.2.2,hac.2.2.2.1⟩
  · exact contDiffOn_infty.mpr (fun k => (hSOL.2.1 k).1)
  · exact contDiffOn_infty.mpr (fun k => (hSOL.2.1 k).2.1)
  · exact contDiffOn_infty.mpr (fun k => (hSOL.2.1 k).2.2)
  · intro p hp
    exact lt_of_lt_of_le (by norm_num : (0:ℝ)<1/2) (hmono p hp).2.1
  · exact hsmArea
  · exact hzero
  · exact hsmArea 0 ⟨le_rfl,hzero⟩

end CriticalCollapse.H4Glue
