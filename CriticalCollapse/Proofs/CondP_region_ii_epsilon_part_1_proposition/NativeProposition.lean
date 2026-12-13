module

public import CriticalCollapse.Proofs.Skel.P_region_ii_epsilon_part_1_proposition
public import CriticalCollapse.Proofs.CondP_region_ii_epsilon_part_1_proposition.NativeAnalyticPackage
public import CriticalCollapse.Proofs.CondP_region_ii_epsilon_part_1_proposition.NativeExistence

@[expose] public section
namespace CriticalCollapse.Cond
open Set B0 B0x287 Elem Geom NCData Rrx294
open scoped Classical
set_option autoImplicit false

/-- Proposition 6.4 on a single maximal mixed development. -/
theorem P_region_ii_epsilon_part_1_proposition_of_skel
    (h_P_region_ii_epsilon_part_1_proposition_bondi_c2_differences :
      Skel.P_region_ii_epsilon_part_1_proposition_bondi_c2_differences)
    (h_P_region_ii_epsilon_part_1_proposition_c_in_convergence :
      Skel.P_region_ii_epsilon_part_1_proposition_c_in_convergence)
    (h_P_region_ii_epsilon_part_1_proposition_c1_difference_double_null :
      Skel.P_region_ii_epsilon_part_1_proposition_c1_difference_double_null)
    (h_P_region_ii_epsilon_part_1_proposition_difference_bootstrap_closure :
      Skel.P_region_ii_epsilon_part_1_proposition_difference_bootstrap_closure)
    (h_P_region_ii_epsilon_part_1_proposition_existence_and_c3_uV_eps :
      Skel.P_region_ii_epsilon_part_1_proposition_existence_and_c3_uV_eps)
    (h_RIIE1_E : Skel.RIIE1_E) : Skel.P_region_ii_epsilon_part_1_proposition := by
  intro n hn c hc hcn Λ hΛ
  have hsq := hcn.trans (b0c_sq_eq n hn).symm
  have eq : c = b0c n := by
    have z : (c-b0c n)*(c+b0c n)=0 := by nlinarith only [hsq]
    exact sub_eq_zero.mp ((mul_eq_zero.mp z).resolve_right (add_pos hc (b0Par_c_pos n hn)).ne')
  subst c
  obtain ⟨C₂₃,h₂₃,Cγ,hγ,Cd,hd,Cr,hr,Cu,hu,lo,hl,hi,hh,C,hC,B,hB,J₀,hJ,C_B,hCB,ηe,he,lim,Ex⟩ :=
    firstStrip_nativeQuantitativeExistence h_P_region_ii_epsilon_part_1_proposition_existence_and_c3_uV_eps
      n hn (b0c n) hc hcn Λ hΛ
  obtain ⟨ηa,ha,_,An⟩ := firstStrip_nativeAnalyticPackage h_RIIE1_E
    h_P_region_ii_epsilon_part_1_proposition_difference_bootstrap_closure
    h_P_region_ii_epsilon_part_1_proposition_c1_difference_double_null
    h_P_region_ii_epsilon_part_1_proposition_bondi_c2_differences
    h_P_region_ii_epsilon_part_1_proposition_c_in_convergence hn hΛ
  refine ⟨C₂₃,h₂₃,Cγ,hγ,Cd,hd,Cr,hr,Cu,hu,lo,hl,hi,hh,C,hC,B,hB,J₀,hJ,C_B,hCB,
    min ηe ηa,lt_min he ha,(min_le_left _ _).trans lim,?_⟩
  intro η hη Cbg hCbg
  obtain ⟨Ue,hUe,V,hV,Ee,hEe,eCap,Ex⟩ := Ex η ⟨hη.1,hη.2.trans (min_le_left _ _)⟩ Cbg hCbg
  obtain ⟨Cdiff,hDiff,Ua,hUa,Ea,hEa,An⟩ := An η ⟨hη.1,hη.2.trans (min_le_right _ _)⟩
  refine ⟨Cdiff,hDiff,min Ue Ua,lt_min hUe hUa,V,hV,min Ee Ea,lt_min hEe hEa,(min_le_left _ _).trans eCap,?_⟩
  intro a hIn
  obtain ⟨C_in,hCin,Ex⟩ := Ex a ⟨(neg_le_neg (min_le_left _ _)).trans hIn.1,hIn.2⟩
  refine ⟨C_in,hCin,?_⟩
  intro V₀ hV₀ Ω rb φb ΩV rV φV bg RIbg DB P rb' φb'
  obtain ⟨es,hes,ls,Ex⟩ := Ex V₀ hV₀ Ω rb φb ΩV rV φV bg
  obtain ⟨ea,hea,la,Cconv,hConv,An⟩ := An a ⟨(neg_le_neg (min_le_right _ _)).trans hIn.1,hIn.2⟩
    V₀ hV₀.1 Cbg Ω rb φb ΩV rV φV bg
  refine ⟨min es ea,lt_min hes hea,le_min (le_min ((min_le_left _ _).trans (ls.trans (min_le_left _ _)))
    ((min_le_right _ _).trans (la.trans (min_le_left _ _)))) ((min_le_left _ _).trans (ls.trans (min_le_right _ _))),
    Cconv,hConv,?_⟩
  intro ε hε t d α b m β K S I X
  obtain ⟨hd,smooth,neg,ηM,XL,Ωm,rm,φm,mixed,dev,maximal,ui,subI,centre,tr,full,subS,unionSol,
    strip,power,pos,en,rr,met,fr,source,z,hz,srcI,srcE,sΩ,sr,sf,mΩ,mr,mf,hH,maps,uh,endp,
    anomaly,hat,high,cont,transfer,cancel,jump,seam,jet₀,jet₁,jet₂,jet₃,radreg,rad⟩ :=
    Ex ε ⟨hε.1,hε.2.trans_le (min_le_left _ _)⟩
  obtain ⟨hK,centers,run⟩ := An ε ⟨hε.1,hε.2.trans_le (min_le_right _ _)⟩
  obtain ⟨hD,sol,cen⟩ := firstStrip_frozenPhysicalData dev full hK ui centre centers
  obtain ⟨analytic,incoming⟩ := run dev.lapse dev.radius dev.scalar sol cen tr
  rw [← hD] at analytic
  refine ⟨hd,smooth,neg,ηM,XL,Ωm,rm,φm,mixed,dev,maximal,ui,subI,centre,tr,full,subS,unionSol,
    strip,power,pos,en,rr,met,fr,source,z,hz,srcI,srcE,sΩ,sr,sf,mΩ,mr,mf,hH,maps,uh,endp,
    anomaly,hat,high,cont,transfer,cancel,jump,seam,jet₀,jet₁,jet₂,jet₃,radreg,rad,?_⟩
  refine ⟨analytic.1,analytic.2.1,analytic.2.2,?_⟩
  dsimp only
  have field (x xv : ℝ × ℝ → ℝ) :
      (fun p => if p ∈ P then xv p else (x ∘ fun q => (q.1,b0vOfV n q.2)) p) =
      (fun p => if p ∈ regionIIV n (b0c n) Λ a ∪ regionExt a V₀ then xv p
        else (x ∘ fun q => (q.1,b0vOfV n q.2)) p) := by
    funext p
    by_cases hp : p ∈ P
    · simp only [if_pos hp, if_pos (show p ∈ regionIIV n (b0c n) Λ a ∪ regionExt a V₀ from hp)]
    · simp only [if_neg hp, if_neg (show p ∉ regionIIV n (b0c n) Λ a ∪ regionExt a V₀ from hp)]
  obtain ⟨hj,hi⟩ := incoming
  refine ⟨hj,?_⟩
  intro ρ hρ j hj
  have this := hi ρ hρ j hj
  convert this using 1 <;> first | rfl | (congr 1 <;> first | rfl | (congr 1 <;> first | rfl | (congr 1 <;> first | rfl | (congr 1 <;> first | rfl | apply field))))

end CriticalCollapse.Cond
