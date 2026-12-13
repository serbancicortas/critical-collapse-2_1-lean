module

public import CriticalCollapse.Proofs.CondCOV_NEGFAM.AtZero
public import CriticalCollapse.Proofs.Skel.COV_NEGFAM
import CriticalCollapse.Proofs.CondCOV_ROOT.StabilityMember
import CriticalCollapse.Proofs.CondCOV_ROOT.NegativeCutoff
import CriticalCollapse.Proofs.CondP_main_noncollapsing_proposition_convergence_on_c_in.Main
import CriticalCollapse.Proofs.CondBN_10.Main
import CriticalCollapse.Proofs.CondBND_THMp.Main
import CriticalCollapse.Proofs.CondBN_19_route_stab.Main

@[expose] public section

namespace CriticalCollapse.Cond

open Set Filter Topology Function B0 B0x287 B0ChainB BnChainA BnChainB BnChainC Elem FrontierBP Geom

set_option autoImplicit false

/-- The retained family witnessing the zero join also has the prescribed
terminal and centre traces at every strictly negative parameter. Applying the
stability route of BN-19 to that family gives the full predecessor. -/
theorem COV_ROOT_negative_family_of_stability
    (h₆ : Skel.COV_V6) (hGlue : Skel.BN_05e)
    (hBN : Skel.BN_THM) (hP64 : Skel.P_region_ii_epsilon_part_1_proposition) :
    Skel.COV_NEGFAM := by
  have hTen := BN_10_of_skel hGlue
  have hCin := P_main_noncollapsing_proposition_convergence_on_c_in_of_skel hGlue hTen
  have stab := BN_19_route_stab_of_skel hGlue hTen (BND_THMp_of_skel hGlue hTen)
  intro Λ hΛ n hn
  obtain ⟨η,hη,each⟩ := COV_NEGFAM_at_zero h₆ hGlue hCin hBN hP64 Λ hΛ n hn
  obtain ⟨UB,hUB,restrictBg⟩ := NegativeCut.admissible_cone n hn Λ hΛ
  refine ⟨η,hη,?_⟩
  intro κ CE CI
  obtain ⟨U,hU,W,hW,cones⟩ := each κ CE CI
  refine ⟨min U UB,⟨lt_min hU.1 hUB.1,(min_le_left _ _).trans_lt hU.2⟩,W,hW,?_⟩
  intro a ha V₀ hV Ωb rb φb bg q κ₁ S VFlat u hu R T cut
  have haU : a ∈ Ico (-U) 0 := ⟨(neg_le_neg (min_le_left _ _)).trans ha.1,ha.2⟩
  obtain ⟨hk,bgU⟩ := restrictBg ⟨(neg_le_neg (min_le_right _ _)).trans ha.1,ha.2⟩ hu hV.1 bg
  subst κ
  obtain ⟨Cd,hCd,mg,hmg,star,hStar,extra,hExtra,K,Ω,r,φ,he,native,⟨μ,hμ,margin⟩,
    geo,ends,bound,_,_,atZero,full⟩ := cones a haU V₀ hV Ωb rb φb bg u hu
  refine ⟨Cd,hCd,mg,hmg,star,hStar,extra,hExtra,K,Ω,r,φ,?_⟩
  intro X Cc hc UF e d f datum
  refine ⟨geo,ends,bound,?_,full⟩
  intro lam hlam ρ hρ
  rcases lt_or_eq_of_le hlam.2 with hl | rfl
  · have hSmall : e ≤ star := (COV_ROOT_familyThreshold_le_cutoffs extra).2
    have hu1 : u ∈ Ioo (-1:ℝ) 0 := ⟨((neg_lt_neg hU.2).trans_le haU.1).trans hu.1,hu.2⟩
    have hCE := NegativeCut.exterior_constant ha.2 hV.1 bg
    have hS := (NegativeCut.cut_chart ((neg_lt_neg hU.2).trans_le haU.1) hV.1 hu bg hStar).1
    have hR := (bgU.2.2.2.1.2 (u,VFlat) ⟨le_rfl,hu.2,(half_pos hS).le,
      (half_le_self hS.le).trans (min_le_right _ _)⟩)
    have hRpos : 0 < R := hR.2.2.trans_le (hR.2.1.trans hR.1)
    have applyStab := stab n hn Λ hΛ CE hCE u hu1 V₀ hV.1 V₀ ⟨hV.1,le_rfl⟩ Ωb rb φb
    have reach (ε : ℝ) (hε : ε ∈ Ioo 0 star) : R < r ε (u,X ε) :=
      (lt_add_of_pos_right R hμ).trans_le (margin ε hε)
    have hε₀ : -lam ∈ Ioo 0 e := ⟨neg_pos.mpr hl,by linarith only [hlam.1]⟩
    have normLim := applyStab hRpos bgU.1.1 (COV_ROOT_background_slope hn hΛ hV.1 bgU)
      K Ω r φ star hStar.1 (fun ε hε => by
        obtain ⟨hut,hCut,hX,hK,hs,htop,hc⟩ :=
          COV_ROOT_retained_stability_member hn hΛ hV.1 hε.1 bgU (native ε hε)
        exact ⟨hut,hCut,hX,hK,hs,htop,hc,reach ε hε⟩) e ⟨he,hSmall⟩ (-lam) hε₀
    have reg (ε : ℝ) (hε : ε ∈ Ioo 0 e) : ContDiffOn ℝ 2 (d ε) (Icc 0 R) := by
      have hs : ε ∈ Ioo 0 star := ⟨hε.1,hε.2.trans_le hSmall⟩
      obtain ⟨hut,htK,hKX,hDev,hZero,hSlope⟩ := geo ε hs
      exact ((COV_NEGFAM_radial_datum hut (htK.trans hKX) hDev hZero hSlope).2.mono
        (Icc_subset_Icc_right (reach ε hs).le)).of_le (by norm_num)
    have valueLim : Tendsto (fun ε => d ε ρ) (𝓝[Ioo 0 e] (-lam)) (𝓝 (d (-lam) ρ)) := by
      apply Metric.tendsto_nhds.mpr
      intro tol htol
      filter_upwards [self_mem_nhdsWithin,(tendsto_order.mp normLim).2 tol htol] with ε hε hnrm
      have hv := YClass.abs_le_ckNorm ((reg ε hε).sub (reg (-lam) hε₀)) (Nat.zero_le 2) hρ
      simpa only [Real.dist_eq,iteratedDerivWithin_zero,Pi.sub_apply] using hv.trans_lt hnrm
    have flip : Tendsto (fun l : ℝ => -l) (𝓝[Ioc (-e) 0] lam) (𝓝[Ioo 0 e] (-lam)) := by
      rw [nhdsWithin_eq_nhds.mpr (Ioo_mem_nhds hε₀.1 hε₀.2)]
      exact (continuous_neg.continuousAt (x := lam)).tendsto.mono_left nhdsWithin_le_nhds
    change Tendsto _ _ (𝓝 (if lam < 0 then d (-lam) ρ else f ρ))
    rw [ite_eq_left hl]
    apply (valueLim.comp flip).congr'
    filter_upwards [(eventually_lt_nhds hl).filter_mono
      (nhdsWithin_le_nhds (s := Ioc (-e) 0))] with l h
    simp only [datum,ite_eq_left h,Function.comp_apply]
  · exact atZero ρ hρ

end CriticalCollapse.Cond
