module

public import CriticalCollapse.Proofs.CondCOV_NEGFAM.FixedRadius
public import CriticalCollapse.Proofs.CondCOV_NEGFAM.FirstStripOwner

@[expose] public section
namespace CriticalCollapse.Cond

open Set Function Filter Topology B0 B0x287 B0ChainB BnChainA BnChainB Elem FrontierBP
  Geom NCData Rrx294

set_option autoImplicit false

/-- On one family on the original cut, the uniform C³ bound and the
order-two comparison at zero hold up to the same positive fixed radius.
Proposition 6.4 identifies the scalars on the entire first strip. -/
theorem COV_NEGFAM_retained_zero_join (h₆ : Skel.COV_V6)
    (hGlue : Skel.BN_05e) (hCin : Skel.P_main_noncollapsing_proposition_convergence_on_c_in)
    (h64 : Skel.P_region_ii_epsilon_part_1_proposition)
    (Λ : ℝ) (hΛ : Λ < 0) (n : ℕ) (hn : 4 ≤ n) :
    ∃ η ∈ Ioc (0:ℝ) (min (1/(4*(n:ℝ))) ((2-alphaC (b0c n))/4)),
    ∃ A > (0:ℝ), ∀ κ CE CI : ℝ, ∃ U ∈ Ioo (0:ℝ) 1, ∃ W > (0:ℝ),
    ∀ a ∈ Ico (-U) (0:ℝ), ∀ V₀ ∈ Ioc (0:ℝ) W, ∀ Ωb rb φb : ℝ × ℝ → ℝ,
    IsB0Background n Λ κ CE CI a V₀ Ωb rb φb →
    let c := b0c n
    let S := min (min 1 (κ/(2*CE)) * (4:ℝ)^(-(c^2+2)) * V₀/2) V₀
    ∀ u ∈ Ioo a 0, ∃ δ ∈ Ioc (0:ℝ) (min 1 (eps1 u)),
    ∃ (K : ℝ → ℝ → ℝ) (Ω r φ : ℝ → ℝ × ℝ → ℝ),
    let cut := fun ε w => invFunOn (bnTildeV n u V₀ Ωb rb ε) (Icc 0 V₀) w
    let X := fun ε => K ε (cut ε S)
    let RE := fun ε w => r ε (u,K ε (cut ε w))
    let R := rb (u,S/2)
    let d := fun ε => coneDatum u u (X ε) (r ε) (φ ε)
    let f := initialScalar n u V₀ rb φb
    let datum := fun lam ρ => if lam < 0 then d (-lam) ρ else f ρ
    (∀ ε ∈ Ioo 0 δ, RetainedCone n Λ u V₀ S ε Ωb rb φb (K ε) (Ω ε) (r ε) (φ ε)) ∧
    (∃ B > (0:ℝ), ∀ ε ∈ Ioo 0 δ,
      |r ε (u,K ε 0)-rb (u,0)| ≤ B*ε*|u|^(c^2+2-2*η)) ∧
    (∃ B > (0:ℝ), ∀ ε ∈ Ioo 0 δ, ∀ w ∈ Icc 0 S,
      |RE ε w-rb (u,w)| ≤ B*ε*|u|^(c^2+2-2*η)) ∧
    ∃ σ ∈ Ioc (0:ℝ) δ, ∃ M C : ℝ, 0 < C ∧
      (∀ ε₁ ε₂ ε₃ εStar εMG εF : ℝ, ∀ extra : List ℝ,
        ∀ lam ∈ Ioc (-(BnChainC.familyThreshold ε₁ ε₂ ε₃ εStar εMG εF (σ :: extra))) 0,
        YClass.ckNorm 3 R (datum lam) ≤ M) ∧
      (∀ ε ∈ Ioo 0 σ, ∀ ρ ∈ Icc 0 R, (∑ i ∈ Finset.range 3,
        |iteratedDerivWithin i (d ε) (Icc 0 R) ρ - iteratedDerivWithin i f (Icc 0 R) ρ|) ≤ C*ε) ∧
      ∀ e ≤ σ, ∀ ρ ∈ Icc 0 R, Tendsto (fun lam => datum lam ρ)
        (𝓝[Ioc (-e) 0] 0) (𝓝 (f ρ)) := by
  obtain ⟨η,hη,A,hA,each⟩ := COV_NEGFAM_fixed_radius_with_native h₆ Λ hΛ n hn
  obtain ⟨UB,hUB,restrictBg⟩ := NegativeCut.admissible_cone n hn Λ hΛ
  obtain ⟨η₀,hη₀,atEta⟩ := COV_NEGFAM_first_strip_at_eta h64 hn hΛ
  let loss := min η η₀
  have hLoss : loss ∈ Ioc (0:ℝ) η₀ := ⟨lt_min hη.1 hη₀,min_le_right _ _⟩
  refine ⟨loss,⟨hLoss.1,(min_le_left _ _).trans hη.2⟩,A,hA,?_⟩
  intro κ CE CI
  obtain ⟨U,hU,W,hW,cones⟩ := each κ CE CI
  obtain ⟨U₄,hU₄,W₄,hW₄,owner⟩ :=
    atEta loss hLoss (kappaLN n (b0c n) Λ) CE CI
  refine ⟨min U (min UB U₄),⟨lt_min hU.1 (lt_min hUB.1 hU₄),(min_le_left _ _).trans_lt hU.2⟩,
    min W W₄,lt_min hW hW₄,?_⟩
  intro a ha V₀ hV Ωb rb φb bg c S u hu
  have haU : a ∈ Ico (-U) 0 := ⟨(neg_le_neg (min_le_left _ _)).trans ha.1,ha.2⟩
  have haB := (neg_le_neg (min_le_right U (min UB U₄))).trans ha.1
  have bgU := (restrictBg ⟨(neg_le_neg (min_le_left UB U₄)).trans haB,ha.2⟩ hu hV.1 bg).2
  obtain ⟨τ₄,hτ₄,B,hB,cmp⟩ := owner u
    ⟨((neg_le_neg (min_le_right UB U₄)).trans haB).trans hu.1.le,hu.2⟩ V₀
    ⟨hV.1,hV.2.trans (min_le_right _ _)⟩ Ωb rb φb bgU
  obtain ⟨δ,hδ,K,Ω,r,φ,_,native,⟨D₀,hD₀,seam⟩,physical,⟨D,hD,radius⟩,⟨ζ,hζ,⟨M,norm⟩,⟨E,hE,outer⟩,_⟩,_,_,join⟩ :=
    cones a haU V₀ ⟨hV.1,hV.2.trans (min_le_left _ _)⟩ Ωb rb φb bg u hu
  let cut := fun ε w => invFunOn (bnTildeV n u V₀ Ωb rb ε) (Icc 0 V₀) w
  let X := fun ε => K ε (cut ε S)
  let τ := min ζ τ₄
  have hτζ : τ ≤ ζ := min_le_left _ _
  have hτδ := hτζ.trans hζ.2
  obtain ⟨σ,hσ,C,hC,rate,limit⟩ := join hGlue hCin τ ⟨lt_min hζ.1 hτ₄,hτδ⟩
    ⟨D,hD,fun ε he => radius ε ⟨he.1,he.2.trans_le hτδ⟩⟩
    ⟨B,hB,fun ε he ρ hρ => by
      have member := physical ε ⟨he.1,he.2.trans_le hτδ⟩
      have comparison := cmp ε ⟨he.1,he.2.trans_le (min_le_right _ _)⟩
        (X ε) (K ε) (Ω ε) (r ε) (φ ε) member
      dsimp only at hρ ⊢
      rw [member.1,member.2.1] at hρ ⊢
      exact comparison.2 ρ hρ 2 le_rfl⟩
    ⟨E,hE,fun ε he => outer ε ⟨he.1,he.2.trans_le hτζ⟩⟩
  have hσδ := hσ.2.trans hτδ
  -- The radius coefficient follows the cone. Convert the weight at the
  -- original exponent to the common exponent on this fixed nonzero u.
  let ratio := |u|^(c^2+2-2*η) / |u|^(c^2+2-2*loss)
  have hw := Real.rpow_pos_of_pos (abs_pos.mpr hu.2.ne) (c^2+2-2*loss)
  have hr : 0 < ratio := div_pos (Real.rpow_pos_of_pos (abs_pos.mpr hu.2.ne) _) hw
  have weight (a ε : ℝ) : a*ε*|u|^(c^2+2-2*η) =
      (a*ratio)*ε*|u|^(c^2+2-2*loss) := by
    dsimp only [ratio]
    field_simp [hw.ne']
  refine ⟨σ,⟨hσ.1,hσδ.trans hδ.2⟩,K,Ω,r,φ,?_⟩
  intro cut' X' RE R d f datum
  refine ⟨fun ε he => native ε ⟨he.1,he.2.trans_le hσδ⟩,
    ⟨D₀*ratio,mul_pos hD₀ hr,fun ε he => (seam ε ⟨he.1,he.2.trans_le hσδ⟩).trans_eq (weight D₀ ε)⟩,
    ⟨D*ratio,mul_pos hD hr,fun ε he w hw => (radius ε ⟨he.1,he.2.trans_le hσδ⟩ w hw).trans_eq
      (weight D ε)⟩,σ,⟨hσ.1,le_rfl⟩,M,C,hC,?_,rate,limit⟩
  intro ε₁ ε₂ ε₃ εStar εMG εF extra lam hlam
  have small : BnChainC.familyThreshold ε₁ ε₂ ε₃ εStar εMG εF (σ :: extra) ≤ σ := min_le_left _ _
  exact norm lam ⟨(neg_le_neg ((small.trans hσ.2).trans hτζ)).trans_lt hlam.1,hlam.2⟩

/-- Uniform C³ size and the full closed-interval comparison on the retained members. -/
theorem COV_NEGFAM_zero_join_of_prop64 (h₆ : Skel.COV_V6)
    (hGlue : Skel.BN_05e) (hCin : Skel.P_main_noncollapsing_proposition_convergence_on_c_in)
    (h64 : Skel.P_region_ii_epsilon_part_1_proposition)
    (Λ : ℝ) (hΛ : Λ < 0) (n : ℕ) (hn : 4 ≤ n) :
    ∃ η ∈ Ioc (0:ℝ) (min (1/(4*(n:ℝ))) ((2-alphaC (b0c n))/4)),
    ∃ A > (0:ℝ), ∀ κ CE CI : ℝ, ∃ U ∈ Ioo (0:ℝ) 1, ∃ W > (0:ℝ),
    ∀ a ∈ Ico (-U) (0:ℝ), ∀ V₀ ∈ Ioc (0:ℝ) W, ∀ Ωb rb φb : ℝ × ℝ → ℝ,
    IsB0Background n Λ κ CE CI a V₀ Ωb rb φb →
    let c := b0c n
    let S := min (min 1 (κ/(2*CE)) * (4:ℝ)^(-(c^2+2)) * V₀/2) V₀
    ∀ u ∈ Ioo a 0, ∃ δ ∈ Ioc (0:ℝ) (min 1 (eps1 u)),
    ∃ (K : ℝ → ℝ → ℝ) (Ω r φ : ℝ → ℝ × ℝ → ℝ),
    let cut := fun ε w => invFunOn (bnTildeV n u V₀ Ωb rb ε) (Icc 0 V₀) w
    let X := fun ε => K ε (cut ε S)
    let RE := fun ε w => r ε (u,K ε (cut ε w))
    let R := rb (u,S/2)
    let d := fun ε => coneDatum u u (X ε) (r ε) (φ ε)
    let f := initialScalar n u V₀ rb φb
    let datum := fun lam ρ => if lam < 0 then d (-lam) ρ else f ρ
    (∀ ε ∈ Ioo 0 δ, IsDoubleNullSolution 3 Λ (kM u (uEps ε) (X ε)) (Ω ε) (r ε) (φ ε)) ∧
    (∃ B > (0:ℝ), ∀ ε ∈ Ioo 0 δ, ∀ w ∈ Icc 0 S,
      |RE ε w-rb (u,w)| ≤ B*ε*|u|^(c^2+2-2*η)) ∧
    ∃ σ ∈ Ioc (0:ℝ) δ, ∃ M C : ℝ, 0 < C ∧
      (∀ ε₁ ε₂ ε₃ εStar εMG εF : ℝ, ∀ extra : List ℝ,
        ∀ lam ∈ Ioc (-(BnChainC.familyThreshold ε₁ ε₂ ε₃ εStar εMG εF (σ :: extra))) 0,
        YClass.ckNorm 3 R (datum lam) ≤ M) ∧
      (∀ ε ∈ Ioo 0 σ, ∀ ρ ∈ Icc 0 R, (∑ i ∈ Finset.range 3,
        |iteratedDerivWithin i (d ε) (Icc 0 R) ρ - iteratedDerivWithin i f (Icc 0 R) ρ|) ≤ C*ε) ∧
      ∀ e ≤ σ, ∀ ρ ∈ Icc 0 R, Tendsto (fun lam => datum lam ρ)
        (𝓝[Ioc (-e) 0] 0) (𝓝 (f ρ)) := by
  obtain ⟨η,hη,A,hA,each⟩ := COV_NEGFAM_retained_zero_join h₆ hGlue hCin h64 Λ hΛ n hn
  refine ⟨η,hη,A,hA,?_⟩
  intro κ CE CI
  obtain ⟨U,hU,W,hW,cones⟩ := each κ CE CI
  refine ⟨U,hU,W,hW,?_⟩
  intro a ha V₀ hV Ωb rb φb bg c S u hu
  obtain ⟨δ,hδ,K,Ω,r,φ,native,_,rest⟩ := cones a ha V₀ hV Ωb rb φb bg u hu
  exact ⟨δ,hδ,K,Ω,r,φ,fun ε he => (native ε he).1.2.2.2.1,rest⟩

end CriticalCollapse.Cond
