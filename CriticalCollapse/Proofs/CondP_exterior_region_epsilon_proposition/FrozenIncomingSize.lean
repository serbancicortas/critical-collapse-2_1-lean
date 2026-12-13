module

public import CriticalCollapse.Proofs.CondP_exterior_region_epsilon_proposition.AttainedFrozen
public import CriticalCollapse.Proofs.CondP_exterior_region_epsilon_proposition.PrescribedOverlap
public import CriticalCollapse.Proofs.CondP_exterior_region_epsilon_proposition.OverlapGeometry
public import CriticalCollapse.Proofs.CondP_region_ii_epsilon_part_2_proposition.IncomingExistence

public import CriticalCollapse.Proofs.CondP_exterior_region_epsilon_proposition.TerminalRangeC1
public import CriticalCollapse.Proofs.CondP_exterior_region_epsilon_proposition.TerminalRangeLapse

@[expose] public section

namespace CriticalCollapse
open Set Geom B0

/-- The corrected exterior proposition through all four incoming absolute bounds.
The same solution realizes the matching, weighted double-null and Bondi estimates. -/
theorem Cond.exteriorFrozen_attained_incoming_and_full_edge (n : ℕ) (hn : 4 ≤ n) (c : ℝ) (hc : 0 < c)
    (hcn : c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n)) (Λ : ℝ) (hΛ : Λ < 0) :
    ∀ (Cbg : ℝ), Cbg > 0 → ∃ (η₀ : ℝ), η₀ > 0 ∧ ∀ η ∈ Set.Ioo (0 : ℝ) η₀,
      ∃ (U VStar C : ℝ), U > 0 ∧ VStar > 0 ∧ C > 0 ∧ ∃ B Cω Cη K : ℝ, 0 < B ∧ 0 < Cω ∧ 0 < Cη ∧ 0 < K ∧
      ∀ uIn ∈ Set.Ico (-U) 0, ∀ V₀ ∈ Set.Ioc 0 VStar, ∀ Ω2 r φ Ω2V rV φV : ℝ × ℝ → ℝ,
      IsSection3to5Background n c Λ uIn V₀ Cbg Ω2 r φ Ω2V rV φV →
      ∃ VSharp ∈ Set.Ioc (0 : ℝ) V₀, ∃ (ε₀ C_in : ℝ), ε₀ > 0 ∧ C_in > 0 ∧
      ∀ ε ∈ Set.Ioo (0 : ℝ) ε₀,
        let uEps := uEpsVal ε
        let cε := (1 - ε) * c
        let α := alphaC c
        let N : ℝ := n
        let nε : ℝ := 1 / (2 * (1 - cε ^ 2))
        let vEps := vCurve cε Λ uEps
        let VEps := coordV n vEps
        let D_bg := regionI c Λ uIn ∪ regionII c Λ uIn
        let P_bg := regionIIV n c Λ uIn ∪
          {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 < 0 ∧ 0 ≤ p.2 ∧ p.2 ≤ V₀}
        let D_bgV := (fun p : ℝ × ℝ => (p.1, coordV n p.2)) '' D_bg
        let P_full := D_bgV ∪
          {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 < 0 ∧ 0 ≤ p.2 ∧ p.2 ≤ V₀}
        let rBgV : ℝ × ℝ → ℝ := fun q =>
          if q.2 < 0 then r (q.1, -|q.2| ^ (2 * N)) else rV q
        let φBgV : ℝ × ℝ → ℝ := fun q =>
          if q.2 < 0 then φ (q.1, -|q.2| ^ (2 * N)) else φV q
        let Ω2BgV : ℝ × ℝ → ℝ := fun q =>
          if q.2 < 0 then
            2 * N * |q.2| ^ (2 * N - 1) * Ω2 (q.1, -|q.2| ^ (2 * N))
          else Ω2V q
        let RIε := regionIEpsSet c Λ uIn ε
        let S1 := regionIIEpsS1Set c Λ uIn ε
        let D1 := RIε ∪ S1
        let coordVε : ℝ → ℝ := coordVEpsMap c ε
        let S1V := (fun p : ℝ × ℝ => (p.1, coordVε p.2)) '' S1
        let tildeV : ℝ → ℝ := tildeVMap P_full c uEps ε Ω2BgV rBgV
        let tildeVEps := tildeV VEps
        let tildeV₀ := tildeV V₀
        let S2V := {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 ≤ uEps ∧ VEps ≤ p.2 ∧ p.2 ≤ 0}
        let S2T := (fun p : ℝ × ℝ => (p.1, tildeV p.2)) '' S2V
        let RExtT := {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 ≤ uEps ∧ 0 ≤ p.2 ∧ p.2 ≤ tildeV₀}
        let PT := S2T ∪ RExtT
        let RExtSharp := {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 ≤ uEps ∧ 0 ≤ p.2 ∧ p.2 ≤ VSharp}
        ∃ Ω2ε rε φε Ω2Veε rVeε φVeε Ω2Tε rTε φTε : ℝ × ℝ → ℝ,
          uIn < uEps ∧
          VSharp ≤ tildeV₀ ∧
          IsDoubleNullSolution 3 Λ D1 Ω2ε rε φε ∧
          HasCenterData D1 (phiCenterLog cε) Ω2ε rε φε ∧
          (∀ v, (uEps, v) ∈ D1 → rε (uEps, v) = r (uEps, v) ∧
            φε (uEps, v) = (1 - ε) * φ (uEps, v)) ∧
          (∀ p ∈ D1, 0 < partialV D1 rε p) ∧
          IsDoubleNullSolution 3 Λ S1V Ω2Veε rVeε φVeε ∧
          (∀ p ∈ S1, rVeε (p.1, coordVε p.2) = rε p ∧ φVeε (p.1, coordVε p.2) = φε p ∧
            Ω2Veε (p.1, coordVε p.2) = 2 * nε * |coordVε p.2| ^ (2 * nε - 1) * Ω2ε p) ∧
          IsDoubleNullSolution 3 Λ PT Ω2Tε rTε φTε ∧
          (∀ p ∈ PT, 0 < rTε p ∧ 0 < partialV PT rTε p) ∧
          (∀ u ∈ Set.Icc uIn uEps,
            rTε (u, tildeVEps) = rε (u, vEps) ∧ φTε (u, tildeVEps) = φε (u, vEps) ∧
            Ω2Tε (u, tildeVEps) * deriv tildeV VEps =
              2 * N * |VEps| ^ (2 * N - 1) * Ω2ε (u, vEps)) ∧
          (∀ V ∈ Set.Icc VEps V₀,
            rTε (uEps, tildeV V) = rBgV (uEps, V) ∧
            φTε (uEps, tildeV V) = (1 - ε) * φBgV (uEps, V) ∧
            Ω2Tε (uEps, tildeV V) = |uEps| ^ (-(ε * c ^ 2 * (2 - ε))) * Ω2BgV (uEps, V)) ∧
          -- Weighted `C³` estimates in `(u, Ṽ)` (L.2805–2807)
          (∀ p ∈ RExtT,
            let lΩTε : ℝ × ℝ → ℝ := fun q => Real.log (Ω2Tε q)
            |rTε p - -p.1 / 2| ≤ C * |p.1| ^ (c ^ 2 + 2) ∧
            |partialU PT rTε p + 1 / 2| ≤ C * |p.1| ^ (c ^ 2 + 1) ∧
            C⁻¹ * |p.1| ^ (c ^ 2 + 2) ≤ partialV PT rTε p ∧
            partialV PT rTε p ≤ C * |p.1| ^ (c ^ 2 + 2) ∧
            |rTε p| ≤ C * |p.1| ∧
            |partialV PT rTε p| ≤ C * |p.1| ^ (c ^ 2 + 2) ∧
            |partialV PT (partialV PT rTε) p| ≤ C * |p.1| ^ (2 * (c ^ 2 + 1) + 1) ∧
            |partialV PT (partialV PT (partialV PT rTε)) p| ≤
              C * |p.1| ^ (3 * (c ^ 2 + 1) + 1) ∧
            |partialV PT (partialV PT (partialV PT (partialV PT rTε))) p| ≤
              C * |p.1| ^ (4 * (c ^ 2 + 1) + 1) ∧
            C⁻¹ * |p.1| ^ (c ^ 2) ≤ Ω2Tε p ∧ Ω2Tε p ≤ C * |p.1| ^ (c ^ 2) ∧
            |partialV PT lΩTε p| ≤ C * |p.1| ^ (c ^ 2 + 1) ∧
            |partialV PT (partialV PT lΩTε) p| ≤ C * |p.1| ^ (2 * (c ^ 2 + 1)) ∧
            |partialV PT (partialV PT (partialV PT lΩTε)) p| ≤
              C * |p.1| ^ (3 * (c ^ 2 + 1)) ∧
            |partialV PT φTε p| ≤ C * |p.1| ^ (c ^ 2 + 1) ∧
            |partialV PT (partialV PT φTε) p| ≤ C * |p.1| ^ (2 * (c ^ 2 + 1)) ∧
            |partialV PT (partialV PT (partialV PT φTε)) p| ≤
              C * |p.1| ^ (3 * (c ^ 2 + 1)) ∧
            |partialU PT φTε p| ≤ C * |p.1| ^ (-1 : ℝ)) ∧
          -- Bondi `C³` estimates (L.2811–2812)
          (∀ p ∈ RExtT,
            let γTε := lapseGamma PT Ω2Tε rTε
            let γBarTε := lapseGammaBar PT rTε
            C⁻¹ * |p.1| ^ (-2 : ℝ) ≤ γTε p ∧ γTε p ≤ C * |p.1| ^ (-2 : ℝ) ∧
            |bondiDr1 PT rTε γTε p| ≤ C * |p.1| ^ (-3 : ℝ) ∧
            |bondiDr2 PT rTε γTε p| ≤ C * |p.1| ^ (-4 : ℝ) ∧
            |bondiDr3 PT rTε γTε p| ≤ C * |p.1| ^ (-5 : ℝ) ∧
            |γBarTε p| ≤ C ∧
            |bondiDr1 PT rTε γBarTε p| ≤ C * |p.1| ^ (-1 : ℝ) ∧
            |bondiDr2 PT rTε γBarTε p| ≤ C * |p.1| ^ (-2 : ℝ) ∧
            |bondiDr3 PT rTε γBarTε p| ≤ C * |p.1| ^ (-3 : ℝ) ∧
            |bondiDr1 PT rTε φTε p| ≤ C * |p.1| ^ (-1 : ℝ) ∧
            |bondiDr2 PT rTε φTε p| ≤ C * |p.1| ^ (-2 : ℝ) ∧
            |bondiDr3 PT rTε φTε p| ≤ C * |p.1| ^ (-3 : ℝ) ∧
            |partialU PT φTε p| ≤ C * |p.1| ^ (-1 : ℝ) ∧
            |bondiDr1 PT rTε (partialU PT φTε) p| ≤ C * |p.1| ^ (-2 : ℝ) ∧
            |bondiDr2 PT rTε (partialU PT φTε) p| ≤ C * |p.1| ^ (-3 : ℝ) ∧
            |bondiDr3 PT rTε (partialU PT φTε) p| ≤ C * |p.1| ^ (-4 : ℝ)) ∧
          (∀ W ∈ Set.Icc 0 tildeV₀,
            |φTε (uIn, W)| ≤ C_in ∧ |bondiDr1 PT rTε φTε (uIn, W)| ≤ C_in ∧
            |bondiDr2 PT rTε φTε (uIn, W)| ≤ C_in ∧ |bondiDr3 PT rTε φTε (uIn, W)| ≤ C_in) ∧
          (∀ u ∈ Icc uIn uEps,
            |Gt36.bondiGammabar PT rTε (u,0) - Gt36.bondiGammabar P_full rBgV (u,0)| ≤ B*ε*|u|^(2-η) ∧
            |partialU PT φTε (u,0) - (1-ε)*partialU P_full φBgV (u,0)| ≤ B*ε*|u|^(1-α-η) ∧
            |Real.log (Ω2Tε (u,0)) - Real.log (Ω2V (u,0))| ≤ Cω*ε*(1+Real.log (1/|u|)) ∧
            Cω*ε*(1+Real.log (1/|u|)) ≤ Cη*ε*|u|^(-η)) ∧
          (∀ p ∈ RExtSharp, |p.1|^η ≤ ε →
            |rTε p-rV p| ≤ K*ε*|p.1|^(c^2+2-η) ∧
            |partialU PT rTε p-partialU P_bg rV p| ≤ K*ε*(|p.1|^(2-η)+p.2*|p.1|^(c^2+1-η)) ∧
            |partialU PT φTε p-(1-ε)*partialU P_bg φV p| ≤ K*ε*|p.1|^(1-α-η) ∧
            |partialV PT φTε p-(1-ε)*partialV P_bg φV p| ≤ K*ε*|p.1|^(c^2+1-η)) := by
  have hcEq : c = Elem.b0c n := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hcn.trans (Elem.b0c_sq_eq n hn).symm) with h | h
    · exact h
    · linarith only [hc,h,Elem.b0Par_c_pos n hn]
  subst c
  let c := Elem.b0c n
  intro Cbg hCbg
  obtain ⟨ηX,hηX,ext⟩ := Cond.exteriorFrozen_attained_with_full_edge n hn c hc hcn Λ hΛ Cbg hCbg
  obtain ⟨ηS,hηS,strip⟩ := Cond.regionIIEpsilonPart2_frozenIncomingExistence n hn c hc hcn Λ hΛ Cbg hCbg
  obtain ⟨UG,hUG,geom⟩ := Cond.exteriorPrescribed_overlapGeometry n hn hc hcn hΛ hCbg
  let m := (2-Elem.b0alpha n)/4
  have hm : 0 < m := div_pos (Elem.b0Par_two_sub_alpha n hn).2.1 (by norm_num)
  refine ⟨min (min ηX ηS) m,lt_min (lt_min hηX hηS) hm,?_⟩
  intro η hη'
  have hη : η ∈ Ioo 0 (min ηX ηS) := ⟨hη'.1,hη'.2.trans_le (min_le_left _ _)⟩
  obtain ⟨UX,VX,C,hUX,hVX,hC,Bedge,hBe,extX⟩ := ext η ⟨hη.1,hη.2.trans_le (min_le_left _ _)⟩
  obtain ⟨US,VS,_,hUS,hVS,_,stripS⟩ := strip η ⟨hη.1,hη.2.trans_le (min_le_right _ _)⟩
  obtain ⟨Uf,hUf,fullBg⟩ := Cond.regionIIEpsilonPart2_fullBackground n hn Λ hΛ
  let U := min UX (min US UG)
  obtain ⟨Ur,Vr,eray,Cω,Cη,hUr,hVr,heray,hCω,hCη,ray⟩ :=
    Cond.exteriorFrozen_fullRangeLapse hn hΛ hCbg hBe.le ⟨hη.1,hη'.2.le.trans (min_le_right _ _)⟩
  have hq : 1-alphaC c ≤ c^2 := by
    have low := (Elem.b0Par_c_sq_mem n hn).1.1
    change 1-c^2*(c^2+1) ≤ c^2
    change 7/8 ≤ c^2 at low
    nlinarith only [low,sq_nonneg c,sq_nonneg (c^2)]
  obtain ⟨K,hK,first⟩ := Cond.exteriorComparison_terminalRangeC1 hC hCbg hBe hq
  refine ⟨min (min U (min Ur Uf)) 1,min (min (min VX VS) Vr) 1,C,
    lt_min (lt_min (lt_min hUX (lt_min hUS hUG)) (lt_min hUr hUf)) one_pos,
    lt_min (lt_min (lt_min hVX hVS) hVr) one_pos,hC,Bedge,Cω,Cη,K,hBe,hCω,hCη,hK,?_⟩
  intro a ha₁ V₀ hV₁ O r φ OV rV φV hBg
  have ha' : a ∈ Ico (-(min U (min Ur Uf))) 0 :=
    ⟨(neg_le_neg (min_le_left _ _)).trans ha₁.1,ha₁.2⟩
  have hV' : V₀ ∈ Ioc 0 (min (min VX VS) Vr) := ⟨hV₁.1,hV₁.2.trans (min_le_left _ _)⟩
  have haUnit : -1 ≤ a := (neg_le_neg (min_le_right _ _)).trans ha₁.1
  have hvUnit : V₀ ≤ 1 := hV₁.2.trans (min_le_right _ _)
  have ha : a ∈ Ico (-U) 0 := ⟨(neg_le_neg (min_le_left _ _)).trans ha'.1,ha'.2⟩
  have hV : V₀ ∈ Ioc 0 (min VX VS) := ⟨hV'.1,hV'.2.trans (min_le_left _ _)⟩
  have runRay := ray a ⟨(neg_le_neg (min_le_of_right_le (min_le_left _ _))).trans ha'.1,ha'.2⟩ V₀
    ⟨hV'.1,hV'.2.trans (min_le_right _ _)⟩ O r φ OV rV φV hBg
  have hu {u : ℝ} (h : U ≤ u) : a ∈ Ico (-u) 0 := ⟨(neg_le_neg h).trans ha.1,ha.2⟩
  obtain ⟨VSharp,hSharp,eX,heX,runX⟩ := extX a (hu (min_le_left _ _)) V₀
    ⟨hV.1,hV.2.trans (min_le_left _ _)⟩ O r φ OV rV φV hBg
  obtain ⟨eS,B,hES,hB,runS⟩ := stripS a (hu (min_le_of_right_le (min_le_left _ _))) V₀
    ⟨hV.1,hV.2.trans (min_le_right _ _)⟩ O r φ OV rV φV hBg
  obtain ⟨eG,heG,runG⟩ := geom a (hu (min_le_of_right_le (min_le_right _ _))) V₀ hV.1 O r φ OV rV φV hBg
  let M := C*|a|^(-1:ℝ)
  let M₂ := C*|a|^(-2:ℝ)
  let M₃ := C*|a|^(-3:ℝ)
  let A := C*|a|
  let Cin := max (B+M*A) (max M (max M₂ M₃))
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hA : 0 ≤ A := by dsimp [A]; positivity
  refine ⟨VSharp,hSharp,min (min (min eX (min eS eG)) eray) 1,Cin,lt_min (lt_min (lt_min heX (lt_min hES heG)) heray) one_pos,
    (lt_of_lt_of_le hB (le_add_of_nonneg_right (mul_nonneg hM hA))).trans_le (le_max_left _ _),?_⟩
  intro ε heUnit b ce α N ne s S Dbg Pbg DbgV Pfull rfull φfull Ofull RI S₁ D₁ G S₁V T L W S₂V S₂ E PT Q
  have hε' : ε ∈ Ioo 0 (min (min eX (min eS eG)) eray) :=
    ⟨heUnit.1,heUnit.2.trans_le (min_le_left _ _)⟩
  have he1 : ε ≤ 1 := heUnit.2.le.trans (min_le_right _ _)
  have hε : ε ∈ Ioo 0 (min eX (min eS eG)) := ⟨hε'.1,hε'.2.trans_le (min_le_left _ _)⟩
  obtain ⟨hs,hS,hD,hL,hJ,hIm,hRect⟩ := runG ε ⟨hε.1,hε.2.trans_le (min_le_of_right_le (min_le_right _ _))⟩
  change b < s at hs
  change D₁ = kM a b s at hD
  change S₂ = Icc a b ×ˢ Icc L 0 at hRect
  change 0 < deriv T S at hJ
  change T '' Icc S 0 = Icc L 0 at hIm
  obtain ⟨Op,rp,fp,O₁,r₁,f₁,Ot,rt,ft,hab,hW,sol,cent,top,slope,power,powerTrace,
    full,pos,seam,terminal,weighted,bondi,edge⟩ := runX ε ⟨hε.1,hε.2.trans_le (min_le_left _ _)⟩
  obtain ⟨Op',rp',fp',_,_,_,Os,rs,fs,_,sol',cent',top',_,_,_,neg,pos',seam',terminal',
    _,_,inc⟩ := runS ε ⟨hε.1,hε.2.trans_le (min_le_of_right_le (min_le_left _ _))⟩
  refine ⟨Op,rp,fp,O₁,r₁,f₁,Ot,rt,ft,hab,hW,sol,cent,top,slope,power,powerTrace,
    full,pos,seam,terminal,weighted,bondi,?_,?_,?_⟩
  change IsDoubleNullSolution 3 Λ D₁ Op rp fp at sol
  change IsDoubleNullSolution 3 Λ D₁ Op' rp' fp' at sol'
  change HasCenterData D₁ (phiCenterLog ce) Op rp fp at cent
  change HasCenterData D₁ (phiCenterLog ce) Op' rp' fp' at cent'
  change ∀ p ∈ D₁, 0 < partialV D₁ rp p at slope
  have hUpper (z : ℝ) (hz : z ∈ Icc b s) : (b,z) ∈ D₁ := hD ▸ ⟨hab.le,le_rfl,hz⟩
  have commonTop (z : ℝ) (hz : z ∈ Icc b s) :=
    And.intro ((top' z (hUpper z hz)).1.trans (top z (hUpper z hz)).1.symm)
      ((top' z (hUpper z hz)).2.trans (top z (hUpper z hz)).2.symm)
  obtain ⟨eO,er,ef⟩ := Cond.exteriorPaper_prescribedAgreement hΛ hab hs
    (hD ▸ sol) (hD ▸ sol') (hD ▸ cent) (hD ▸ cent') (hD ▸ slope) commonTop
  have hPS : S₂ ⊆ PT := subset_union_left
  have eq := Cond.exteriorStrip_prescribedAgreement (S := S₂) hab hL full neg hPS hRect
    (fun p hp => ⟨(pos p (hPS hp)).1,(pos' p hp).1⟩) (by
      intro z hz
      obtain ⟨v,hv,rfl⟩ := (hIm.symm ▸ hz : z ∈ T '' Icc S 0)
      have h := terminal v ⟨hv.1,hv.2.trans hV.1.le⟩
      have h' := terminal' v hv
      exact ⟨h.2.2.trans h'.2.2.symm,h.1.trans h'.1.symm,h.2.1.trans h'.2.1.symm⟩) (by
      intro u hu'
      have hp : (u,s) ∈ kM a b s := ⟨hu'.1,hu'.2,hu'.2.trans hs.le,le_rfl⟩
      obtain ⟨hr,hf,ho⟩ := seam u hu'
      obtain ⟨hr',hf',ho'⟩ := seam' u hu'
      have hl : Ot (u,L)*deriv T S = Os (u,L)*deriv T S := by
        exact ho.trans ((congrArg (fun x => 2*N*|S|^(2*N-1)*x) (eO hp)).trans ho'.symm)
      exact ⟨mul_right_cancel₀ hJ.ne' hl,hr.trans ((er hp).trans hr'.symm),
        hf.trans ((ef hp).trans hf'.symm)⟩)
  have h0s : (a,0) ∈ S₂ := hRect ▸ ⟨⟨le_rfl,hab.le⟩,hL.le,le_rfl⟩
  have base : |ft (a,0)| ≤ B := (eq (a,0) h0s).2.2 ▸ (inc 0 ⟨hL.le,le_rfl⟩).1
  have hWpos : 0 < W := hSharp.1.trans_le hW
  have hE (v : ℝ) (hv : v ∈ Icc 0 W) : (a,v) ∈ E := ⟨le_rfl,hab.le,hv⟩
  have hBonds (v : ℝ) (hv : v ∈ Icc 0 W) :
      |bondiDr1 PT rt ft (a,v)| ≤ M ∧ |bondiDr2 PT rt ft (a,v)| ≤ M₂ ∧
      |bondiDr3 PT rt ft (a,v)| ≤ M₃ := by
    obtain ⟨_,_,_,_,_,_,_,_,_,j,k,l,_⟩ := bondi (a,v) (hE v hv)
    exact ⟨j,k,l⟩
  have val := Cond.exteriorIncoming_value_from_radius hWpos.le hM
    (full.2.2.2.1.differentiableOn (by decide)) (full.2.2.2.2.1.differentiableOn (by decide))
    (fun v hv => Or.inr (hE v hv) : MapsTo (fun v => (a,v)) (Icc 0 W) PT) (B := A) (by
      intro v hv
      have hp := pos (a,v) (Or.inr (hE v hv))
      have h := (weighted (a,v) (hE v hv)).2.2.2.2.1
      exact ⟨hp.1.le,(le_abs_self _).trans h,hp.2,(hBonds v hv).1⟩)
  · intro v hv
    obtain ⟨j,k,l⟩ := hBonds v hv
    exact ⟨((val v hv).trans (add_le_add base le_rfl)).trans (le_max_left _ _),
      j.trans (le_max_of_le_right (le_max_left _ _)),
      k.trans (le_max_of_le_right (le_max_of_le_right (le_max_left _ _))),
      l.trans (le_max_of_le_right (le_max_of_le_right (le_max_right _ _)))⟩
  · have Tzero : T 0 = 0 := intervalIntegral.integral_same
    have hTerm := terminal 0 ⟨hS.le,hV.1.le⟩
    change rt (b,T 0) = rfull (b,0) ∧ ft (b,T 0) = _ ∧ Ot (b,T 0) = _ at hTerm
    rw [Tzero] at hTerm
    have bgShape := (fullBg a ⟨(neg_le_neg (min_le_of_right_le (min_le_right _ _))).trans ha'.1,ha'.2⟩ V₀ hV.1
      Cbg O r φ OV rV φV hBg).1
    have hEdgeFull := edge
    have hcarr : Pfull = B0.b0P n a V₀ := by
      change (fun p : ℝ × ℝ => (p.1,coordV n p.2)) '' (regionI c Λ a ∪ regionII c Λ a) ∪ regionExt a V₀ = _
      exact bgShape
    change ∀ u ∈ Icc a b,
      |Gt36.bondiGammabar PT rt (u,0)-Gt36.bondiGammabar Pfull rfull (u,0)| ≤ Bedge*ε*|u|^(2-η) ∧
      |partialU PT ft (u,0)-(1-ε)*partialU Pfull φfull (u,0)| ≤ Bedge*ε*|u|^(1-α-η) at hEdgeFull
    rw [hcarr] at hEdgeFull
    have hTermW := hTerm.2.2
    have logRow := runRay ε ⟨hε.1,hε'.2.trans_le (min_le_right _ _)⟩ PT Ot rt ft full
      (fun u hu => Or.inr (show (u,0) ∈ E from ⟨hu.1,hu.2,le_rfl,hSharp.1.le.trans hW⟩))
      (by change rt (b,0) = rV (b,0); simpa only [rfull,lt_irrefl,ite_false] using hTerm.1)
      (by change Ot (b,0) = |b|^(-(ε*c^2*(2-ε)))*OV (b,0); change Ot (b,0) = |b|^(-(ε*c^2*(2-ε)))*Ofull (b,0) at hTermW; simpa only [Ofull,lt_irrefl,ite_false] using hTermW) hEdgeFull
    intro u hu
    exact ⟨(edge u hu).1,(edge u hu).2,logRow u hu⟩

  · rintro ⟨u,w⟩ hp branch
    have hu : u ∈ Icc a b := ⟨hp.1,hp.2.1⟩
    have hw : w ∈ Icc 0 VSharp := hp.2.2
    have hu0 : u < 0 := hu.2.trans_lt (Elem.uEps_neg hε.1)
    have hx₁ : |u| ≤ 1 := by rw [abs_of_neg hu0]; linarith only [haUnit,hu.1]
    have hw₁ : w ∈ Icc (0:ℝ) 1 := ⟨hw.1,hw.2.trans (hSharp.2.trans hvUnit)⟩
    have bgSol : IsDoubleNullSolution 3 Λ Pbg OV rV φV := hBg.2.2.2.1
    obtain ⟨bgShape,bgFull,_,eqV,_⟩ := fullBg a
      ⟨(neg_le_neg (min_le_of_right_le (min_le_right _ _))).trans ha'.1,ha'.2⟩ V₀ hV.1
      Cbg O r φ OV rV φV hBg
    change Pfull = b0P n a V₀ at bgShape
    have phys : IsDoubleNullSolution 3 Λ Pfull Ofull rfull φfull := by rw [bgShape]; exact bgFull
    change EqOn Ofull OV Pbg ∧ EqOn rfull rV Pbg ∧ EqOn φfull φV Pbg at eqV
    have sub : Pbg ⊆ Pfull := union_subset_union (image_mono
      (show regionII c Λ a ⊆ Dbg from subset_union_right)) Subset.rfl
    let box := Icc a b ×ˢ Icc (0:ℝ) VSharp
    have inBg : box ⊆ Pbg := fun p h => Or.inr ⟨h.1.1,h.1.2.trans_lt (Elem.uEps_neg hε.1),h.2.1,h.2.2.trans hSharp.2⟩
    have cl : box ⊆ closure (interior Pbg) := by
      have eq : closure (interior box) = box := by
        dsimp only [box]; rw [interior_prod_eq,closure_prod_eq,closure_interior_Icc hab.ne,closure_interior_Icc hSharp.1.ne]
      exact eq ▸ closure_mono (interior_mono inBg)
    have inE {z : ℝ} (hz : z ∈ Icc 0 w) : (u,z) ∈ E :=
      ⟨hu.1,hu.2,hz.1,hz.2.trans (hw.2.trans hW)⟩
    have ext {z : ℝ} (hz : z ∈ Icc 0 w) : (u,z) ∈ regionExt a V₀ :=
      ⟨hu.1,hu0,hz.1,hz.2.trans (hw.2.trans hSharp.2)⟩
    have h0 : (u,0) ∈ Pbg := inBg ⟨hu,le_rfl,hSharp.1.le⟩
    have rU := (Model2.partialU_subset sub bgSol.2.1 h0
      (phys.2.2.2.1.differentiableOn (by decide) _ (sub h0))).symm.trans (DoubleNull.partialU_congr eqV.2.1 h0)
    have fU := (Model2.partialU_subset sub bgSol.2.1 h0
      (phys.2.2.2.2.1.differentiableOn (by decide) _ (sub h0))).symm.trans (DoubleNull.partialU_congr eqV.2.2 h0)
    obtain ⟨g,f⟩ := edge u hu
    change |Gt36.bondiGammabar PT rt (u,0)-Gt36.bondiGammabar Pfull rfull (u,0)| ≤ _ at g
    change |partialU PT ft (u,0)-(1-ε)*partialU Pfull φfull (u,0)| ≤ _ at f
    unfold Gt36.bondiGammabar at g
    rw [rU] at g
    rw [fU] at f
    have hpEnd : w ∈ Icc 0 w := ⟨hw.1,le_rfl⟩
    obtain ⟨rT,_,_,_,_,_,_,_,_,_,_,_,_,_,fT,_⟩ := weighted (u,w) (inE hpEnd)
    obtain ⟨_,_,_,_,fb,_,_,_,_,_,rb,_⟩ := hBg.2.2.2.2.2.2.2 (u,w) (ext hpEnd)
    apply first (abs_pos.mpr hu0.ne) hx₁ hw₁ ⟨hε.1.le,he1⟩ branch bgSol full
    · intro z hz
      have hb : (u,z) ∈ box := ⟨hu,hz.1,hz.2.trans hw.2⟩
      exact ⟨⟨inBg hb,cl hb⟩,Or.inr (inE hz)⟩
    · intro z hz
      obtain ⟨_,_,_,_,_,_,_,mf,_,_,_,_,_,_,_,_,_,_,_,mr,_⟩ := hBg.2.2.2.2.2.2.2 (u,z) (ext hz)
      obtain ⟨_,_,_,up,_⟩ := weighted (u,z) (inE hz)
      obtain ⟨_,_,_,_,_,_,dg,_,_,_,_,_,_,dn,_⟩ := bondi (u,z) (inE hz)
      rw [add_sub_cancel_right] at mf
      exact ⟨mr,mf,(pos _ (Or.inr (inE hz))).2,up,dg,dn⟩
    · simpa only [Prod.fst,abs_of_neg hu0] using rT
    · change |rV (u,w) - -u/2| ≤ _ at rb
      simpa only [abs_of_neg hu0] using rb
    · exact fT
    · exact fb
    · exact g
    · exact f

/-- Restriction of the full zero-label estimates to the terminal time range. -/
theorem Cond.exteriorFrozen_attained_incoming_and_terminal_comparisons (n : ℕ) (hn : 4 ≤ n) (c : ℝ) (hc : 0 < c)
    (hcn : c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n)) (Λ : ℝ) (hΛ : Λ < 0) :
    ∀ (Cbg : ℝ), Cbg > 0 → ∃ (η₀ : ℝ), η₀ > 0 ∧ ∀ η ∈ Set.Ioo (0 : ℝ) η₀,
      ∃ (U VStar C : ℝ), U > 0 ∧ VStar > 0 ∧ C > 0 ∧ ∃ B Cω Cη K : ℝ, 0 < B ∧ 0 < Cω ∧ 0 < Cη ∧ 0 < K ∧
      ∀ uIn ∈ Set.Ico (-U) 0, ∀ V₀ ∈ Set.Ioc 0 VStar, ∀ Ω2 r φ Ω2V rV φV : ℝ × ℝ → ℝ,
      IsSection3to5Background n c Λ uIn V₀ Cbg Ω2 r φ Ω2V rV φV →
      ∃ VSharp ∈ Set.Ioc (0 : ℝ) V₀, ∃ (ε₀ C_in : ℝ), ε₀ > 0 ∧ C_in > 0 ∧
      ∀ ε ∈ Set.Ioo (0 : ℝ) ε₀,
        let uEps := uEpsVal ε
        let cε := (1 - ε) * c
        let α := alphaC c
        let N : ℝ := n
        let nε : ℝ := 1 / (2 * (1 - cε ^ 2))
        let vEps := vCurve cε Λ uEps
        let VEps := coordV n vEps
        let D_bg := regionI c Λ uIn ∪ regionII c Λ uIn
        let P_bg := regionIIV n c Λ uIn ∪
          {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 < 0 ∧ 0 ≤ p.2 ∧ p.2 ≤ V₀}
        let D_bgV := (fun p : ℝ × ℝ => (p.1, coordV n p.2)) '' D_bg
        let P_full := D_bgV ∪
          {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 < 0 ∧ 0 ≤ p.2 ∧ p.2 ≤ V₀}
        let rBgV : ℝ × ℝ → ℝ := fun q =>
          if q.2 < 0 then r (q.1, -|q.2| ^ (2 * N)) else rV q
        let φBgV : ℝ × ℝ → ℝ := fun q =>
          if q.2 < 0 then φ (q.1, -|q.2| ^ (2 * N)) else φV q
        let Ω2BgV : ℝ × ℝ → ℝ := fun q =>
          if q.2 < 0 then
            2 * N * |q.2| ^ (2 * N - 1) * Ω2 (q.1, -|q.2| ^ (2 * N))
          else Ω2V q
        let RIε := regionIEpsSet c Λ uIn ε
        let S1 := regionIIEpsS1Set c Λ uIn ε
        let D1 := RIε ∪ S1
        let coordVε : ℝ → ℝ := coordVEpsMap c ε
        let S1V := (fun p : ℝ × ℝ => (p.1, coordVε p.2)) '' S1
        let tildeV : ℝ → ℝ := tildeVMap P_full c uEps ε Ω2BgV rBgV
        let tildeVEps := tildeV VEps
        let tildeV₀ := tildeV V₀
        let S2V := {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 ≤ uEps ∧ VEps ≤ p.2 ∧ p.2 ≤ 0}
        let S2T := (fun p : ℝ × ℝ => (p.1, tildeV p.2)) '' S2V
        let RExtT := {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 ≤ uEps ∧ 0 ≤ p.2 ∧ p.2 ≤ tildeV₀}
        let PT := S2T ∪ RExtT
        let RExtSharp := {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 ≤ uEps ∧ 0 ≤ p.2 ∧ p.2 ≤ VSharp}
        ∃ Ω2ε rε φε Ω2Veε rVeε φVeε Ω2Tε rTε φTε : ℝ × ℝ → ℝ,
          uIn < uEps ∧
          VSharp ≤ tildeV₀ ∧
          IsDoubleNullSolution 3 Λ D1 Ω2ε rε φε ∧
          HasCenterData D1 (phiCenterLog cε) Ω2ε rε φε ∧
          (∀ v, (uEps, v) ∈ D1 → rε (uEps, v) = r (uEps, v) ∧
            φε (uEps, v) = (1 - ε) * φ (uEps, v)) ∧
          (∀ p ∈ D1, 0 < partialV D1 rε p) ∧
          IsDoubleNullSolution 3 Λ S1V Ω2Veε rVeε φVeε ∧
          (∀ p ∈ S1, rVeε (p.1, coordVε p.2) = rε p ∧ φVeε (p.1, coordVε p.2) = φε p ∧
            Ω2Veε (p.1, coordVε p.2) = 2 * nε * |coordVε p.2| ^ (2 * nε - 1) * Ω2ε p) ∧
          IsDoubleNullSolution 3 Λ PT Ω2Tε rTε φTε ∧
          (∀ p ∈ PT, 0 < rTε p ∧ 0 < partialV PT rTε p) ∧
          (∀ u ∈ Set.Icc uIn uEps,
            rTε (u, tildeVEps) = rε (u, vEps) ∧ φTε (u, tildeVEps) = φε (u, vEps) ∧
            Ω2Tε (u, tildeVEps) * deriv tildeV VEps =
              2 * N * |VEps| ^ (2 * N - 1) * Ω2ε (u, vEps)) ∧
          (∀ V ∈ Set.Icc VEps V₀,
            rTε (uEps, tildeV V) = rBgV (uEps, V) ∧
            φTε (uEps, tildeV V) = (1 - ε) * φBgV (uEps, V) ∧
            Ω2Tε (uEps, tildeV V) = |uEps| ^ (-(ε * c ^ 2 * (2 - ε))) * Ω2BgV (uEps, V)) ∧
          -- Weighted `C³` estimates in `(u, Ṽ)` (L.2805–2807)
          (∀ p ∈ RExtT,
            let lΩTε : ℝ × ℝ → ℝ := fun q => Real.log (Ω2Tε q)
            |rTε p - -p.1 / 2| ≤ C * |p.1| ^ (c ^ 2 + 2) ∧
            |partialU PT rTε p + 1 / 2| ≤ C * |p.1| ^ (c ^ 2 + 1) ∧
            C⁻¹ * |p.1| ^ (c ^ 2 + 2) ≤ partialV PT rTε p ∧
            partialV PT rTε p ≤ C * |p.1| ^ (c ^ 2 + 2) ∧
            |rTε p| ≤ C * |p.1| ∧
            |partialV PT rTε p| ≤ C * |p.1| ^ (c ^ 2 + 2) ∧
            |partialV PT (partialV PT rTε) p| ≤ C * |p.1| ^ (2 * (c ^ 2 + 1) + 1) ∧
            |partialV PT (partialV PT (partialV PT rTε)) p| ≤
              C * |p.1| ^ (3 * (c ^ 2 + 1) + 1) ∧
            |partialV PT (partialV PT (partialV PT (partialV PT rTε))) p| ≤
              C * |p.1| ^ (4 * (c ^ 2 + 1) + 1) ∧
            C⁻¹ * |p.1| ^ (c ^ 2) ≤ Ω2Tε p ∧ Ω2Tε p ≤ C * |p.1| ^ (c ^ 2) ∧
            |partialV PT lΩTε p| ≤ C * |p.1| ^ (c ^ 2 + 1) ∧
            |partialV PT (partialV PT lΩTε) p| ≤ C * |p.1| ^ (2 * (c ^ 2 + 1)) ∧
            |partialV PT (partialV PT (partialV PT lΩTε)) p| ≤
              C * |p.1| ^ (3 * (c ^ 2 + 1)) ∧
            |partialV PT φTε p| ≤ C * |p.1| ^ (c ^ 2 + 1) ∧
            |partialV PT (partialV PT φTε) p| ≤ C * |p.1| ^ (2 * (c ^ 2 + 1)) ∧
            |partialV PT (partialV PT (partialV PT φTε)) p| ≤
              C * |p.1| ^ (3 * (c ^ 2 + 1)) ∧
            |partialU PT φTε p| ≤ C * |p.1| ^ (-1 : ℝ)) ∧
          -- Bondi `C³` estimates (L.2811–2812)
          (∀ p ∈ RExtT,
            let γTε := lapseGamma PT Ω2Tε rTε
            let γBarTε := lapseGammaBar PT rTε
            C⁻¹ * |p.1| ^ (-2 : ℝ) ≤ γTε p ∧ γTε p ≤ C * |p.1| ^ (-2 : ℝ) ∧
            |bondiDr1 PT rTε γTε p| ≤ C * |p.1| ^ (-3 : ℝ) ∧
            |bondiDr2 PT rTε γTε p| ≤ C * |p.1| ^ (-4 : ℝ) ∧
            |bondiDr3 PT rTε γTε p| ≤ C * |p.1| ^ (-5 : ℝ) ∧
            |γBarTε p| ≤ C ∧
            |bondiDr1 PT rTε γBarTε p| ≤ C * |p.1| ^ (-1 : ℝ) ∧
            |bondiDr2 PT rTε γBarTε p| ≤ C * |p.1| ^ (-2 : ℝ) ∧
            |bondiDr3 PT rTε γBarTε p| ≤ C * |p.1| ^ (-3 : ℝ) ∧
            |bondiDr1 PT rTε φTε p| ≤ C * |p.1| ^ (-1 : ℝ) ∧
            |bondiDr2 PT rTε φTε p| ≤ C * |p.1| ^ (-2 : ℝ) ∧
            |bondiDr3 PT rTε φTε p| ≤ C * |p.1| ^ (-3 : ℝ) ∧
            |partialU PT φTε p| ≤ C * |p.1| ^ (-1 : ℝ) ∧
            |bondiDr1 PT rTε (partialU PT φTε) p| ≤ C * |p.1| ^ (-2 : ℝ) ∧
            |bondiDr2 PT rTε (partialU PT φTε) p| ≤ C * |p.1| ^ (-3 : ℝ) ∧
            |bondiDr3 PT rTε (partialU PT φTε) p| ≤ C * |p.1| ^ (-4 : ℝ)) ∧
          (∀ W ∈ Set.Icc 0 tildeV₀,
            |φTε (uIn, W)| ≤ C_in ∧ |bondiDr1 PT rTε φTε (uIn, W)| ≤ C_in ∧
            |bondiDr2 PT rTε φTε (uIn, W)| ≤ C_in ∧ |bondiDr3 PT rTε φTε (uIn, W)| ≤ C_in) ∧
          (∀ u ∈ Icc uIn uEps, |u|^η ≤ ε →
            |Gt36.bondiGammabar PT rTε (u,0) - Gt36.bondiGammabar P_full rBgV (u,0)| ≤ B*ε*|u|^(2-η) ∧
            |partialU PT φTε (u,0) - (1-ε)*partialU P_full φBgV (u,0)| ≤ B*ε*|u|^(1-α-η) ∧
            |Real.log (Ω2Tε (u,0)) - Real.log (Ω2V (u,0))| ≤ Cω*ε*(1+Real.log (1/|u|)) ∧
            Cω*ε*(1+Real.log (1/|u|)) ≤ Cη*ε*|u|^(-η)) ∧
          (∀ p ∈ RExtSharp, |p.1|^η ≤ ε →
            |rTε p-rV p| ≤ K*ε*|p.1|^(c^2+2-η) ∧
            |partialU PT rTε p-partialU P_bg rV p| ≤ K*ε*(|p.1|^(2-η)+p.2*|p.1|^(c^2+1-η)) ∧
            |partialU PT φTε p-(1-ε)*partialU P_bg φV p| ≤ K*ε*|p.1|^(1-α-η) ∧
            |partialV PT φTε p-(1-ε)*partialV P_bg φV p| ≤ K*ε*|p.1|^(c^2+1-η)) := by 
  intro Cbg hCbg
  obtain ⟨m,hm,H⟩ := exteriorFrozen_attained_incoming_and_full_edge n hn c hc hcn Λ hΛ Cbg hCbg
  refine ⟨m,hm,?_⟩
  intro η hη
  obtain ⟨U,V,C,hU,hV,hC,B,L,J,K,hB,hL,hJ,hK,run⟩ := H η hη
  refine ⟨U,V,C,hU,hV,hC,B,L,J,K,hB,hL,hJ,hK,?_⟩
  intro a ha v hv O r f OV rV fV hBg
  obtain ⟨W,hW,e,I,he,hI,solve⟩ := run a ha v hv O r f OV rV fV hBg
  refine ⟨W,hW,e,I,he,hI,?_⟩
  intro ε hε
  obtain ⟨Op,rp,fp,O₁,r₁,f₁,Ot,rt,ft,time,width,paper,centre,top,slope,power,pair,
    full,pos,seam,terminal,weighted,bondi,inc,edge,first⟩ := solve ε hε
  exact ⟨Op,rp,fp,O₁,r₁,f₁,Ot,rt,ft,time,width,paper,centre,top,slope,power,pair,
    full,pos,seam,terminal,weighted,bondi,inc,fun u hu _ => edge u hu,first⟩

/-- The full incoming absolute bounds for the attained exterior solution. -/
theorem Cond.exteriorFrozen_attained_incoming (n : ℕ) (hn : 4 ≤ n) (c : ℝ) (hc : 0 < c)
    (hcn : c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n)) (Λ : ℝ) (hΛ : Λ < 0) :
    ∀ (Cbg : ℝ), Cbg > 0 → ∃ (η₀ : ℝ), η₀ > 0 ∧ ∀ η ∈ Set.Ioo (0 : ℝ) η₀,
      ∃ (U VStar C : ℝ), U > 0 ∧ VStar > 0 ∧ C > 0 ∧
      ∀ uIn ∈ Set.Ico (-U) 0, ∀ V₀ ∈ Set.Ioc 0 VStar, ∀ Ω2 r φ Ω2V rV φV : ℝ × ℝ → ℝ,
      IsSection3to5Background n c Λ uIn V₀ Cbg Ω2 r φ Ω2V rV φV →
      ∃ VSharp ∈ Set.Ioc (0 : ℝ) V₀, ∃ (ε₀ C_in : ℝ), ε₀ > 0 ∧ C_in > 0 ∧
      ∀ ε ∈ Set.Ioo (0 : ℝ) ε₀,
        let uEps := uEpsVal ε
        let cε := (1 - ε) * c
        let α := alphaC c
        let N : ℝ := n
        let nε : ℝ := 1 / (2 * (1 - cε ^ 2))
        let vEps := vCurve cε Λ uEps
        let VEps := coordV n vEps
        let D_bg := regionI c Λ uIn ∪ regionII c Λ uIn
        let P_bg := regionIIV n c Λ uIn ∪
          {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 < 0 ∧ 0 ≤ p.2 ∧ p.2 ≤ V₀}
        let D_bgV := (fun p : ℝ × ℝ => (p.1, coordV n p.2)) '' D_bg
        let P_full := D_bgV ∪
          {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 < 0 ∧ 0 ≤ p.2 ∧ p.2 ≤ V₀}
        let rBgV : ℝ × ℝ → ℝ := fun q =>
          if q.2 < 0 then r (q.1, -|q.2| ^ (2 * N)) else rV q
        let φBgV : ℝ × ℝ → ℝ := fun q =>
          if q.2 < 0 then φ (q.1, -|q.2| ^ (2 * N)) else φV q
        let Ω2BgV : ℝ × ℝ → ℝ := fun q =>
          if q.2 < 0 then
            2 * N * |q.2| ^ (2 * N - 1) * Ω2 (q.1, -|q.2| ^ (2 * N))
          else Ω2V q
        let RIε := regionIEpsSet c Λ uIn ε
        let S1 := regionIIEpsS1Set c Λ uIn ε
        let D1 := RIε ∪ S1
        let coordVε : ℝ → ℝ := coordVEpsMap c ε
        let S1V := (fun p : ℝ × ℝ => (p.1, coordVε p.2)) '' S1
        let tildeV : ℝ → ℝ := tildeVMap P_full c uEps ε Ω2BgV rBgV
        let tildeVEps := tildeV VEps
        let tildeV₀ := tildeV V₀
        let S2V := {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 ≤ uEps ∧ VEps ≤ p.2 ∧ p.2 ≤ 0}
        let S2T := (fun p : ℝ × ℝ => (p.1, tildeV p.2)) '' S2V
        let RExtT := {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 ≤ uEps ∧ 0 ≤ p.2 ∧ p.2 ≤ tildeV₀}
        let PT := S2T ∪ RExtT
        let RExtSharp := {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 ≤ uEps ∧ 0 ≤ p.2 ∧ p.2 ≤ VSharp}
        ∃ Ω2ε rε φε Ω2Veε rVeε φVeε Ω2Tε rTε φTε : ℝ × ℝ → ℝ,
          uIn < uEps ∧
          VSharp ≤ tildeV₀ ∧
          IsDoubleNullSolution 3 Λ D1 Ω2ε rε φε ∧
          HasCenterData D1 (phiCenterLog cε) Ω2ε rε φε ∧
          (∀ v, (uEps, v) ∈ D1 → rε (uEps, v) = r (uEps, v) ∧
            φε (uEps, v) = (1 - ε) * φ (uEps, v)) ∧
          (∀ p ∈ D1, 0 < partialV D1 rε p) ∧
          IsDoubleNullSolution 3 Λ S1V Ω2Veε rVeε φVeε ∧
          (∀ p ∈ S1, rVeε (p.1, coordVε p.2) = rε p ∧ φVeε (p.1, coordVε p.2) = φε p ∧
            Ω2Veε (p.1, coordVε p.2) = 2 * nε * |coordVε p.2| ^ (2 * nε - 1) * Ω2ε p) ∧
          IsDoubleNullSolution 3 Λ PT Ω2Tε rTε φTε ∧
          (∀ p ∈ PT, 0 < rTε p ∧ 0 < partialV PT rTε p) ∧
          (∀ u ∈ Set.Icc uIn uEps,
            rTε (u, tildeVEps) = rε (u, vEps) ∧ φTε (u, tildeVEps) = φε (u, vEps) ∧
            Ω2Tε (u, tildeVEps) * deriv tildeV VEps =
              2 * N * |VEps| ^ (2 * N - 1) * Ω2ε (u, vEps)) ∧
          (∀ V ∈ Set.Icc VEps V₀,
            rTε (uEps, tildeV V) = rBgV (uEps, V) ∧
            φTε (uEps, tildeV V) = (1 - ε) * φBgV (uEps, V) ∧
            Ω2Tε (uEps, tildeV V) = |uEps| ^ (-(ε * c ^ 2 * (2 - ε))) * Ω2BgV (uEps, V)) ∧
          -- Weighted `C³` estimates in `(u, Ṽ)` (L.2805–2807)
          (∀ p ∈ RExtT,
            let lΩTε : ℝ × ℝ → ℝ := fun q => Real.log (Ω2Tε q)
            |rTε p - -p.1 / 2| ≤ C * |p.1| ^ (c ^ 2 + 2) ∧
            |partialU PT rTε p + 1 / 2| ≤ C * |p.1| ^ (c ^ 2 + 1) ∧
            C⁻¹ * |p.1| ^ (c ^ 2 + 2) ≤ partialV PT rTε p ∧
            partialV PT rTε p ≤ C * |p.1| ^ (c ^ 2 + 2) ∧
            |rTε p| ≤ C * |p.1| ∧
            |partialV PT rTε p| ≤ C * |p.1| ^ (c ^ 2 + 2) ∧
            |partialV PT (partialV PT rTε) p| ≤ C * |p.1| ^ (2 * (c ^ 2 + 1) + 1) ∧
            |partialV PT (partialV PT (partialV PT rTε)) p| ≤
              C * |p.1| ^ (3 * (c ^ 2 + 1) + 1) ∧
            |partialV PT (partialV PT (partialV PT (partialV PT rTε))) p| ≤
              C * |p.1| ^ (4 * (c ^ 2 + 1) + 1) ∧
            C⁻¹ * |p.1| ^ (c ^ 2) ≤ Ω2Tε p ∧ Ω2Tε p ≤ C * |p.1| ^ (c ^ 2) ∧
            |partialV PT lΩTε p| ≤ C * |p.1| ^ (c ^ 2 + 1) ∧
            |partialV PT (partialV PT lΩTε) p| ≤ C * |p.1| ^ (2 * (c ^ 2 + 1)) ∧
            |partialV PT (partialV PT (partialV PT lΩTε)) p| ≤
              C * |p.1| ^ (3 * (c ^ 2 + 1)) ∧
            |partialV PT φTε p| ≤ C * |p.1| ^ (c ^ 2 + 1) ∧
            |partialV PT (partialV PT φTε) p| ≤ C * |p.1| ^ (2 * (c ^ 2 + 1)) ∧
            |partialV PT (partialV PT (partialV PT φTε)) p| ≤
              C * |p.1| ^ (3 * (c ^ 2 + 1)) ∧
            |partialU PT φTε p| ≤ C * |p.1| ^ (-1 : ℝ)) ∧
          -- Bondi `C³` estimates (L.2811–2812)
          (∀ p ∈ RExtT,
            let γTε := lapseGamma PT Ω2Tε rTε
            let γBarTε := lapseGammaBar PT rTε
            C⁻¹ * |p.1| ^ (-2 : ℝ) ≤ γTε p ∧ γTε p ≤ C * |p.1| ^ (-2 : ℝ) ∧
            |bondiDr1 PT rTε γTε p| ≤ C * |p.1| ^ (-3 : ℝ) ∧
            |bondiDr2 PT rTε γTε p| ≤ C * |p.1| ^ (-4 : ℝ) ∧
            |bondiDr3 PT rTε γTε p| ≤ C * |p.1| ^ (-5 : ℝ) ∧
            |γBarTε p| ≤ C ∧
            |bondiDr1 PT rTε γBarTε p| ≤ C * |p.1| ^ (-1 : ℝ) ∧
            |bondiDr2 PT rTε γBarTε p| ≤ C * |p.1| ^ (-2 : ℝ) ∧
            |bondiDr3 PT rTε γBarTε p| ≤ C * |p.1| ^ (-3 : ℝ) ∧
            |bondiDr1 PT rTε φTε p| ≤ C * |p.1| ^ (-1 : ℝ) ∧
            |bondiDr2 PT rTε φTε p| ≤ C * |p.1| ^ (-2 : ℝ) ∧
            |bondiDr3 PT rTε φTε p| ≤ C * |p.1| ^ (-3 : ℝ) ∧
            |partialU PT φTε p| ≤ C * |p.1| ^ (-1 : ℝ) ∧
            |bondiDr1 PT rTε (partialU PT φTε) p| ≤ C * |p.1| ^ (-2 : ℝ) ∧
            |bondiDr2 PT rTε (partialU PT φTε) p| ≤ C * |p.1| ^ (-3 : ℝ) ∧
            |bondiDr3 PT rTε (partialU PT φTε) p| ≤ C * |p.1| ^ (-4 : ℝ)) ∧
          (∀ W ∈ Set.Icc 0 tildeV₀,
            |φTε (uIn, W)| ≤ C_in ∧ |bondiDr1 PT rTε φTε (uIn, W)| ≤ C_in ∧
            |bondiDr2 PT rTε φTε (uIn, W)| ≤ C_in ∧ |bondiDr3 PT rTε φTε (uIn, W)| ≤ C_in) := by
  intro Cbg hCbg
  obtain ⟨m,hm,H⟩ := Cond.exteriorFrozen_attained_incoming_and_terminal_comparisons n hn c hc hcn Λ hΛ Cbg hCbg
  refine ⟨m,hm,?_⟩
  intro η hη
  obtain ⟨U,V,C,hU,hV,hC,_,_,_,_,_,_,_,_,run⟩ := H η hη
  refine ⟨U,V,C,hU,hV,hC,?_⟩
  intro a ha v hv O r f OV rV fV hBg
  obtain ⟨W,hW,e,I,he,hI,solve⟩ := run a ha v hv O r f OV rV fV hBg
  refine ⟨W,hW,e,I,he,hI,?_⟩
  intro ε hε
  obtain ⟨Op,rp,fp,O₁,r₁,f₁,Ot,rt,ft,time,width,paper,centre,top,slope,power,pair,
    full,pos,seam,terminal,weighted,bondi,inc,_⟩ := solve ε hε
  exact ⟨Op,rp,fp,O₁,r₁,f₁,Ot,rt,ft,time,width,paper,centre,top,slope,power,pair,
    full,pos,seam,terminal,weighted,bondi,inc⟩

end CriticalCollapse
