module

public import CriticalCollapse.Proofs.CondP_exterior_region_epsilon_proposition.FiniteBackground
public import CriticalCollapse.Proofs.CondP_exterior_region_epsilon_proposition.AttainedInterior
public import CriticalCollapse.Proofs.CondP_exterior_region_epsilon_proposition.CorrectedRectangle
public import CriticalCollapse.Proofs.CondP_exterior_region_epsilon_proposition.AttainedWeights
public import CriticalCollapse.Proofs.CondP_exterior_region_epsilon_proposition.AttainedBondi

public import CriticalCollapse.Proofs.CondP_exterior_region_epsilon_proposition.FrozenBranchBackground

public import CriticalCollapse.Proofs.CondP_exterior_region_epsilon_proposition.FrozenSharpEdge

@[expose] public section

namespace CriticalCollapse.Cond

open Set B0 B0x287 Elem DoubleNull Geom LocRi191 P66ExtA

/-- The corrected frozen solution and matching clauses follow from one
finite prescribed development of the supplied background, with the weighted
double-null and Bondi exterior estimates. -/
theorem exteriorFrozen_attained_with_full_edge (n : ℕ) (hn : 4 ≤ n) (c : ℝ) (hc : 0 < c)
    (hcn : c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n)) (Λ : ℝ) (hΛ : Λ < 0) :
    ∀ (Cbg : ℝ), Cbg > 0 → ∃ (η₀ : ℝ), η₀ > 0 ∧ ∀ η ∈ Set.Ioo (0 : ℝ) η₀,
      ∃ (U VStar C : ℝ), U > 0 ∧ VStar > 0 ∧ C > 0 ∧ ∃ B > 0,
      ∀ uIn ∈ Set.Ico (-U) 0, ∀ V₀ ∈ Set.Ioc 0 VStar, ∀ Ω2 r φ Ω2V rV φV : ℝ × ℝ → ℝ,
      IsSection3to5Background n c Λ uIn V₀ Cbg Ω2 r φ Ω2V rV φV →
      ∃ VSharp ∈ Set.Ioc (0 : ℝ) V₀, ∃ ε₀ > 0,
      ∀ ε ∈ Set.Ioo (0 : ℝ) ε₀,
        let uEps := uEpsVal ε
        let cε := (1 - ε) * c
        let N : ℝ := n
        let nε : ℝ := 1 / (2 * (1 - cε ^ 2))
        let vEps := vCurve cε Λ uEps
        let VEps := coordV n vEps
        let D_bg := regionI c Λ uIn ∪ regionII c Λ uIn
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
        let S1 := CriticalCollapse.regionIIEpsS1Set c Λ uIn ε
        let D1 := RIε ∪ S1
        let coordVε : ℝ → ℝ := CriticalCollapse.coordVEpsMap c ε
        let S1V := (fun p : ℝ × ℝ => (p.1, coordVε p.2)) '' S1
        let tildeV : ℝ → ℝ := CriticalCollapse.tildeVMap P_full c uEps ε Ω2BgV rBgV
        let tildeVEps := tildeV VEps
        let tildeV₀ := tildeV V₀
        let S2V := {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 ≤ uEps ∧ VEps ≤ p.2 ∧ p.2 ≤ 0}
        let S2T := (fun p : ℝ × ℝ => (p.1, tildeV p.2)) '' S2V
        let RExtT := {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 ≤ uEps ∧ 0 ≤ p.2 ∧ p.2 ≤ tildeV₀}
        let PT := S2T ∪ RExtT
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
          (∀ u ∈ Icc uIn uEps,
            |Gt36.bondiGammabar PT rTε (u,0) - Gt36.bondiGammabar P_full rBgV (u,0)| ≤
              B*ε*|u|^(2-η) ∧
            |partialU PT φTε (u,0) - (1-ε)*partialU P_full φBgV (u,0)| ≤
              B*ε*|u|^(1-alphaC c-η)) := by
  have hcEq : c = b0c n := by
    have hSq := hcn.trans (b0c_sq_eq n hn).symm
    have hSum := add_pos hc (b0Par_c_pos n hn)
    have hMul : (c - b0c n) * (c + b0c n) = 0 := by nlinarith only [hSq]
    exact sub_eq_zero.mp ((mul_eq_zero.mp hMul).resolve_right hSum.ne')
  subst c
  let c := b0c n
  let H := NCData.curveCoeffEps c Λ 0 ^ (-(1 / (c^2+1)))
  have hH : 0 < H := by
    have hK := RrChainA.rrP_curveCoefficient_pos (c := c) (eps := 0) hΛ
    exact Real.rpow_pos_of_pos hK _
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hη₀ : 0 < 1 / (4 * (n : ℝ)) := by positivity
  have hc1 : c ^ 2 < 1 := by
    dsimp [c]
    rw [b0c_sq_eq n hn]
    exact (div_lt_one (by positivity)).mpr (by linarith)
  intro Cbg hCbg
  refine ⟨1 / (4 * (n : ℝ)),hη₀,?_⟩
  intro η hη
  obtain ⟨UF,Vstar,CW,KB,hUF,hVstar,hCW,hKB,hFinite⟩ :=
    exteriorFinite_attained n hn hΛ hη.1 hη.2.le hCbg
  obtain ⟨UD,hUD,hDom⟩ := RiiOwnerA.riiBc_domain n hn Λ hΛ
  obtain ⟨US,hUS,hSeam⟩ := exteriorCorrectedSeam_in_fullCone n hn hc hΛ
  obtain ⟨UB,hUB,hBefore⟩ := exteriorPerturbedSeam_below_background (by omega : 1 ≤ n) hc hΛ
  let C := max CW KB
  have hC : 0 < C := hCW.trans_le (le_max_left _ _)
  let U := min UF (min UD (min US (min UB (H/2))))
  have hηone : η ≤ 1 := hη.2.le.trans ((div_le_iff₀ (by positivity : 0 < 4*(n:ℝ))).2
    (by have hfour : (4:ℝ) ≤ n := by exact_mod_cast hn
        linarith))
  obtain ⟨B,hB,UE,hUE,VE,hVE,edge⟩ := exteriorFrozen_sharpZeroEdge_on_development n hn hΛ hCbg hη.1 hηone
  refine ⟨min U UE,min Vstar VE,C,lt_min (lt_min hUF (lt_min hUD (lt_min hUS (lt_min hUB (half_pos hH))))) hUE,
    lt_min hVstar hVE,hC,B,hB,?_⟩
  intro a ha' V₀ hV' Ωp rp φp ΩV rV φV hBg
  have ha : a ∈ Ico (-U) 0 := ⟨(neg_le_neg (min_le_left _ _)).trans ha'.1,ha'.2⟩
  have hV₀ : V₀ ∈ Ioc 0 Vstar := ⟨hV'.1,hV'.2.trans (min_le_left _ _)⟩
  obtain ⟨eE,heE,atEdge⟩ := edge a ⟨(neg_le_neg (min_le_right _ _)).trans ha'.1,ha'.2⟩ V₀
    ⟨hV'.1,hV'.2.trans (min_le_right _ _)⟩ Ωp rp φp ΩV rV φV hBg
  have hCut {A : ℝ} (hA : U ≤ A) : a ∈ Ico (-A) 0 :=
    ⟨(neg_le_neg hA).trans ha.1,ha.2⟩
  have hD : CriticalCollapse.regionI c Λ a ∪ CriticalCollapse.regionII c Λ a = b0D a :=
    hDom c hcn a (hCut (min_le_of_right_le (min_le_left _ _)))
  obtain ⟨hFull,hBgSol,_,_,_,_,hBgSlope⟩ := exteriorBackground_fullLift hn hΛ ha.2 hV₀.1 hBg hD
  let Ω := fun p : ℝ × ℝ => if p.2 < 0 then
      2 * (n : ℝ) * |p.2|^(2*(n : ℝ)-1) * Ωp (p.1,-|p.2|^(2*(n : ℝ))) else ΩV p
  let r := fun p : ℝ × ℝ => if p.2 < 0 then rp (p.1,-|p.2|^(2*(n : ℝ))) else rV p
  let φ := fun p : ℝ × ℝ => if p.2 < 0 then φp (p.1,-|p.2|^(2*(n : ℝ))) else φV p
  rw [hFull] at hBgSol hBgSlope
  change IsDoubleNullSolution 3 Λ (b0P n a V₀) Ω r φ at hBgSol
  change ∀ p ∈ b0P n a V₀, 0 < partialV (b0P n a V₀) r p at hBgSlope
  let κ := kappaLN n c Λ
  let CE := max (max Cbg (Cbg*(κ/2))) 1
  let W := min 1 (κ/(2*CE))*(4 : ℝ)^(-(c^2+2))*V₀/2
  obtain ⟨eF,heF,hAttain⟩ := hFinite a (hCut (min_le_left _ _)) V₀ hV₀ Ωp rp φp ΩV rV φV hBg
  obtain ⟨eS,heS,hSourceSeam⟩ := hSeam a (hCut (min_le_of_right_le
    (min_le_of_right_le (min_le_left _ _))))
  have haH : |a| < H := by
    have h := (hCut (show U ≤ H/2 from min_le_of_right_le (min_le_of_right_le
      (min_le_of_right_le (min_le_of_right_le le_rfl))))).1
    rw [abs_of_neg ha.2]
    linarith
  obtain ⟨eC,heC,hOrder⟩ := NCData.exists_smallEps_orderCutoff hΛ hc.ne' haH
  have hκ : 0 < κ := by
    have hΛ' := abs_pos.mpr hΛ.ne
    dsimp [κ,kappaLN]
    positivity
  have hCE : 0 < CE := zero_lt_one.trans_le (le_max_right _ _)
  have hW : 0 < W := by
    dsimp only [W]
    exact half_pos (mul_pos (mul_pos (lt_min one_pos (by positivity))
      (Real.rpow_pos_of_pos (by norm_num) _)) hV₀.1)
  have hW' : W < V₀ := by
    have hp : (4:ℝ)^(-(c^2+2)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by nlinarith [sq_nonneg c])
    have hk := mul_le_mul (min_le_left (1 : ℝ) (κ/(2*CE))) hp
      (by positivity : 0 ≤ (4:ℝ)^(-(c^2+2))) zero_le_one
    rw [one_mul] at hk
    dsimp only [W]
    linarith only [mul_le_mul_of_nonneg_right hk hV₀.1.le,hV₀.1]
  let e := min eF (min eS (min eC (1/2)))
  refine ⟨W,⟨hW,hW'.le⟩,min e eE,lt_min (lt_min heF (lt_min heS (lt_min heC (by norm_num)))) heE,?_⟩
  intro ε hε'
  have hε : ε ∈ Ioo 0 e := ⟨hε'.1,hε'.2.trans_le (min_le_left _ _)⟩
  have heF' : ε ∈ Ioo 0 eF := ⟨hε.1,hε.2.trans_le (min_le_left _ _)⟩
  have heS' : ε ∈ Ioo 0 eS := ⟨hε.1,hε.2.trans_le
    (min_le_of_right_le (min_le_left _ _))⟩
  have heC' : ε < eC := hε.2.trans_le (min_le_of_right_le (min_le_of_right_le (min_le_left _ _)))
  have heh : ε ∈ Ioo (0 : ℝ) (1/2) := ⟨hε.1,hε.2.trans_le
    (min_le_of_right_le (min_le_of_right_le (min_le_right _ _)))⟩
  let b := uEpsVal ε
  let s := vCurve ((1-ε)*c) Λ b
  let S := coordV n s
  let P := b0P n a V₀
  let T := CriticalCollapse.tildeVMap P c b ε Ω r
  let J := Icc (T S) (T V₀)
  let V := Function.invFunOn T (Icc S V₀)
  have hSsrc : Rrx294.epsilonVSeam n c Λ ε = S := by
    simp only [S,s,Rrx294.epsilonVSeam,Rrx294.epsilonSeam,Eps290.vCurveEps_eq_vCurve]
    rfl
  obtain ⟨hb,hS,he1⟩ := hSourceSeam ε heS'
  change b ∈ Ioo a 0 at hb
  change S ∈ Ioo (b0VGamma n b) 0 at hS
  obtain ⟨K,k,O,G,XL,d,hMax,hK',hOverlap,hK,hData,hNegData,hO,hOpos,hOaxis,hOeq,
    hab,hKS,hSn,hLo,hWpos,hT,hKcut,hTerminal,hDomain,hImage,hWidth,hRest⟩ := hAttain ε heF'
  change Rrx294.epsilonVSeam n (b0c n) Λ ε = S at hSsrc
  simp only [hSsrc] at hKS hLo hT hKcut hTerminal hImage hWidth hRest
  have hKcut' : IsIncrDiffeoOn 4 K (Function.invFunOn K (Icc S V₀))
      (Icc S V₀) (Icc (K S) (K V₀)) := hKcut
  have hcε : 0 < (1-ε)*c := mul_pos (by linarith [heh.2]) hc
  have hcε1 : ((1-ε)*c)^2 < 1 := by
    have hlt : (1-ε)*c < c := by nlinarith only [mul_pos hε.1 hc]
    exact (pow_lt_pow_left₀ hlt hcε.le (by decide : (2 : ℕ) ≠ 0)).trans hc1
  have hs : s < 0 := Riixi300.xi_vCurve_neg_of_neg hcε.ne' hΛ hb.2
  obtain ⟨hce,hSmall⟩ := hOrder ε hε.1 heC'
  have hFloor (u : ℝ) (hu : u ∈ Icc a b) : u < vCurve ((1-ε)*c) Λ u := by
    have h := NCData.vCurveEps_gt_u_onInterval hΛ hce ha.2 hb.2 hSmall u hu
    simpa only [Eps290.vCurveEps_eq_vCurve,NCData.cEps] using h
  have hCeil (u : ℝ) (hu : u ∈ Icc a b) : vCurve ((1-ε)*c) Λ u ≤ s := by
    have hNeg := hu.2.trans_lt hb.2
    have hPow : |b|^(((1-ε)*c)^2+2) ≤ |u|^(((1-ε)*c)^2+2) := by
      apply Real.rpow_le_rpow (abs_nonneg _) _ (by positivity)
      rw [abs_of_neg hb.2,abs_of_neg hNeg]
      exact neg_le_neg hu.2
    dsimp [s]
    rw [Riid288.vCurve_eq (sq_pos_of_pos hcε), Riid288.vCurve_eq (sq_pos_of_pos hcε)]
    exact neg_le_neg (mul_le_mul_of_nonneg_left hPow (Riid288.curveK_pos _ hΛ).le)
  have hbs : b < s := hFloor b ⟨hab.le,le_rfl⟩
  have hbB : b ∈ Ico (-UB) 0 := ⟨(hCut (min_le_of_right_le (min_le_of_right_le
    (min_le_of_right_le (min_le_left _ _))))).1.trans hab.le,hb.2⟩
  have hSB : S < b0VC n Λ b := by
    have h := hBefore b hbB ε heh
    rw [(B0ChainA.hyp51_frozen_chart hn Λ a).2]
    exact h
  have hNative (v : ℝ) (hv : v ∈ Icc b s) :=
    exteriorFirstDomain_terminalChart hn hbs hs hV₀.1 hSB.le hOverlap v hv
  have hKS' : K S = s := (hNative s ⟨hbs.le,le_rfl⟩).2
  have hTop : s ≤ K V₀ := by
    rw [← hKS']
    exact hKcut'.strictMonoOn.monotoneOn ⟨le_rfl,(hS.2.trans hV₀.1).le⟩
      ⟨(hS.2.trans hV₀.1).le,le_rfl⟩ (hS.2.trans hV₀.1).le
  have hBgSeg (v : ℝ) (hv : v ∈ Icc b s) : (b,v) ∈ b0D a :=
    ⟨hab.le,hv.1,hv.2.trans_lt hs⟩
  have hPaper : IsDoubleNullSolution 3 Λ (b0D a) Ωp rp φp := hD ▸ hBg.1 3 (by norm_num)
  have hPaperSlope (v : ℝ) (hv : v ∈ Icc b s) : 0 < partialV (b0D a) rp (b,v) := by
    rw [← hD]
    exact hBg.2.2.2.2.2.1 _ (hD.symm ▸ hBgSeg v hv)
  have hPaperTrace (v : ℝ) (hv : v ∈ Icc b s) :
      d.radius (b,v) = rp (b,v) ∧ d.scalar (b,v) = (1-ε)*φp (b,v) := by
    obtain ⟨hv',hLabel⟩ := hNative v hv
    have hv0 := hv.2.trans_lt hs
    have hVn : coordV n v < 0 := b0Vchart_neg hv0
    have hi : -|coordV n v|^(2*(n : ℝ)) = v := b0vOfV_b0Vchart hn hv0
    obtain ⟨hr,_,hφ⟩ := hData (coordV n v) hv'
    change d.radius (b,K (coordV n v)) = r (b,coordV n v) at hr
    change d.scalar (b,K (coordV n v)) = (1-ε)*φ (b,coordV n v) at hφ
    rw [hLabel] at hr hφ
    simpa only [r,φ,ite_eq_left hVn,hi] using And.intro hr hφ
  have hD1 := exteriorFirstDomain_eq fun u hu => ⟨(hFloor u hu).le,hCeil u hu⟩
  obtain ⟨hD1Sol,hD1Centre,hD1Trace,hD1Slope⟩ :=
    exteriorFirstDomain_of_attained hΛ hab hb.2 hbs hTop d hDomain hPaper hBgSeg hPaperSlope hPaperTrace
  obtain ⟨Ω₁,r₁,φ₁,hS1Sol,hS1Trace⟩ :=
    exteriorFirstStrip_power hΛ hε.1 hcε.ne' hcε1 hab hTop (fun u hu => (hFloor u hu).le) d hDomain
  have hDJ := (exteriorMixedChart_seam (by omega : 1 ≤ n) hs (hS.1.trans hSB) hV₀.1
    (hK' S).1 hOverlap ⟨hS.1.le,hSB.le⟩).2
  have hSeamTrace (u : ℝ) (hu : u ∈ Icc a b) :
      d.radius (u,K S) = d.radius (u,s) ∧ d.scalar (u,K S) = d.scalar (u,s) ∧
      d.lapse (u,K S) * derivWithin K (Icc S V₀) S =
        2*(n : ℝ)*|S|^(2*(n : ℝ)-1)*d.lapse (u,s) := by
    rw [hKS', hDJ]
    exact ⟨rfl,rfl,mul_comm _ _⟩
  change ∀ w ∈ J, _ at hTerminal
  obtain ⟨hPT,hPTpos,hPTSeam,hPTTerminal⟩ :=
    exteriorCorrectedRectangle_of_attained hΛ hab hb.2 hV₀.1 hS
      (mul_pos hε.1 (by linarith [he1])) hBgSol hBgSlope hKcut' hKS
      d hDomain hSeamTrace hTerminal
  let E := Icc a b ×ˢ Icc 0 (T V₀)
  let PT := (fun p : ℝ × ℝ => (p.1,T p.2)) '' (Icc a b ×ˢ Icc S 0) ∪ E
  let H := K ∘ V
  let ΩT := outgoingChartLapse J H d.lapse
  let rT := outgoingChartField H d.radius
  let φT := outgoingChartField H d.scalar
  have hTpos : 0 < T V₀ := hWpos
  have hTneg : T S < 0 := hLo
  change IsIncrDiffeoOn 4 T V (Icc S V₀) J at hT
  have hHchart := exteriorOutgoingChart_compose hT hKcut'
  have hI : Icc 0 (T V₀) ⊆ J := Icc_subset_Icc_left hTneg.le
  have hWwidth : 2*W ≤ T V₀ := hRest.2.1
  obtain ⟨_,_,_,_,_,_,_,ΩE,rE,φE,eΩ,er,eφ,_,_,hWeighted,hBondi⟩ := hRest
  change EqOn ΩE (outgoingChartLapse (Icc 0 (T V₀)) H d.lapse) E at eΩ
  have eΩT : EqOn ΩT ΩE E := by
    intro p hp
    have hd := (hHchart.contDiffOn.differentiableOn (by norm_num) _ (hI hp.2)).hasDerivWithinAt
    have hEq := (hd.mono hI).derivWithin (uniqueDiffOn_Icc hTpos p.2 hp.2)
    change d.lapse (p.1,H p.2) * derivWithin H J p.2 = ΩE p
    rw [← hEq]
    exact (eΩ hp).symm
  have hWeights := exteriorAttained_weightedRows
    (show IsDoubleNullSolution 3 Λ PT ΩT rT φT from hPT)
    (show E ⊆ PT from subset_union_right) ((uniqueDiffOn_Icc hab).prod (uniqueDiffOn_Icc hTpos))
    eΩT er.symm eφ.symm hWeighted
  have hPTgeom : PT = Icc a b ×ˢ Icc (T S) (T V₀) :=
    (exteriorTildeVMap_domain (c := c) (ε := ε) ⟨hab.le,hb.2⟩ hS.2 hV₀.1 hS.1.le
      hBgSol hBgSlope).2.2.2.2
  have applyEdge := atEdge ε ⟨hε'.1,hε'.2.trans_le (min_le_right _ _)⟩ K k XL d hOverlap hK' hK
    (fun z hz => ⟨(hData z hz).1,(hData z hz).2.2⟩) hDomain
  simp only [hSsrc] at applyEdge
  have hEdge := applyEdge hT
    (hPTgeom ▸ (show IsDoubleNullSolution 3 Λ PT ΩT rT φT from hPT).2.2.2.1.differentiableOn (by decide))
    (hPTgeom ▸ (show IsDoubleNullSolution 3 Λ PT ΩT rT φT from hPT).2.2.2.2.1.differentiableOn (by decide))
  have hInt : PT ⊆ closure (interior PT) := by
    have hCloseU : closure (interior (Icc a b)) = Icc a b :=
      closure_interior_Icc hab.ne
    have hCloseV : closure (interior (Icc (T S) (T V₀))) = Icc (T S) (T V₀) :=
      closure_interior_Icc (hTneg.trans hTpos).ne
    rw [hPTgeom, interior_prod_eq, closure_prod_eq, hCloseU, hCloseV]
  have hBondiRows := exteriorAttained_bondiRows hab hb.2 hTpos
    (show IsDoubleNullSolution 3 Λ PT ΩT rT φT from hPT) hInt hPTpos
    (show E ⊆ PT from subset_union_right) eΩT.symm er eφ hBondi
  have widen {B x q : ℝ} (hBC : B ≤ C) (hq : 0 ≤ q) (hx : x ≤ B * q) : x ≤ C * q :=
    hx.trans (mul_le_mul_of_nonneg_right hBC hq)
  have narrow {B x q : ℝ} (hB : 0 < B) (hBC : B ≤ C) (hq : 0 ≤ q) (hx : B⁻¹ * q ≤ x) :
      C⁻¹ * q ≤ x := (mul_le_mul_of_nonneg_right (inv_anti₀ hB hBC) hq).trans hx
  dsimp only
  change ((fun p : ℝ × ℝ => (p.1,coordV n p.2)) ''
    (CriticalCollapse.regionI (b0c n) Λ a ∪ CriticalCollapse.regionII (b0c n) Λ a) ∪
    {p : ℝ × ℝ | a ≤ p.1 ∧ p.1 < 0 ∧ 0 ≤ p.2 ∧ p.2 ≤ V₀}) = b0P n a V₀ at hFull
  change CriticalCollapse.regionIEpsSet (b0c n) Λ a ε ∪
    CriticalCollapse.regionIIEpsS1Set (b0c n) Λ a ε = kM a b s at hD1
  rw [hFull,hD1]
  have hS2set : {p : ℝ × ℝ | a ≤ p.1 ∧ p.1 ≤ uEpsVal ε ∧
      coordV n (vCurve ((1-ε)*b0c n) Λ (uEpsVal ε)) ≤ p.2 ∧ p.2 ≤ 0} =
      Icc a b ×ˢ Icc S 0 := by
    ext p
    exact ⟨fun h => ⟨⟨h.1,h.2.1⟩,h.2.2⟩,fun h => ⟨h.1.1,h.1.2,h.2⟩⟩
  have hEset : {p : ℝ × ℝ | a ≤ p.1 ∧ p.1 ≤ uEpsVal ε ∧ 0 ≤ p.2 ∧
      p.2 ≤ CriticalCollapse.tildeVMap (b0P n a V₀) (b0c n) (uEpsVal ε) ε Ω r V₀} =
      Icc a b ×ˢ Icc 0 (T V₀) := by
    ext p
    exact ⟨fun h => ⟨⟨h.1,h.2.1⟩,h.2.2⟩,fun h => ⟨h.1.1,h.1.2,h.2⟩⟩
  change {p : ℝ × ℝ | a ≤ p.1 ∧ p.1 ≤ uEpsVal ε ∧ 0 ≤ p.2 ∧
      p.2 ≤ CriticalCollapse.tildeVMap (b0P n a V₀) (b0c n) (uEpsVal ε) ε
        (fun q => if q.2 < 0 then 2 * (n : ℝ) * |q.2| ^ (2 * (n : ℝ) - 1) *
          Ωp (q.1,-|q.2|^(2*(n : ℝ))) else ΩV q)
        (fun q => if q.2 < 0 then rp (q.1,-|q.2|^(2*(n : ℝ))) else rV q) V₀} =
      Icc a b ×ˢ Icc 0 (T V₀) at hEset
  rw [hS2set,hEset]
  refine ⟨d.lapse,d.radius,d.scalar,Ω₁,r₁,φ₁,
    outgoingChartLapse J (K ∘ V) d.lapse,
    outgoingChartField (K ∘ V) d.radius,outgoingChartField (K ∘ V) d.scalar,
    hab,?_,hD1Sol,hD1Centre,hD1Trace,hD1Slope,hS1Sol,hS1Trace,hPT,hPTpos,hPTSeam,hPTTerminal,?_,?_,?_⟩
  · change W ≤ T V₀
    linarith
  · intro p hp
    obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18⟩ :=
      hWeights p hp
    have up {x q : ℝ} (hq : 0 ≤ q) := widen (le_max_left CW KB) hq (x := x)
    have down {x q : ℝ} (hq : 0 ≤ q) := narrow hCW (le_max_left CW KB) hq (x := x)
    exact ⟨up (by positivity) h1,up (by positivity) h2,down (by positivity) h3,
      up (by positivity) h4,up (abs_nonneg _) h5,up (by positivity) h6,
      up (by positivity) h7,up (by positivity) h8,up (by positivity) h9,
      down (by positivity) h10,up (by positivity) h11,up (by positivity) h12,
      up (by positivity) h13,up (by positivity) h14,up (by positivity) h15,
      up (by positivity) h16,up (by positivity) h17,up (by positivity) h18⟩
  · intro p hp
    obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16⟩ :=
      hBondiRows p hp
    have up {x q : ℝ} (hq : 0 ≤ q) := widen (le_max_right CW KB) hq (x := x)
    have down {x q : ℝ} (hq : 0 ≤ q) := narrow hKB (le_max_right CW KB) hq (x := x)
    exact ⟨down (by positivity) h1,up (by positivity) h2,up (by positivity) h3,
      up (by positivity) h4,up (by positivity) h5,h6.trans (le_max_right _ _),
      up (by positivity) h7,up (by positivity) h8,up (by positivity) h9,
      up (by positivity) h10,up (by positivity) h11,up (by positivity) h12,
      up (by positivity) h13,up (by positivity) h14,up (by positivity) h15,up (by positivity) h16⟩
  · intro u hu
    have hh := hEdge u hu
    change |Gt36.bondiGammabar (Icc a b ×ˢ J) rT (u,0)-Gt36.bondiGammabar P r (u,0)| ≤ _ ∧
      |partialU (Icc a b ×ˢ J) φT (u,0)-(1-ε)*partialU P φ (u,0)| ≤ _ at hh
    change PT = Icc a b ×ˢ J at hPTgeom
    rw [← hPTgeom] at hh
    exact hh

/-- Restriction of the full zero-label estimates to the terminal time range. -/
theorem exteriorFrozen_attained_with_terminal_edge (n : ℕ) (hn : 4 ≤ n) (c : ℝ) (hc : 0 < c)
    (hcn : c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n)) (Λ : ℝ) (hΛ : Λ < 0) :
    ∀ (Cbg : ℝ), Cbg > 0 → ∃ (η₀ : ℝ), η₀ > 0 ∧ ∀ η ∈ Set.Ioo (0 : ℝ) η₀,
      ∃ (U VStar C : ℝ), U > 0 ∧ VStar > 0 ∧ C > 0 ∧ ∃ B > 0,
      ∀ uIn ∈ Set.Ico (-U) 0, ∀ V₀ ∈ Set.Ioc 0 VStar, ∀ Ω2 r φ Ω2V rV φV : ℝ × ℝ → ℝ,
      IsSection3to5Background n c Λ uIn V₀ Cbg Ω2 r φ Ω2V rV φV →
      ∃ VSharp ∈ Set.Ioc (0 : ℝ) V₀, ∃ ε₀ > 0,
      ∀ ε ∈ Set.Ioo (0 : ℝ) ε₀,
        let uEps := uEpsVal ε
        let cε := (1 - ε) * c
        let N : ℝ := n
        let nε : ℝ := 1 / (2 * (1 - cε ^ 2))
        let vEps := vCurve cε Λ uEps
        let VEps := coordV n vEps
        let D_bg := regionI c Λ uIn ∪ regionII c Λ uIn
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
        let S1 := CriticalCollapse.regionIIEpsS1Set c Λ uIn ε
        let D1 := RIε ∪ S1
        let coordVε : ℝ → ℝ := CriticalCollapse.coordVEpsMap c ε
        let S1V := (fun p : ℝ × ℝ => (p.1, coordVε p.2)) '' S1
        let tildeV : ℝ → ℝ := CriticalCollapse.tildeVMap P_full c uEps ε Ω2BgV rBgV
        let tildeVEps := tildeV VEps
        let tildeV₀ := tildeV V₀
        let S2V := {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 ≤ uEps ∧ VEps ≤ p.2 ∧ p.2 ≤ 0}
        let S2T := (fun p : ℝ × ℝ => (p.1, tildeV p.2)) '' S2V
        let RExtT := {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 ≤ uEps ∧ 0 ≤ p.2 ∧ p.2 ≤ tildeV₀}
        let PT := S2T ∪ RExtT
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
          (∀ u ∈ Icc uIn uEps, |u|^η ≤ ε →
            |Gt36.bondiGammabar PT rTε (u,0) - Gt36.bondiGammabar P_full rBgV (u,0)| ≤
              B*ε*|u|^(2-η) ∧
            |partialU PT φTε (u,0) - (1-ε)*partialU P_full φBgV (u,0)| ≤
              B*ε*|u|^(1-alphaC c-η)) := by 
  intro Cbg hCbg
  obtain ⟨m,hm,H⟩ := exteriorFrozen_attained_with_full_edge n hn c hc hcn Λ hΛ Cbg hCbg
  refine ⟨m,hm,?_⟩
  intro η hη
  obtain ⟨U,V,C,hU,hV,hC,B,hB,run⟩ := H η hη
  refine ⟨U,V,C,hU,hV,hC,B,hB,?_⟩
  intro a ha v hv O r f OV rV fV hBg
  obtain ⟨W,hW,e,he,solve⟩ := run a ha v hv O r f OV rV fV hBg
  refine ⟨W,hW,e,he,?_⟩
  intro ε hε
  obtain ⟨Op,rp,fp,O₁,r₁,f₁,Ot,rt,ft,time,width,paper,centre,top,slope,power,pair,
    full,pos,seam,terminal,weighted,bondi,edge⟩ := solve ε hε
  exact ⟨Op,rp,fp,O₁,r₁,f₁,Ot,rt,ft,time,width,paper,centre,top,slope,power,pair,
    full,pos,seam,terminal,weighted,bondi,fun u hu _ => edge u hu⟩

/-- The absolute exterior estimates and the prescribed traces of the corrected statement. -/
theorem exteriorFrozen_attained_traces (n : ℕ) (hn : 4 ≤ n) (c : ℝ) (hc : 0 < c)
    (hcn : c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n)) (Λ : ℝ) (hΛ : Λ < 0) :
    ∀ (Cbg : ℝ), Cbg > 0 → ∃ (η₀ : ℝ), η₀ > 0 ∧ ∀ η ∈ Set.Ioo (0 : ℝ) η₀,
      ∃ (U VStar C : ℝ), U > 0 ∧ VStar > 0 ∧ C > 0 ∧
      ∀ uIn ∈ Set.Ico (-U) 0, ∀ V₀ ∈ Set.Ioc 0 VStar, ∀ Ω2 r φ Ω2V rV φV : ℝ × ℝ → ℝ,
      IsSection3to5Background n c Λ uIn V₀ Cbg Ω2 r φ Ω2V rV φV →
      ∃ VSharp ∈ Set.Ioc (0 : ℝ) V₀, ∃ ε₀ > 0,
      ∀ ε ∈ Set.Ioo (0 : ℝ) ε₀,
        let uEps := uEpsVal ε
        let cε := (1 - ε) * c
        let N : ℝ := n
        let nε : ℝ := 1 / (2 * (1 - cε ^ 2))
        let vEps := vCurve cε Λ uEps
        let VEps := coordV n vEps
        let D_bg := regionI c Λ uIn ∪ regionII c Λ uIn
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
        let S1 := CriticalCollapse.regionIIEpsS1Set c Λ uIn ε
        let D1 := RIε ∪ S1
        let coordVε : ℝ → ℝ := CriticalCollapse.coordVEpsMap c ε
        let S1V := (fun p : ℝ × ℝ => (p.1, coordVε p.2)) '' S1
        let tildeV : ℝ → ℝ := CriticalCollapse.tildeVMap P_full c uEps ε Ω2BgV rBgV
        let tildeVEps := tildeV VEps
        let tildeV₀ := tildeV V₀
        let S2V := {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 ≤ uEps ∧ VEps ≤ p.2 ∧ p.2 ≤ 0}
        let S2T := (fun p : ℝ × ℝ => (p.1, tildeV p.2)) '' S2V
        let RExtT := {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 ≤ uEps ∧ 0 ≤ p.2 ∧ p.2 ≤ tildeV₀}
        let PT := S2T ∪ RExtT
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
            |bondiDr3 PT rTε (partialU PT φTε) p| ≤ C * |p.1| ^ (-4 : ℝ)) := by
  intro Cbg hCbg
  obtain ⟨η₀,hη₀,H⟩ := exteriorFrozen_attained_with_terminal_edge n hn c hc hcn Λ hΛ Cbg hCbg
  refine ⟨η₀,hη₀,?_⟩
  intro η hη
  obtain ⟨U,V,C,hU,hV,hC,_,_,run⟩ := H η hη
  refine ⟨U,V,C,hU,hV,hC,?_⟩
  intro a ha v hv O r f OV rV fV hBg
  obtain ⟨W,hW,e,he,solve⟩ := run a ha v hv O r f OV rV fV hBg
  refine ⟨W,hW,e,he,?_⟩
  intro ε hε
  obtain ⟨Op,rp,fp,O₁,r₁,f₁,Ot,rt,ft,time,width,paper,centre,top,slope,power,pair,
    full,pos,seam,terminal,weighted,bondi,_⟩ := solve ε hε
  exact ⟨Op,rp,fp,O₁,r₁,f₁,Ot,rt,ft,time,width,paper,centre,top,slope,power,pair,
    full,pos,seam,terminal,weighted,bondi⟩

end CriticalCollapse.Cond
