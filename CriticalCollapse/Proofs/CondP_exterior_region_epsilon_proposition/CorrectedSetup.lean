module

public import CriticalCollapse.Proofs.CondP_exterior_region_epsilon_proposition.BackgroundLift
public import CriticalCollapse.Proofs.CondP_exterior_region_epsilon_proposition.ChartTransfer

@[expose] public section

namespace CriticalCollapse.Cond

open Set B0 B0x287 Elem DoubleNull

/-- The corrected background data supply the physical terminal cone, the
predecessor chart, a positive seam Jacobian, and a common exterior width
chosen before epsilon. -/
theorem exteriorCorrectedSetup (n : ℕ) (hn : 4 ≤ n) (c : ℝ) (hc : 0 < c)
    (hcn : c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n)) {Λ : ℝ} (hΛ : Λ < 0)
    {Cbg : ℝ} (hCbg : 0 < Cbg) :
    ∃ U > 0, ∀ a ∈ Ico (-U) 0, ∀ V₀ > 0,
    ∀ Ω r φ ΩV rV φV : ℝ × ℝ → ℝ,
      IsSection3to5Background n c Λ a V₀ Cbg Ω r φ ΩV rV φV →
      let Dbg := CriticalCollapse.regionI c Λ a ∪ CriticalCollapse.regionII c Λ a
      let Pbg := regionIIV n c Λ a ∪ regionExt a V₀
      let Pfull := (fun p : ℝ × ℝ => (p.1, coordV n p.2)) '' Dbg ∪ regionExt a V₀
      let Ωfull := fun p : ℝ × ℝ =>
        if p.2 < 0 then 2 * (n : ℝ) * |p.2| ^ (2 * (n : ℝ) - 1) *
          Ω (p.1, -|p.2| ^ (2 * (n : ℝ))) else ΩV p
      let rfull := fun p : ℝ × ℝ => if p.2 < 0 then r (p.1, -|p.2| ^ (2 * (n : ℝ))) else rV p
      let φfull := fun p : ℝ × ℝ => if p.2 < 0 then φ (p.1, -|p.2| ^ (2 * (n : ℝ))) else φV p
      Pfull = b0P n a V₀ ∧ IsDoubleNullSolution 3 Λ Pfull Ωfull rfull φfull ∧
      EqOn Ωfull ΩV Pbg ∧ EqOn rfull rV Pbg ∧ EqOn φfull φV Pbg ∧
      HasCenterData (b0D a) (phiCenterLog c)
        (paperLapse n Ωfull) (rfull ∘ toUV n) (φfull ∘ toUV n) ∧
      (∀ p ∈ Pfull, 0 < partialV Pfull rfull p) ∧
      ∃ VSharp ∈ Ioo 0 V₀, ∃ ε₀ > 0, ∀ ε ∈ Ioo (0 : ℝ) ε₀,
        let b := uEpsVal ε
        let S := coordV n (vCurve ((1 - ε) * c) Λ b)
        let T := tildeVMap Pfull c b ε Ωfull rfull
        let old := Icc S V₀
        let γ := fun v => Ωfull (b,v) / derivWithin (fun z => rfull (b,z)) old v
        a < b ∧ 0 < deriv T S ∧
        EqOn T (Rrx294.tildeV ε (c ^ 2) |b| γ) old ∧ 2 * VSharp ≤ T V₀ := by
  have hcCanon : c = b0c n := by
    have hsq := hcn.trans (b0c_sq_eq n hn).symm
    have hsum := add_pos hc (b0Par_c_pos n hn)
    have hz : (c - b0c n) * (c + b0c n) = 0 := by nlinarith only [hsq]
    exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right hsum.ne')
  subst c
  let c := b0c n
  let κ := kappaLN n c Λ
  have hκ : 0 < κ := by
    unfold κ kappaLN
    have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hΛ' := abs_pos.mpr hΛ.ne
    positivity
  have hcn' : c ^ 2 ≤ 1 := by rw [b0c_sq_eq n hn]; exact (div_le_one (by positivity)).mpr (by linarith)
  let A := max 1 (max Cbg (4 / κ))
  have hA : 1 ≤ A := le_max_left _ _
  have hCA : Cbg ≤ A := (le_max_left _ _).trans (le_max_right _ _)
  have h4A : 4 / κ ≤ A := (le_max_right _ _).trans (le_max_right _ _)
  have hA0 : 0 < A := zero_lt_one.trans_le hA
  let δ := 2 - alphaC c
  have hδ : 0 < δ := (b0Par_two_sub_alpha n hn).2.1
  obtain ⟨UD, hUD, hDomain⟩ := RiiOwnerA.riiBc_domain n hn Λ hΛ
  obtain ⟨US, hUS, hSeam⟩ := exteriorCorrectedSeam_in_fullCone n hn hc hΛ
  obtain ⟨UP, hUP, hPower⟩ := P66ExtA.finite_power_threshold
    (fun _ : Unit => Cbg) (fun _ => δ) (fun _ => (1 / 2 : ℝ)) (fun _ => hδ) (by norm_num)
  refine ⟨min UD (min US UP), lt_min hUD (lt_min hUS hUP.1), ?_⟩
  intro a ha V₀ hV₀ Ω r φ ΩV rV φV hBg Dbg Pbg Pfull Ωfull rfull φfull
  have haD : a ∈ Ico (-UD) 0 := ⟨(neg_le_neg (min_le_left _ _)).trans ha.1, ha.2⟩
  have haS : a ∈ Ico (-US) 0 :=
    ⟨(neg_le_neg ((min_le_right _ _).trans (min_le_left _ _))).trans ha.1, ha.2⟩
  have haP : |a| ≤ UP := by
    rw [abs_of_neg ha.2]
    exact (neg_le.mp ha.1).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hD : Dbg = b0D a := hDomain c (b0c_sq_eq n hn) a haD
  obtain ⟨hFull, hs, eΩ, er, eφ, hCentre, hSlope⟩ :=
    exteriorBackground_fullLift hn hΛ ha.2 hV₀ hBg hD
  change Pfull = b0P n a V₀ at hFull
  change EqOn Ωfull ΩV Pbg at eΩ
  change ∀ p ∈ Pfull, 0 < partialV Pfull rfull p at hSlope
  refine ⟨hFull, hs, eΩ, er, eφ, hCentre, hSlope, ?_⟩
  have hs' : IsDoubleNullSolution 3 Λ (b0P n a V₀) Ωfull rfull φfull := hFull ▸ hs
  have hSub : Pbg ⊆ Pfull :=
    union_subset_union (image_mono (show CriticalCollapse.regionII c Λ a ⊆ Dbg from subset_union_right))
      Subset.rfl
  have hBgSol : IsDoubleNullSolution 3 Λ Pbg ΩV rV φV := hBg.2.2.2.1
  have hSize (p : ℝ × ℝ) (hp : p ∈ regionExt a V₀) :
      A⁻¹ * |p.1| ^ (c ^ 2) ≤ Ωfull p ∧ Ωfull p ≤ A * |p.1| ^ (c ^ 2) ∧
      A⁻¹ * |p.1| ^ (c ^ 2 + 2) ≤ partialV Pfull rfull p ∧
      partialV Pfull rfull p ≤ A * |p.1| ^ (c ^ 2 + 2) := by
    have hpBg : p ∈ Pbg := Or.inr hp
    have eD : partialV Pfull rfull p = partialV Pbg rV p := by
      rw [← Model2.partialV_subset hSub hBgSol.2.1 hpBg
        (hs.2.2.2.1.differentiableOn (by norm_num) _ (hSub hpBg)), partialV_congr er hpBg]
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hAsymp, _, hrHi, _, _, _, _, _, _, _, _, hΩlo, hΩhi, _⟩ :=
      hBg.2.2.2.2.2.2.2 p hp
    have hSmall : Cbg * |p.1| ^ δ ≤ 1 / 2 := by
      apply hPower _ _ Unit.unit
      refine ⟨abs_nonneg _, ?_⟩
      exact (by rw [abs_of_neg hp.2.1, abs_of_neg ha.2]; exact neg_le_neg hp.1 : |p.1| ≤ |a|).trans haP
    let X := |p.1| ^ (c ^ 2 + 2)
    have hX : 0 < X := Real.rpow_pos_of_pos (abs_pos.mpr hp.2.1.ne) _
    have hKX : 0 < κ / 2 * X := mul_pos (half_pos hκ) hX
    change |partialV Pbg rV p - κ / 2 * X| ≤ Cbg * (|κ / 2 * X| * |p.1| ^ δ) at hAsymp
    rw [abs_of_pos hKX, mul_left_comm] at hAsymp
    have hBound := (abs_le.mp hAsymp).1
    have hh := mul_le_mul_of_nonneg_left hSmall hKX.le
    have hrLo : κ / 4 * X ≤ partialV Pbg rV p := by nlinarith only [hBound, hh]
    have hAK : A⁻¹ ≤ κ / 4 := by
      have hu := inv_anti₀ (div_pos (by norm_num) hκ) h4A
      simpa only [inv_div] using hu
    rw [eΩ hpBg, eD]
    exact ⟨(mul_le_mul_of_nonneg_right (inv_anti₀ hCbg hCA) (by positivity)).trans hΩlo,
      hΩhi.trans (mul_le_mul_of_nonneg_right hCA (by positivity)),
      (mul_le_mul_of_nonneg_right hAK hX.le).trans hrLo,
      (le_abs_self _).trans (hrHi.trans (mul_le_mul_of_nonneg_right hCA hX.le))⟩
  obtain ⟨ε₀, hε₀, hCut⟩ := hSeam a haS
  let VSharp := (128 * A ^ 2)⁻¹ * V₀ / 2
  have hSharp : VSharp ∈ Ioo 0 V₀ := by
    have hAu : 1 ≤ A ^ 2 := one_le_pow₀ hA
    have hk : (128 * A ^ 2)⁻¹ ≤ 1 := by
      rw [inv_eq_one_div, div_le_one (by positivity)]
      linarith
    exact ⟨by dsimp [VSharp]; positivity, by
      dsimp [VSharp]
      have h := mul_le_mul_of_nonneg_right hk hV₀.le
      linarith⟩
  refine ⟨VSharp, hSharp, ε₀, hε₀, ?_⟩
  intro ε hε b S T old γ
  obtain ⟨hb, hS, hε1⟩ := hCut ε hε
  have hb' : b ∈ Ico a 0 := ⟨hb.1.le, hb.2⟩
  have hm : (b, S) ∈ b0P n a V₀ := ⟨hb'.1, hb'.2, hS.1.le, hS.2.le.trans hV₀.le⟩
  obtain ⟨d, hd, hDeriv⟩ := exteriorTildeVMap_hasDerivAt (c := c) (ε := ε) (S := S) hb' hV₀
    ⟨hS.1, hS.2.trans hV₀⟩ (mul_pos hε.1 (by linarith)) hs' (hFull ▸ hSlope _ (hFull.symm ▸ hm))
  have hChart : EqOn T (Rrx294.tildeV ε (c ^ 2) |b| γ) old := by
    dsimp only [T]
    rw [hFull]
    exact exteriorTildeVMap_eq_predecessor hb' hS.2.le hV₀ hS.1.le hs'
  have hRows : ∀ v ∈ Icc 0 V₀,
      A⁻¹ * |b| ^ (c ^ 2) ≤ Ωfull (b,v) ∧ Ωfull (b,v) ≤ A * |b| ^ (c ^ 2) ∧
      A⁻¹ * |b| ^ (c ^ 2 + 2) ≤ partialV (b0P n a V₀) rfull (b,v) ∧
      partialV (b0P n a V₀) rfull (b,v) ≤ A * |b| ^ (c ^ 2 + 2) := by
    intro v hv
    rw [← hFull]
    exact hSize (b,v) ⟨hb'.1, hb'.2, hv.1, hv.2⟩
  have hw := (exteriorTildeVMap_uniformWidth hV₀ hcn' ⟨hε.1, hε1⟩ hA hs' hb' hRows).2
  refine ⟨hb.1, ?_, hChart, ?_⟩
  · dsimp only [T]
    rw [hFull, hDeriv.deriv]
    exact hd
  · dsimp only [T]
    rw [hFull]
    exact hw

/-- The strict retained-radius input of the three rectangle interfaces forces
their source cone to start strictly before their comparison cone. -/
theorem exteriorPredecessor_requires_earlier_cone {a₀ a VFlat rIn : ℝ}
    {r : ℝ × ℝ → ℝ} (ha : a₀ ≤ a) (hIn : rIn ∈ Ioo (0 : ℝ) (r (a₀, VFlat)))
    (hTrace : r (a, VFlat) = rIn) : a₀ < a := by
  refine lt_of_le_of_ne ha ?_
  intro e
  subst a
  exact hIn.2.ne hTrace.symm

end CriticalCollapse.Cond
