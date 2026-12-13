module

public import CriticalCollapse.Proofs.Skel.O2_M2
public import CriticalCollapse.Proofs.CondO2_M2.Main
public import CriticalCollapse.Proofs.CondO2_M2.SeedMatching
import CriticalCollapse.Proofs.GtMisc.Translation
import CriticalCollapse.Proofs.Riixi300.RiiXi
import CriticalCollapse.Proofs.Eps290.Approximate
import CriticalCollapse.Proofs.O2Chain.CharacteristicExchange

@[expose] public section
namespace CriticalCollapse.Cond
open Set MeasureTheory B0 B0x287 Elem Geom O2Chain NCData

/-- Combine the closed-strip increment with the physical matching slope of the
supplied prescribed-data solution, including at the terminal matching point. -/
theorem O2_M2_of_skel (h_O2_ID : Skel.O2_ID) (h_O2_MJ : Skel.O2_MJ) : Skel.O2_M2 := by
  intro n hn Λ hΛ B hB c α κ
  obtain ⟨Um, hUm, Em, hEm, K, hK, hm⟩ := O2M2.prescribed_matching_logSlope hn hΛ
  obtain ⟨η₀, hη₀, hcap, ha⟩ := o2M2_closedStrip_bounds h_O2_ID h_O2_MJ n hn Λ hΛ B hB
  refine ⟨η₀, hη₀, hcap, ?_⟩
  intro η hη θ CJ hCJ
  obtain ⟨A, hA, hcuts⟩ := ha η hη CJ hCJ
  refine ⟨A + K, add_pos hA hK, ?_⟩
  intro M3 M4 hM3 hM4
  obtain ⟨Ua, hUa, Ea, hEa, hrow⟩ := hcuts M3 M4 hM3 hM4
  let U := min Um (min Ua 1)
  let E := min Em (min Ea (1/2 : ℝ))
  refine ⟨U, lt_min hUm (lt_min hUa one_pos), E, lt_min hEm (lt_min hEa (by norm_num)), ?_⟩
  intro uIn hu V0 hV Ωb rb φb hbg hctr ε he d S D Ω r φ I De Ωe re φe hS hI hsol hce hcone
    T hT hcurve γ γe dv dve ellU X Y vc uc J Je g ge q qe Q Qe F Fe
    hboot htrace hJ hF k ke L w we x xe _hchart _hrep rho p hp δ V
  have cutU {Z : ℝ} (h : U ≤ Z) : uIn ∈ Ico (-Z) 0 := ⟨(neg_le_neg h).trans hu.1, hu.2⟩
  have cutE {Z : ℝ} (h : E ≤ Z) : ε ∈ Ioo 0 (min Z (eps1 uIn)) :=
    ⟨he.1, he.2.trans_le (min_le_min_right _ h)⟩
  have hpartial := hrow uIn (cutU ((min_le_right Um _).trans (min_le_left Ua _)))
    V0 hV Ωb rb φb hbg hctr ε (cutE ((min_le_right Em _).trans (min_le_left Ea _)))
    De Ωe re φe hS (GtMisc.gt19_solution_two hsol) T hT hcurve hboot htrace hJ hF p hp
  obtain ⟨hratio, hρ, hcancel, hinc, _, _, hloss, habs, hop⟩ := hpartial
  have hmatch := hm uIn (cutU (min_le_left _ _)) V0 hV Ωb rb φb hbg hctr ε
    (cutE (min_le_left _ _)) De Ωe re φe hI hsol hce hcone
  let b := uc p.2
  have hs := hT.1 hp
  have ht := uEps_neg he.1
  have hehalf : ε < 1/2 := he.2.trans_le ((min_le_left _ _).trans
    ((min_le_right Em _).trans (min_le_right Ea _)))
  have hd : d ≠ 0 := mul_ne_zero (by linarith only [hehalf] : 1 - ε ≠ 0) (b0Par_c_pos n hn).ne'
  have hdsq := sq_pos_of_ne_zero hd
  have hvc : NCData.vCurveEps c Λ ε = vCurve d Λ := Eps290.vCurveEps_eq_vCurve c Λ ε
  have hup : p.1 < 0 := hs.1.2.1.trans_lt ht
  have hvtop : p.2 ≤ vCurve d Λ (uEps ε) := by
    simpa only [Rrx294.epsilonSeam, hvc] using hs.2
  have hv : p.2 < 0 := hvtop.trans_lt (hvc ▸ vCurveEps_neg c Λ ε _ hΛ hd ht)
  have hbvc : vCurve d Λ b = p.2 := Riid288.vCurve_uCurve hdsq hΛ hv
  have hbneg : b < 0 := Riixi300.xi_uCurve_neg_of_neg hd hΛ hv
  have hb₁ : p.1 ≤ b := (o2Mj_curveOrder hdsq hΛ hup hv).mp (hvc ▸ hs.1.2.2.1)
  have hb₂ : b ≤ uEps ε := (o2Mj_curveMonotone hdsq hΛ).le_iff_le hbneg.le ht.le |>.mp
    (by rw [hbvc]; exact hvtop)
  obtain ⟨_, _, _, _, _, _, hstrong⟩ := hmatch b ⟨hs.1.1.trans hb₁, hb₂⟩
  rw [hvc, hbvc] at hstrong
  have hu1 : |p.1| ≤ 1 := by
    have h := (cutU ((min_le_right Um _).trans (min_le_right Ua 1))).1.trans hs.1.1
    rw [abs_of_neg hup]
    linarith only [h]
  have hℓ : 1 ≤ ellU p.1 := by
    have := Real.log_nonneg ((one_le_div (abs_pos.mpr hup.ne)).mpr hu1)
    dsimp only [ellU]
    linarith
  let δC := Real.log (partialV De re (b, p.2)) - Real.log (partialV D r (b, p.2))
  have hε : 0 ≤ ε := he.1.le
  have hscale : A ≤ A + K := le_add_of_nonneg_right hK.le
  refine ⟨hratio, hρ.trans ?_, hcancel, ?_, ?_, habs.trans ?_, hop.trans ?_⟩
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hscale hε) (zero_le_one.trans hℓ)
  · calc
      |δ| ≤ |δ - δC| + |δC| := by simpa using abs_sub_le δ δC 0
      _ ≤ A * ε * ellU p.1 + K * ε := add_le_add hinc hstrong
      _ ≤ A * ε * ellU p.1 + K * ε * ellU p.1 := add_le_add le_rfl
        (le_mul_of_one_le_right (mul_nonneg hK.le hε) hℓ)
      _ = _ := by ring
  · have rescale (a k e l q y : ℝ) (ha : 0 < a) (hk : 0 ≤ k)
        (base : a * e * l ≤ a * q * e * y) :
        (a + k) * e * l ≤ (a + k) * q * e * y := by
      have h := mul_le_mul_of_nonneg_left base (show 0 ≤ (a+k)/a by positivity)
      convert h using 1 <;> field_simp
    exact rescale A K ε (ellU p.1) θ⁻¹ (|p.1| ^ (-θ)) hA hK.le hloss
  · gcongr
  · gcongr

end CriticalCollapse.Cond
