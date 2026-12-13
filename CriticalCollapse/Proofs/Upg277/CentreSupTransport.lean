module

public import CriticalCollapse.Proofs.Upg277.GaugeSupBounds
public import CriticalCollapse.Proofs.Upg277.LapseSupBound
public import CriticalCollapse.Proofs.Upg277.TriangleGaugeMaps
public import CriticalCollapse.Proofs.Upg277.CentreChartUniform
public import CriticalCollapse.Proofs.Upg277.MainHighBounds
public import CriticalCollapse.Proofs.Upg277.LogGaugeSupBounds

@[expose] public section
namespace CriticalCollapse.Upg277
open Set CentreExt DoubleNull Loc4 Loc4b YClass ZClass GtCore148 Core239 Rho260
open GtCt14 Rho254 ReadyD179 C3xCont212 Cxt273 Loc4Tame157 Finset
open _root_.CriticalCollapse.Inv
open scoped ENNReal

/-- Graph node C3-UPG(iv), actual MAIN model-gauge tensor inputs
(603–608,619–622): all lower model tensors have
one low cap, and all three top tensor suprema have a uniform affine
cap. Both logarithmic inverse-slope terms are included. These are
proved inputs for the subsequent scheduled original-gauge transport. -/
theorem c3Upg_centreSupTransport_affine (Λ α M : ℝ) (hΛ : Λ < 0)
    (hα : 1/2 < α ∧ α < 1) (hM : 0 ≤ M) :
    ∃ B C : ℝ, 1 ≤ B ∧ 0 ≤ C ∧ ∀ (ρ P : ℝ) (d F : ℝ → ℝ) (X : Triple),
      0 < ρ → MemY3 α ρ d → yNorm α ρ d ≤ M →
      F ∈ traceBall (α-1/2) (rhoC3Delta Λ α M ρ) (Inv216.ballRadius α (cE*M)) (d 0) →
      ContDiffOn ℝ 3 F (Icc 0 (rhoC3Delta Λ α M ρ)) →
      BddAbove (holderSet (α-1/2) (rhoC3Delta Λ α M ρ)
        (iteratedDerivWithin 3 F (Icc 0 (rhoC3Delta Λ α M ρ)))) →
      X ∈ classUJ Λ F 0 (rhoC3Delta Λ α M ρ) →
      ContDiffOn ℝ 4 X.1 (deltaJ 0 (rhoC3Delta Λ α M ρ)) →
      ContDiffOn ℝ 3 X.2.1 (deltaJ 0 (rhoC3Delta Λ α M ρ)) →
      ContDiffOn ℝ 3 X.2.2 (deltaJ 0 (rhoC3Delta Λ α M ρ)) →
      zThree α (deltaJ 0 (rhoC3Delta Λ α M ρ)) X < ⊤ →
      topTripleNorm 3 (deltaJ 0 (rhoC3Delta Λ α M ρ)) X+
        (zThree α (deltaJ 0 (rhoC3Delta Λ α M ρ)) X).toReal ≤ P →
      let δ := rhoC3Delta Λ α M ρ
      let H := fun v => 2*X.1 (v/2,v/2)
      let g := Function.invFunOn H (Icc 0 δ)
      let I := Icc 0 (H δ)
      let S := rhoTDomain (centreTriangle 0 (H δ))
      let rm := X.1 ∘ diagonalGaugeRhoT g
      let fm := X.2.2 ∘ diagonalGaugeRhoT g
      let wm := fun q => (X.2.1 ∘ diagonalGaugeRhoT g) q+
        (Real.log (derivWithin g I (q.2-q.1))+Real.log (derivWithin g I (q.2+q.1)))
      ContDiffOn ℝ 4 rm S ∧ ContDiffOn ℝ 3 wm S ∧ ContDiffOn ℝ 3 fm S ∧
      (∀ j, 1 ≤ j → j ≤ 3 → ∀ z ∈ S, ‖iteratedFDerivWithin ℝ j rm S z‖ ≤ B) ∧
      (∀ j, 1 ≤ j → j ≤ 2 → ∀ z ∈ S, ‖iteratedFDerivWithin ℝ j wm S z‖ ≤ B) ∧
      (∀ j, 1 ≤ j → j ≤ 2 → ∀ z ∈ S, ‖iteratedFDerivWithin ℝ j fm S z‖ ≤ B) ∧
      (∀ z ∈ S, ‖iteratedFDerivWithin ℝ 4 rm S z‖ ≤ C*(1+P)) ∧
      (∀ z ∈ S, ‖iteratedFDerivWithin ℝ 3 wm S z‖ ≤ C*(1+P)) ∧
      (∀ z ∈ S, ‖iteratedFDerivWithin ℝ 3 fm S z‖ ≤ C*(1+P)) := by
  obtain ⟨Bc,U,E,J,hBc,hU,hE,hJ,hchart⟩ := c3Upg_centreChart_uniform Λ α M hΛ hα
  let K := max Bc (8*bigL2 Λ (Inv216.ballRadius α (cE*M)))
  let c := (15/17:ℝ)
  let L := Bc*c⁻¹+Bc^2*c⁻¹^2
  let Q := U*c⁻¹+3*Bc^2*c⁻¹^2+2*Bc^3*c⁻¹^3
  let C0 := ∑ i ∈ range 4, (Fintype.card (OrderedFinpartition i):ℝ)*(8*K)^(i+1)
  let B := C0+8*L+1
  let Cr := (Fintype.card (OrderedFinpartition 4):ℝ)*(8*K)^4*(8*K+16+16*U)
  let Cf := (Fintype.card (OrderedFinpartition 3):ℝ)*(8*K)^3*(8*K+16+16*U)
  let C := Cr+Cf+16*Q
  have hK : 1 ≤ K := hBc.trans (le_max_left _ _)
  have hK0 := zero_le_one.trans hK
  have hBc0 := zero_le_one.trans hBc
  have hc : 0 < c := by norm_num [c]
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  have hC0 : 0 ≤ C0 := by dsimp [C0]; positivity
  have hB : 1 ≤ B := by dsimp [B]; linarith only [hC0,hL]
  have hCr : 0 ≤ Cr := by dsimp [Cr]; positivity
  have hCf : 0 ≤ Cf := by dsimp [Cf]; positivity
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨B,C,hB,hC,?_⟩
  intro ρ P d F X hρ hd hNorm hF hF3 hFH hX hr hw hp hz hP
  dsimp only
  let δ := rhoC3Delta Λ α M ρ
  let H := fun v => 2*X.1 (v/2,v/2)
  let g := Function.invFunOn H (Icc 0 δ)
  let I := Icc 0 (H δ)
  let S := rhoTDomain (centreTriangle 0 (H δ))
  let T := deltaJ 0 δ
  let ψ := diagonalGaugeRhoT g
  let Z := fun x => Real.log (derivWithin g I x)
  let wm := fun q => (X.2.1 ∘ ψ) q+(Z (q.2-q.1)+Z (q.2+q.1))
  have hδ : 0 < δ := (rhoC3_constants_pos (Λ := Λ) hα hM hρ).2.2.1
  have hi := c3Upg_centreMain_high_inputs hδ hr hw hp hz hP
  have hP0 := hi.1
  have hRZ : zTop 4 α T X.1 < ⊤ := (le_self_add.trans le_self_add).trans_lt hz
  obtain ⟨hg,hg0,hHd,_,hslope,hgl,hgt,_,hlog,_⟩ :=
    hchart ρ P d F X hρ hd hNorm hF hX hr hRZ hi.2.2.2.2.2.2.2
  have hlow := c3Upg_centreMain_low_tensors hΛ hα hM hρ hF hF3 hFH hX
  have hS : UniqueDiffOn ℝ S := uniqueDiffOn_rhoTDomain (uniqueDiffOn_centreTriangle hHd)
  have hT : UniqueDiffOn ℝ T := uniqueDiffOn_deltaJ 0 hδ
  have hI : UniqueDiffOn ℝ I := uniqueDiffOn_Icc hHd
  have hcoord : ∀ q ∈ S, q.2-q.1 ∈ I ∧ q.2+q.1 ∈ I := by
    intro q hq
    change 0 ≤ q.2-q.1 ∧ q.2-q.1 ≤ q.2+q.1 ∧ q.2+q.1 ≤ H δ at hq
    exact ⟨⟨hq.1,hq.2.1.trans hq.2.2⟩,⟨hq.1.trans hq.2.1,hq.2.2⟩⟩
  have hend : g (H δ)=δ := hg.rightInvOn (show δ ∈ Icc 0 δ from ⟨hδ.le,le_rfl⟩)
  have hm : MapsTo ψ S T := c3Upg_diagonal_triangle_mapsTo hg Subset.rfl hg0 hend.le le_rfl
  have hψ : ContDiffOn ℝ 4 ψ S := by
    have hp : ContDiffOn ℝ 4 (fun q : ℝ × ℝ => g (q.2+q.1)) S := hg.contDiffOn.comp (by fun_prop) (fun q hq => (hcoord q hq).2)
    have hn : ContDiffOn ℝ 4 (fun q : ℝ × ℝ => g (q.2-q.1)) S := hg.contDiffOn.comp (by fun_prop) (fun q hq => (hcoord q hq).1)
    exact ((hp.sub hn).div_const 2).prodMk ((hp.add hn).div_const 2)
  have hglK : ∀ j, 1 ≤ j → j ≤ 3 → ∀ z ∈ I, |iteratedDerivWithin j g I z| ≤ K :=
    fun j hj hj3 z hz => (hgl j hj hj3 z hz).trans (le_max_left _ _)
  have hrl : ∀ j, 1 ≤ j → j ≤ 3 → ∀ z ∈ T, ‖iteratedFDerivWithin ℝ j X.1 T z‖ ≤ K :=
    fun j hj hj3 z hz => (hlow.1 j hj hj3 z hz).trans (le_max_right _ _)
  have hwl : ∀ j, 1 ≤ j → j ≤ 2 → ∀ z ∈ T, ‖iteratedFDerivWithin ℝ j X.2.1 T z‖ ≤ K :=
    fun j hj hj2 z hz => (hlow.2.1 j hj hj2 z hz).trans (le_max_right _ _)
  have hfl : ∀ j, 1 ≤ j → j ≤ 2 → ∀ z ∈ T, ‖iteratedFDerivWithin ℝ j X.2.2 T z‖ ≤ K :=
    fun j hj hj2 z hz => (hlow.2.2 j hj hj2 z hz).trans (le_max_right _ _)
  have hrlow := c3Upg_fieldGauge_low_tensors (by norm_num : 3 ≤ 3) hS hT hI hK
    (hg.contDiffOn.of_le (by norm_num)) (hr.of_le (by norm_num)) hcoord hm hrl hglK
  have hwlow := c3Upg_fieldGauge_low_tensors (by norm_num : 2 ≤ 3) hS hT hI hK
    (hg.contDiffOn.of_le (by norm_num)) (hw.of_le (by norm_num)) hcoord hm hwl (fun j hj hj2 => hglK j hj (by omega))
  have hflow := c3Upg_fieldGauge_low_tensors (by norm_num : 2 ≤ 3) hS hT hI hK
    (hg.contDiffOn.of_le (by norm_num)) (hp.of_le (by norm_num)) hcoord hm hfl (fun j hj hj2 => hglK j hj (by omega))
  have hlogcaps := c3Upg_logGauge_sup_bounds hHd hc hBc0 (show 0 ≤ U*(1+P) by positivity) hg.contDiffOn
    (fun x hx => ⟨(hslope x hx).1,hgl 2 (by norm_num) (by norm_num) x hx,hgl 3 (by norm_num) le_rfl x hx,hgt x hx⟩)
  have hZlow : ∀ j, 1 ≤ j → j ≤ 2 → ∀ x ∈ I, |iteratedDerivWithin j Z I x| ≤ L := by
    intro j hj hj2 x hx
    rcases (by omega : j=1 ∨ j=2) with rfl | rfl
    · exact (hlogcaps.1 x hx).trans (le_add_of_nonneg_right (show 0 ≤ Bc^2*c⁻¹^2 by positivity))
    · exact hlogcaps.2.1 x hx
  have hZtop : ∀ x ∈ I, |iteratedDerivWithin 3 Z I x| ≤ Q*(1+P) := by
    intro x hx
    apply (hlogcaps.2.2 x hx).trans
    have hrest : 0 ≤ 3*Bc^2*c⁻¹^2+2*Bc^3*c⁻¹^3 := by positivity
    apply sub_nonneg.mp
    convert mul_nonneg hrest hi.1 using 1
    dsimp [Q]
    ring
  have hrc := hr.comp hψ hm
  have hfc := hp.comp (hψ.of_le (by norm_num)) hm
  have hwc := hw.comp (hψ.of_le (by norm_num)) hm
  have hwm : ContDiffOn ℝ 3 wm S := hwc.add
    ((hlog.comp (by fun_prop) (fun q hq => (hcoord q hq).1)).add
      (hlog.comp (by fun_prop) (fun q hq => (hcoord q hq).2)))
  have hrtop := c3Upg_fieldGauge_top_tensor (by norm_num : 3 ≤ 4 ∧ 4 ≤ 4) hS hT hI hK hU hi.1 hg.contDiffOn hr hcoord hm
    (fun j hj hj4 => hrl j hj (by omega)) hglK hi.2.1 hgt
  have hwtop := c3Upg_fieldGauge_top_tensor (by norm_num : 3 ≤ 3 ∧ 3 ≤ 4) hS hT hI hK hU hi.1 hg.contDiffOn hw hcoord hm
    (fun j hj hj3 => hwl j hj (by omega)) hglK
    (fun z hz => (hi.2.2.1 z hz).trans (by linarith only [hi.1])) hgt
  have hftop := c3Upg_fieldGauge_top_tensor (by norm_num : 3 ≤ 3 ∧ 3 ≤ 4) hS hT hI hK hU hi.1 hg.contDiffOn hp hcoord hm
    (fun j hj hj3 => hfl j hj (by omega)) hglK
    (fun z hz => (hi.2.2.2.1 z hz).trans (by linarith only [hi.1])) hgt
  refine ⟨hrc,hwm,hfc,?_,?_,?_,?_,?_,?_⟩
  · intro j hj hj3 z hz
    exact (hrlow j hj hj3 z hz).trans (by dsimp [B]; linarith only [hL])
  · intro j hj hj2 z hz
    have hh := c3Upg_lapseGauge_tensor_norm_le hS hI hL
      (hwc.of_le (by exact_mod_cast hj2.trans (by norm_num : 2 ≤ 3)))
      (hlog.of_le (by exact_mod_cast hj2.trans (by norm_num : 2 ≤ 3))) hcoord
      (hwlow j hj hj2) (hZlow j hj hj2) z hz
    have hpow : (2:ℝ)^(j+1) ≤ 8 := by
      calc (2:ℝ)^(j+1) ≤ 2^3 := pow_le_pow_right₀ (by norm_num) (by omega)
           _ = 8 := by norm_num
    apply hh.trans
    calc _ ≤ C0+8*L := add_le_add le_rfl (mul_le_mul_of_nonneg_right hpow hL)
         _ ≤ B := by dsimp [B]; linarith
  · intro j hj hj2 z hz
    exact (hflow j hj hj2 z hz).trans (by dsimp [B]; linarith only [hL])
  · intro z hz
    exact (hrtop z hz).trans (mul_le_mul_of_nonneg_right (by dsimp [C]; linarith only [hCf,hQ]) (by positivity))
  · intro z hz
    have hh := c3Upg_lapseGauge_tensor_norm_le hS hI (show 0 ≤ Q*(1+P) by positivity)
      hwc hlog hcoord hwtop hZtop z hz
    apply hh.trans
    have hc : Cf+16*Q ≤ C := by dsimp [C]; linarith only [hCr]
    calc _ = (Cf+16*Q)*(1+P) := by norm_num; ring
         _ ≤ C*(1+P) := mul_le_mul_of_nonneg_right hc (by positivity)
  · intro z hz
    exact (hftop z hz).trans (mul_le_mul_of_nonneg_right (by dsimp [C]; linarith only [hCr,hQ]) (by positivity))

end CriticalCollapse.Upg277
