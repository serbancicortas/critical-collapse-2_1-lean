module

public import CriticalCollapse.Proofs.Prio10.WholeBackground
public import CriticalCollapse.Proofs.MiscBGB.CommonRegionIBounds
public import CriticalCollapse.Proofs.MiscBGB.CommonRegionIIBounds
public import CriticalCollapse.Proofs.MiscBGB.SecondStripSeamWidth
public import CriticalCollapse.Proofs.BdFam.Gammabar
public import CriticalCollapse.Proofs.BdFam.NphiCalculus

@[expose] public section
namespace CriticalCollapse.Prio10
open Set B0 Elem Gt36 BdFam Rrx294 MiscBGB Ri211

/-- BD-NPHI and BD-GBAR, source background slopes (P65-BONDI-DIFFS
L.158–184). The selected background supplies the lapse and scalar slope
on the entire closed strip, including Region I. The source width absorbs
the high outgoing power in the background wave estimate into the displayed
two-term majorant. -/
theorem bd_whole_background_slopes (n : ℕ) (hn : 4 ≤ n) (Lambda : ℝ)
    (hLambda : Lambda < 0) :
    ∃ U > 0, U ≤ 1 ∧ ∃ e > 0, e ≤ 1/16 ∧ ∃ C > 0,
    ∀ uIn ∈ Ico (-U) 0,
      ∃ O r phi : ℝ × ℝ → ℝ,
      let D := b0P n uIn 0
      IsDoubleNullSolution 3 Lambda D O r phi ∧
      EqOn O (bgCommonLapse hn hLambda uIn) (toUV n '' b0D uIn) ∧
      EqOn r (bgCommonRadius hn hLambda uIn) (toUV n '' b0D uIn) ∧
      EqOn phi (bgCommonScalar hn hLambda uIn) (toUV n '' b0D uIn) ∧
      (∀ p ∈ D, 0 < partialV D r p) ∧
      ∀ eps : ℝ, 0 < eps → eps ≤ e → eps < eps1 uIn →
      ∀ u ∈ Icc uIn (uEps eps), ∀ V ∈ Icc (epsilonVSeam n (b0c n) Lambda eps) 0,
        (u,V) ∈ D ∧ (u,V) ∈ closure (interior D) ∧
        |partialV D (bondiGammabar D r) (u,V)| ≤ C * |u| ^ (b0c n ^ 2 + 1) ∧
        |partialV D (partialU D phi) (u,V)| ≤ C *
          (|u| ^ (b0c n ^ 2) + |V| ^ (n-1) * |u| ^ (-3/2 : ℝ)) := by
  obtain ⟨UB,hUB,hUB1,HB⟩ := bd_background_whole_chart n hn Lambda hLambda
  obtain ⟨UG,hUG,_,e,he,he16,HG⟩ := bd_whole_strip_geometry n hn Lambda hLambda
  obtain ⟨UI,hUI,_,hUIS,CI,hCI,HI⟩ := bgCommon_regionI_firstStripBounds hn hLambda
  obtain ⟨UJ,hUJ,_,_,CJ,hCJ,HJ⟩ := bgCommon_regionII_firstStripBounds hn hLambda
  obtain ⟨UW,hUW,_,HW⟩ := epsilon_curve_sixth hn (b0Par_c_sq n hn) hLambda
  obtain ⟨K,hK,HK⟩ := secondStrip_source_seam_widths hn hLambda
  let U := min UB (min UG (min UI (min UJ UW)))
  have hU : 0 < U := lt_min hUB (lt_min hUG (lt_min hUI (lt_min hUJ hUW)))
  have hUB' : U ≤ UB := min_le_left _ _
  have hUG' : U ≤ UG := (min_le_right _ _).trans (min_le_left _ _)
  have hrest : U ≤ min UI (min UJ UW) := (min_le_right _ _).trans (min_le_right _ _)
  have hUI' : U ≤ UI := hrest.trans (min_le_left _ _)
  have hUJ' : U ≤ UJ := hrest.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hUW' : U ≤ UW := hrest.trans ((min_le_right _ _).trans (min_le_right _ _))
  let A := 1 + CI + CJ
  have hA : 1 ≤ A := by dsimp [A]; linarith
  have hAI : CI ≤ A := by dsimp [A]; linarith
  have hAJ : CJ ≤ A := by dsimp [A]; linarith
  let B := 2 * K ^ n
  have hB : 0 ≤ B := by dsimp [B]; positivity
  let C := |Lambda| * A + 3 * A ^ 2 * (1 + B)
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨U,hU,hUB'.trans hUB1,e,he,he16,C,hC,?_⟩
  intro uIn huIn
  have cut {Q : ℝ} (hQ : U ≤ Q) : uIn ∈ Ico (-Q) 0 :=
    ⟨(neg_le_neg hQ).trans huIn.1,huIn.2⟩
  obtain ⟨O,r,phi,hSol,hO,hr,hphi,hrv⟩ := HB uIn (cut hUB')
  refine ⟨O,r,phi,hSol,hO,hr,hphi,hrv,?_⟩
  intro eps he0 heCut he1 u hu V hV
  obtain ⟨huT,hSeam,hRange,hStrip⟩ := HG uIn (cut hUG') eps he0 heCut he1
  let D := b0P n uIn 0
  let S := toUV n '' b0D uIn
  let L := epsilonVSeam n (b0c n) Lambda eps
  let a := b0c n ^ 2
  have hn1 : 1 ≤ n := by omega
  have hSshape := toUV_image_b0D hn1 uIn
  have hsub : S ⊆ D := by
    change toUV n '' b0D uIn ⊆ D
    rw [hSshape]
    exact fun _ hp => ⟨hp.1,hp.2.1,hp.2.2.1,hp.2.2.2.le⟩
  have hNeg := bgSource_common_chart_solution hn hLambda uIn (cut (hUI'.trans hUIS)) 3 (by norm_num)
  have hu0 := (hRange u hu).1
  have hUpos : 0 < |u| := abs_pos.mpr hu0.ne
  have hp : (u,V) ∈ D := hStrip (show (u,V) ∈ _ ×ˢ _ from ⟨hu,hV⟩)
  have hi : (u,V) ∈ closure (interior D) := by
    apply closure_mono (interior_mono hStrip)
    rw [interior_prod_eq, interior_Icc, interior_Icc, closure_prod_eq,
      closure_Ioo huT.ne, closure_Ioo hSeam.ne]
    exact ⟨hu,hV⟩
  refine ⟨hp,hi,?_⟩
  have hW : |epsilonSeam (b0c n) Lambda eps| ≤ |uEps eps|/6 :=
    HW eps uIn (uEps eps) he0 (heCut.trans he16)
      (by rw [abs_of_neg huIn.2]; exact (neg_le.mp huIn.1).trans hUW')
      ⟨hu.1.trans hu.2,le_rfl⟩
  have transferU {f g : ℝ × ℝ → ℝ} (hEq : EqOn f g S)
      (hf : ContDiffOn ℝ 1 f D) {p : ℝ × ℝ} (hpS : p ∈ S) :
      partialU D f p = partialU S g p :=
    (Model2.partialU_subset hsub hNeg.2.1 hpS (hf.differentiableOn
      (by norm_num) p (hsub hpS))).symm.trans (Calc.partialU_congr hEq hpS)
  have transferV {f g : ℝ × ℝ → ℝ} (hEq : EqOn f g S)
      (hf : ContDiffOn ℝ 1 f D) {p : ℝ × ℝ} (hpS : p ∈ S) :
      partialV D f p = partialV S g p :=
    (Model2.partialV_subset hsub hNeg.2.1 hpS (hf.differentiableOn
      (by norm_num) p (hsub hpS))).symm.trans (Calc.partialV_congr hEq hpS)
  have hData (x : ℝ) (hx : x ∈ Ico L 0) :
      |u|/3 ≤ r (u,x) ∧ r (u,x) ≤ |u| ∧ |partialU D r (u,x)| ≤ A ∧
      O (u,x) ≤ A * |u| ^ a ∧
      partialV D r (u,x) ≤ A * (|u|^(a+2)+|x|^(2*(n:ℝ)-1)) ∧
      |partialU D phi (u,x)| ≤ A * |u|^(-1:ℝ) ∧
      |partialV D phi (u,x)| ≤ A * (|x|^((n:ℝ)-1)*|u|^(-1/2:ℝ)+|u|^(a+1)) := by
    let v := b0vOfV n x
    have hv0 : v < 0 := b0vOfV_neg hx.2
    have hvx : b0Vchart n v = x := b0Vchart_b0vOfV hn1 hx.2
    have hce : NCData.cEps (b0c n) eps ≠ 0 := by
      unfold NCData.cEps
      exact mul_ne_zero (by linarith [heCut.trans he16]) (b0Par_c_pos n hn).ne'
    have hseam0 : epsilonSeam (b0c n) Lambda eps < 0 :=
      NCData.vCurveEps_neg (b0c n) Lambda eps _ hLambda hce (uEps_neg he0)
    have hsv : epsilonSeam (b0c n) Lambda eps ≤ v :=
      (b0Vchart_le_iff hn1 hseam0 hv0).1 (by rw [hvx]; exact hx.1)
    have hSix : |v| ≤ |u|/6 := by
      rw [abs_of_neg hv0]
      rw [abs_of_neg hseam0] at hW
      linarith only [hsv,hW,(hRange u hu).2.1]
    have huv : u ≤ v := by
      rw [abs_of_neg hu0,abs_of_neg hv0] at hSix
      linarith
    have hpS : (u,x) ∈ S := ⟨(u,v),⟨hu.1,huv,hv0⟩,Prod.ext rfl hvx⟩
    have hf := hr hpS
    have ho := hO hpS
    have hru := transferU hr (hSol.2.2.2.1.of_le (by norm_num)) hpS
    have hrv' := transferV hr (hSol.2.2.2.1.of_le (by norm_num)) hpS
    have hpu := transferU hphi (hSol.2.2.2.2.1.of_le (by norm_num)) hpS
    have hpv := transferV hphi (hSol.2.2.2.2.1.of_le (by norm_num)) hpS
    have assemble {B : ℝ} (hBA : B ≤ A) (hP :
        |u|/3 ≤ bgCommonRadius hn hLambda uIn (u,x) ∧
        bgCommonRadius hn hLambda uIn (u,x) ≤ |u| ∧
        |partialU S (bgCommonRadius hn hLambda uIn) (u,x)| ≤ 1 ∧
        bgCommonLapse hn hLambda uIn (u,x) ≤ B * |u|^a ∧
        partialV S (bgCommonRadius hn hLambda uIn) (u,x) ≤ B*(|u|^(a+2)+|x|^(2*(n:ℝ)-1)) ∧
        |partialU S (bgCommonScalar hn hLambda uIn) (u,x)| ≤ B*|u|^(-1:ℝ) ∧
        |partialV S (bgCommonScalar hn hLambda uIn) (u,x)| ≤
          B*(|x|^((n:ℝ)-1)*|u|^(-1/2:ℝ)+|u|^(a+1))) :
        |u|/3 ≤ r (u,x) ∧ r (u,x) ≤ |u| ∧ |partialU D r (u,x)| ≤ A ∧
        O (u,x) ≤ A * |u| ^ a ∧
        partialV D r (u,x) ≤ A * (|u|^(a+2)+|x|^(2*(n:ℝ)-1)) ∧
        |partialU D phi (u,x)| ≤ A * |u|^(-1:ℝ) ∧
        |partialV D phi (u,x)| ≤ A * (|x|^((n:ℝ)-1)*|u|^(-1/2:ℝ)+|u|^(a+1)) := by
      rw [hf,ho,hru,hrv',hpu,hpv]
      obtain ⟨hl,hr,hu,ho,hv,hpu,hpv⟩ := hP
      exact ⟨hl,hr,hu.trans hA,ho.trans (mul_le_mul_of_nonneg_right hBA (by positivity)),
        hv.trans (mul_le_mul_of_nonneg_right hBA (by positivity)),
        hpu.trans (mul_le_mul_of_nonneg_right hBA (by positivity)),
        hpv.trans (mul_le_mul_of_nonneg_right hBA (by positivity))⟩
    have hcoord : toUV n (u,v) = (u,x) := Prod.ext rfl hvx
    rcases le_total v (b0vC n Lambda u) with hvI | hvII
    · have hI : (u,v) ∈ B0.regionI n Lambda uIn := ⟨hu.1,hu0,huv,hvI⟩
      have hc : 0 < b0c n ^ 2 := sq_pos_of_pos (b0Par_c_pos n hn)
      have hexp : 1 + alphaC (b0c n) / b0c n ^ 2 = b0c n ^ 2 + 2 := by
        rw [alphaC,mul_div_cancel_left₀ _ hc.ne']
        ring
      have hreg : B0.regionI n Lambda uIn = CriticalCollapse.regionI (b0c n) Lambda uIn := by
        simp only [B0.regionI,CriticalCollapse.regionI,b0vC,b0K,b0z,zC,hexp,neg_mul]
      rw [hreg,Ria279.regionI_eq_regionK hc] at hI
      have hh := HI uIn (cut hUI') (u,v) (u9Bg_original_subset hLambda hI) hSix
      dsimp only at hh
      rw [hcoord] at hh
      exact assemble hAI ⟨hh.1,hh.2.1,hh.2.2.1,hh.2.2.2.2.1,hh.2.2.2.2.2.1,
        hh.2.2.2.2.2.2.2.1,hh.2.2.2.2.2.2.2.2⟩
    · have hII : (u,x) ∈ toUV n '' B0.regionII n Lambda uIn :=
        ⟨(u,v),⟨hu.1,hu0,hvII,hv0⟩,hcoord⟩
      have hh := HJ uIn (cut hUJ') (u,x) hII
      exact assemble hAJ ⟨hh.1,hh.2.1,hh.2.2.1,hh.2.2.2.2.1,hh.2.2.2.2.2.1,
        hh.2.2.2.2.2.2.2.1,hh.2.2.2.2.2.2.2.2⟩
  have hFull (x : ℝ) (hx : x ∈ Icc L 0) :
      |u|/3 ≤ r (u,x) ∧ r (u,x) ≤ |u| ∧ |partialU D r (u,x)| ≤ A ∧
      O (u,x) ≤ A * |u| ^ a ∧
      partialV D r (u,x) ≤ A * (|u|^(a+2)+|x|^(2*(n:ℝ)-1)) ∧
      |partialU D phi (u,x)| ≤ A * |u|^(-1:ℝ) ∧
      |partialV D phi (u,x)| ≤ A * (|x|^((n:ℝ)-1)*|u|^(-1/2:ℝ)+|u|^(a+1)) := by
    have hslice : MapsTo (fun x : ℝ => (u,x)) (Icc L 0) D := fun y hy =>
      hStrip (show (u,y) ∈ _ ×ˢ _ from ⟨hu,hy⟩)
    have hcont : ContinuousOn (fun x : ℝ => (u,x)) (Icc L 0) :=
      (continuous_const.prodMk continuous_id).continuousOn
    have close {f g : ℝ → ℝ} (hf : ContinuousOn f (Icc L 0))
        (hg : ContinuousOn g (Icc L 0)) (hle : ∀ x ∈ Ico L 0, f x ≤ g x) :
        f x ≤ g x := by
      have hc : closure (Ico L 0) = Icc L 0 := closure_Ico hSeam.ne
      exact le_on_closure hle (hc.symm ▸ hf) (hc.symm ▸ hg) (hc.symm ▸ hx)
    have cr := hSol.2.2.2.1.continuousOn.comp hcont hslice
    have co := hSol.2.2.1.continuousOn.comp hcont hslice
    have cru := (Calc.contDiffOn_partialU hSol.2.1 hSol.2.2.2.1).continuousOn.comp hcont hslice
    have crv := (Calc.contDiffOn_partialV hSol.2.1 hSol.2.2.2.1).continuousOn.comp hcont hslice
    have cpu := (Calc.contDiffOn_partialU hSol.2.1 hSol.2.2.2.2.1).continuousOn.comp hcont hslice
    have cpv := (Calc.contDiffOn_partialV hSol.2.1 hSol.2.2.2.2.1).continuousOn.comp hcont hslice
    have cn (b : ℝ) (hb : 0 ≤ b) : ContinuousOn (fun x : ℝ => |x|^b) (Icc L 0) :=
      (continuous_abs.rpow_const (fun _ => Or.inr hb)).continuousOn
    have hnR : (4:ℝ) ≤ n := by exact_mod_cast hn
    exact ⟨close continuousOn_const cr (fun y hy => (hData y hy).1),
      close cr continuousOn_const (fun y hy => (hData y hy).2.1),
      close cru.abs continuousOn_const (fun y hy => (hData y hy).2.2.1),
      close co continuousOn_const (fun y hy => (hData y hy).2.2.2.1),
      close crv (continuousOn_const.mul (continuousOn_const.add (cn _ (by linarith))))
        (fun y hy => (hData y hy).2.2.2.2.1),
      close cpu.abs continuousOn_const (fun y hy => (hData y hy).2.2.2.2.2.1),
      close cpv.abs (continuousOn_const.mul (((cn _ (by linarith)).mul continuousOn_const).add
        continuousOn_const)) (fun y hy => (hData y hy).2.2.2.2.2.2)⟩
  obtain ⟨hlo,hhi,hru,hOhi,hrvHi,hpu,hpv⟩ := hFull V hV
  have hr0 : 0 < r (u,V) := (by positivity : 0 < |u|/3).trans_le hlo
  constructor
  · have hbg := BdFam.gbar_slope_bound hSol hp hi hUpos (by linarith : 0 ≤ A)
      (by norm_num : (0:ℝ) ≤ 1)
      (by rwa [abs_of_pos (hSol.2.2.2.2.2.1 _ hp)])
      ⟨hr0.le,by simpa using hhi⟩
    have hC0 : |Lambda| * A * 1 ≤ C := by
      dsimp [C]
      have hterm : 0 ≤ 3 * A ^ 2 * (1 + B) := by positivity
      linarith
    exact hbg.trans (mul_le_mul_of_nonneg_right hC0 (by positivity))
  · have hWave := BdBondi.bdBondi_nullPhi_w hSol hp hi hr0.ne'
    have hnA : ((n-1:ℕ):ℝ) = (n:ℝ)-1 := by
      simpa only [Nat.cast_one] using (Nat.cast_sub (R := ℝ) (show 1 ≤ n by omega))
    have hnB : ((2*n-1:ℕ):ℝ) = 2*(n:ℝ)-1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ 2*n)]
      norm_num
    have hvNat : |partialV D r (u,V)| ≤ A*(|u|^(a+2)+|V|^(2*n-1)) := by
      rwa [abs_of_pos (hrv _ hp),← Real.rpow_natCast,hnB]
    have hpNat : |partialV D phi (u,V)| ≤ A*(|u|^(a+1)+|V|^(n-1)*|u|^(-1/2:ℝ)) := by
      rw [← Real.rpow_natCast,hnA,add_comm]
      exact hpv
    have hs := nphi_wave_bound (n := n) hUpos (abs_nonneg V) (by linarith : 0 ≤ A)
      (by norm_num : (0:ℝ) < 3) hlo hru hvNat hpu hpNat hWave
    have hTpos : 0 < |uEps eps| := abs_pos.mpr (uEps_neg he0).ne
    have hTU := (hRange u hu).2.1
    have hIn1 : |uIn| ≤ 1 := by
      rw [abs_of_neg huIn.2]
      exact (neg_le.mp huIn.1).trans (hUB'.trans hUB1)
    have hu1 : |u| ≤ 1 := (hRange u hu).2.2.trans hIn1
    have ha0 : 0 ≤ a := sq_nonneg _
    have hLV : |V| ≤ |L| := by
      rw [abs_of_nonpos hV.2,abs_of_neg hSeam]
      exact neg_le_neg hV.1
    have hN : |V| ^ n ≤ B * |u| ^ (1/2 : ℝ) := by
      have hwidth := (HK (b0c n) eps (b0Par_c_sq n hn) he0 (heCut.trans he16)).2.1
      rw [← b0Par_c_sq n hn] at hwidth
      calc
        _ ≤ |L|^n := pow_le_pow_left₀ (abs_nonneg _) hLV _
        _ ≤ B * |uEps eps| ^ ((a+2)/2) := hwidth
        _ ≤ B * |u| ^ ((a+2)/2) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow hTpos.le hTU (by linarith)) hB
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_ge hUpos hu1 (by linarith)) hB
    let X := |u| ^ a
    let Y := |V| ^ (n-1) * |u| ^ (-3/2 : ℝ)
    have hX : 0 ≤ X := by dsimp [X]; positivity
    have hTail : |V| ^ (2*n-1) * |u| ^ (-2 : ℝ) ≤ B * Y := by
      rw [show 2*n - 1 = (n - 1) + n by omega,pow_add]
      calc
        _ ≤ (|V|^(n-1) * (B * |u|^(1/2:ℝ))) * |u|^(-2:ℝ) := by gcongr
        _ = B * (|V|^(n-1) * (|u|^(1/2:ℝ) * |u|^(-2:ℝ))) := by ring
        _ = B * Y := by rw [← Real.rpow_add hUpos]; norm_num [Y]
    have hCA : A ^ 2 * 3 * (1+B) ≤ C := by
      dsimp [C]
      nlinarith only [mul_nonneg (abs_nonneg Lambda) (zero_le_one.trans hA)]
    calc
      _ ≤ (A^2 * 3) * (X + Y + |V|^(2*n-1) * |u|^(-2:ℝ)) := hs
      _ ≤ (A^2 * 3) * ((1+B) * (X+Y)) := by
        exact mul_le_mul_of_nonneg_left
          (by nlinarith only [hTail,mul_nonneg hB hX]) (by positivity)
      _ = (A^2 * 3 * (1+B)) * (X+Y) := by ring
      _ ≤ C * (X+Y) := mul_le_mul_of_nonneg_right hCA (by dsimp [X,Y]; positivity)

end CriticalCollapse.Prio10
